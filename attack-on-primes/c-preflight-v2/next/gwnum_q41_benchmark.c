/*
 * C_LOCAL_1H: experimental CPU FFT backend for Q41.
 * PREPARED ONLY. Requires an explicitly selected, compatible prebuilt
 * gwnum library and headers, plus GMP. No installation or auto-dispatch.
 * API inspected against primesearch/Prime95 gwnum/gwnum.h, modern
 * four-argument gwsquare2 interface. Resolve/pin the actual dependency
 * before building. The library version and exact build remain unverified.
 *
 * Suggested invocation of the eventual executable:
 * timeout --kill-after=2s 90s ./gwnum_q41_benchmark 16
 *
 * No full primality test, no hash, no artifact upload.
 * Timings are projections; roundoff monitoring is not a proof.
 */
#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include "gwnum.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <unistd.h>
#include <errno.h>

#define E 136279841UL
#define K 82UL
#define C 81UL
#define MAX_STEPS 4096UL
#define MAX_ROUNDOFF 0.40
#define TIMED_SECONDS 4.0

typedef struct {
    gwhandle gw;
    gwnum x;
    mpz_t mod, seed, ref, out;
    uint64_t *words;
    uint32_t capacity;
} bench_ctx;

static void die(const char *msg) {
    fprintf(stderr,"GWNUM_Q41_ERROR %s\n",msg);
    exit(3);
}

static double now(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) die("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}

static void check_fft(bench_ctx *c) {
    double err=gw_get_maxerr(&c->gw);
    if(gw_test_for_error(&c->gw) || !isfinite(err) ||
       err<0 || err>=MAX_ROUNDOFF) {
        fprintf(stderr,"GWNUM_ROUNDOFF_REJECT maxerr=%.9g flags=%d\n",
                err,(int)gw_test_for_error(&c->gw));
        die("FFT error or roundoff threshold");
    }
}

static void import_seed(bench_ctx *c) {
    size_t n=0;
    memset(c->words,0,(size_t)c->capacity*sizeof *c->words);
    mpz_export(c->words,&n,-1,sizeof *c->words,0,0,c->seed);
    if(n>c->capacity) die("input capacity");
    if(!n) n=1;
    binary64togw(&c->gw,c->words,n,c->x);
    gw_clear_error(&c->gw);
    gw_clear_maxerr(&c->gw);
}

static void export_result(bench_ctx *c) {
    long n=gwtobinary64(&c->gw,c->x,c->words,c->capacity);
    if(n<0 || (unsigned long)n>c->capacity) die("FFT export");
    mpz_import(c->out,(size_t)n,-1,sizeof *c->words,0,0,c->words);
    if(mpz_sgn(c->out)<0 || mpz_cmp(c->out,c->mod)>=0)
        die("noncanonical output");
    check_fft(c);
}

static void init(bench_ctx *c,unsigned threads,unsigned long exponent) {
    memset(c,0,sizeof *c);
    gwinit(&c->gw);
    gwset_num_threads(&c->gw,threads);
    gwset_will_error_check(&c->gw);
    int rc=gwsetup(&c->gw,82.0,2,exponent,-81);
    if(rc) {
        char msg[512];
        gwerror_text(&c->gw,rc,msg,(int)sizeof msg);
        fprintf(stderr,"GWNUM_SETUP_FAILED code=%d message=%s\n",rc,msg);
        exit(3);
    }
    gwerror_checking(&c->gw,1);
    char desc[512];
    gwfft_description(&c->gw,desc);
    printf("GWNUM_SETUP exponent=%lu requested_threads=%u actual_threads=%u "
           "fftlen=%lu gwnum_bytes=%lu setup_bytes=%lu "
           "generic=%d mmgw=%d zero_padded=%d mode=%s\n",
           exponent,threads,(unsigned)gwget_num_threads(&c->gw),
           (unsigned long)gwfftlen(&c->gw),gwnum_size(&c->gw),
           gwmemused(&c->gw),(int)c->gw.GENERAL_MOD,
           (int)c->gw.GENERAL_MMGW_MOD,(int)c->gw.ZERO_PADDED_FFT,desc);
    if(c->gw.GENERAL_MOD || c->gw.GENERAL_MMGW_MOD)
        die("specialized modulus setup not selected");
    c->x=gwalloc(&c->gw);
    if(!c->x) die("gwnum allocation");
    mpz_inits(c->mod,c->seed,c->ref,c->out,NULL);
    mpz_set_ui(c->mod,K);
    mpz_mul_2exp(c->mod,c->mod,exponent);
    mpz_sub_ui(c->mod,c->mod,C);
    c->capacity=(uint32_t)((exponent+7+63)/64+64);
    c->words=calloc(c->capacity,sizeof *c->words);
    if(!c->words) die("conversion allocation");
}

static void clear(bench_ctx *c) {
    free(c->words);
    mpz_clears(c->mod,c->seed,c->ref,c->out,NULL);
    gwfree(&c->gw,c->x);
    gwdone(&c->gw);
}

static void exact_check(bench_ctx *c,unsigned steps,int pipelined) {
    import_seed(c);
    mpz_set(c->ref,c->seed);
    for(unsigned i=0;i<steps;++i) {
        mpz_mul(c->ref,c->ref,c->ref);
        mpz_mod(c->ref,c->ref,c->mod);
        gwsquare2(&c->gw,c->x,c->x,
                  (pipelined && i+1<steps)?GWMUL_STARTNEXTFFT:0);
        check_fft(c);
    }
    export_result(c);
    if(mpz_cmp(c->ref,c->out)) die("exact GMP mismatch");
    printf("GWNUM_EXACT_CHECK_OK steps=%u pipeline=%d maxerr=%.9g\n",
           steps,pipelined,gw_get_maxerr(&c->gw));
}

static double timed_chain(bench_ctx *c,unsigned long steps,int pipelined) {
    import_seed(c);
    double start=now();
    for(unsigned long i=0;i<steps;++i) {
        gwsquare2(&c->gw,c->x,c->x,
                  (pipelined && i+1<steps)?GWMUL_STARTNEXTFFT:0);
        check_fft(c);
    }
    double elapsed=now()-start;
    if(elapsed<=0) die("clock interval");
    export_result(c);
    printf("GWNUM_TIMED steps=%lu pipeline=%d seconds=%.6f "
           "us_per_square=%.3f projected_hours=%.6f maxerr=%.9g\n",
           steps,pipelined,elapsed,elapsed/steps*1e6,
           elapsed/steps*E/3600.0,gw_get_maxerr(&c->gw));
    return elapsed/steps;
}

int main(int argc,char **argv) {
    setvbuf(stdout,NULL,_IOLBF,0);
    alarm(80);
    unsigned threads=16;
    if(argc>2) die("usage: gwnum_q41_benchmark [1..16]");
    if(argc==2) {
        char *end=NULL;
        errno=0;
        unsigned long t=strtoul(argv[1],&end,10);
        if(errno || end==argv[1] || *end || t<1 || t>16)
            die("invalid thread count");
        threads=(unsigned)t;
    }

    printf("GWNUM_Q41_BENCHMARK_ONLY exponent=%lu version=%s threads=%u\n",
           E,GWNUM_VERSION,threads);
    bench_ctx c;
    gmp_randstate_t rs;
    gmp_randinit_mt(rs);
    gmp_randseed_ui(rs,20261207UL);

    /* Small and full-size tests, including nonrandom boundary values.
       The actual FFT library may choose a different implementation for
       the small test. Full-size comparisons are mandatory. */
    init(&c,1,100003UL);
    mpz_set_ui(c.seed,0);
    exact_check(&c,1,0);
    mpz_set_ui(c.seed,1);
    exact_check(&c,1,0);
    mpz_sub_ui(c.seed,c.mod,1);
    exact_check(&c,2,0);
    mpz_urandomm(c.seed,rs,c.mod);
    exact_check(&c,4,0);
    exact_check(&c,4,1);
    clear(&c);

    init(&c,threads,E);
    mpz_urandomm(c.seed,rs,c.mod);
    exact_check(&c,3,0);
    exact_check(&c,3,1);

    /* Equal-length baseline/pipeline comparisons. Calibration picks a
       bounded number of operations to target four seconds per phase. */
    double calibration=timed_chain(&c,3,0);
    double desired=TIMED_SECONDS/calibration;
    unsigned long count=desired>MAX_STEPS?MAX_STEPS:
                        desired<3?3:(unsigned long)desired;
    mpz_t baseline;
    mpz_init(baseline);
    double b1=timed_chain(&c,count,0);
    mpz_set(baseline,c.out);
    double p1=timed_chain(&c,count,1);
    if(mpz_cmp(baseline,c.out)) die("pipeline chain mismatch");
    double p2=timed_chain(&c,count,1);
    if(mpz_cmp(baseline,c.out)) die("pipeline repeat mismatch");
    double b2=timed_chain(&c,count,0);
    if(mpz_cmp(baseline,c.out)) die("baseline repeat mismatch");

    double base=(b1+b2)/2,pipe=(p1+p2)/2;
    double best=fmin(base,pipe);
    printf("PROJECTION_ONLY baseline_us=%.3f pipeline_us=%.3f "
           "pipeline_speedup=%.6f required_us=%.6f "
           "best_projected_hours=%.6f additional_speedup_needed=%.6f\n",
           base*1e6,pipe*1e6,base/pipe,3600.0/E*1e6,
           best*E/3600.0,best*E/3600.0);
    mpz_clear(baseline);
    clear(&c);
    gmp_randclear(rs);
    puts("GWNUM_Q41_PREFLIGHT_COMPLETE no full-chain computation launched");
    alarm(0);
    return 0;
}
