/*
 * C_LOCAL_1H -- candidate v3, standalone exact arithmetic comparison.
 *
 * PREPARED ONLY. Do not execute automatically or resubmit the v2 request.
 * Intended for a separately admitted native worker-01 bounded benchmark:
 * cc -O3 -march=native -std=c11 -Wall -Wextra -Wpedantic \
 *    scaled_q41_benchmark.c -lgmp -o scaled_q41_benchmark
 * timeout --kill-after=2s 90s ./scaled_q41_benchmark
 *
 * No full-chain primality calculation is implemented. No dependencies
 * are downloaded or installed. No hashing or artifact upload.
 *
 * B=2^e, N=kB-(k-1), k=82. Since kB=(k-1) mod N and gcd(k,N)=1,
 * y=x/k (mod N) obeys y_next=k*y^2 (mod N).
 * Split y^2=L+BH; w=kL+(k-1)H <544726 B.
 * Split w=l+Bh; 0<=h<544726. q=h/k <=6642.
 * l+B*(h%k)+(k-1)*q is congruent to w mod N and is <2N for e>=13.
 * Thus the final canonical reduction needs at most one subtraction.
 *
 * Paired comparison with the v2 two-fold ordinary representation, plus
 * exact reference checks against GMP mpz_mod. Timing is projection only.
 */
#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

#define E 136279841UL
#define K 82UL
#define C 81UL
#define PHASE_SECONDS 3.0
#define MAX_ITERATIONS 100000UL

typedef struct {
    unsigned long e;
    mpz_t n, inv, z, hi, lo, q, tmp, w;
} ctx;

static void fail(const char *msg) {
    fprintf(stderr, "SCALED_Q41_ERROR %s\n", msg);
    exit(3);
}
static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}
static void init(ctx *s, unsigned long e) {
    if (e<13) fail("unsupported exponent");
    s->e=e;
    mpz_inits(s->n,s->inv,s->z,s->hi,s->lo,s->q,s->tmp,s->w,NULL);
    mpz_set_ui(s->n,K);
    mpz_mul_2exp(s->n,s->n,e);
    mpz_sub_ui(s->n,s->n,C);
    mpz_set_ui(s->tmp,K);
    if (!mpz_invert(s->inv,s->tmp,s->n)) fail("scaling inverse");
}
static void clear_ctx(ctx *s) {
    mpz_clears(s->n,s->inv,s->z,s->hi,s->lo,s->q,s->tmp,s->w,NULL);
}
static void encode(ctx *s, mpz_t y, const mpz_t x) {
    mpz_mul(y,x,s->inv);
    mpz_mod(y,y,s->n);
}
static void decode(ctx *s, mpz_t x, const mpz_t y) {
    mpz_mul_ui(x,y,K);
    mpz_mod(x,x,s->n);
}
static void square_baseline(ctx *s, mpz_t x) {
    mpz_mul(s->z,x,x);
    for (unsigned i=0;i<2;++i) {
        mpz_fdiv_q_2exp(s->hi,s->z,s->e);
        mpz_fdiv_r_2exp(s->lo,s->z,s->e);
        unsigned long rem=mpz_fdiv_q_ui(s->q,s->hi,K);
        mpz_mul_ui(s->q,s->q,C);
        mpz_add(s->z,s->lo,s->q);
        mpz_set_ui(s->tmp,rem);
        mpz_mul_2exp(s->tmp,s->tmp,s->e);
        mpz_add(s->z,s->z,s->tmp);
    }
    if(mpz_cmp(s->z,s->n)>=0) mpz_sub(s->z,s->z,s->n);
    if(mpz_sgn(s->z)<0 || mpz_cmp(s->z,s->n)>=0) mpz_mod(s->z,s->z,s->n);
    mpz_set(x,s->z);
}
static void square_scaled(ctx *s, mpz_t y) {
    mpz_mul(s->z,y,y);
    mpz_fdiv_q_2exp(s->hi,s->z,s->e);
    mpz_fdiv_r_2exp(s->lo,s->z,s->e);
    mpz_mul_ui(s->w,s->lo,K);
    mpz_addmul_ui(s->w,s->hi,C);
    mpz_fdiv_q_2exp(s->hi,s->w,s->e);
    mpz_fdiv_r_2exp(s->lo,s->w,s->e);
    if (!mpz_fits_ulong_p(s->hi)) fail("high word does not fit");
    unsigned long h=mpz_get_ui(s->hi);
    if (h>=544726UL) fail("high word bound");
    unsigned long q=h/K, rem=h%K;
    mpz_set_ui(s->tmp,rem);
    mpz_mul_2exp(s->tmp,s->tmp,s->e);
    mpz_add(s->lo,s->lo,s->tmp);
    mpz_add_ui(s->lo,s->lo,C*q);
    if(mpz_cmp(s->lo,s->n)>=0) mpz_sub(s->lo,s->lo,s->n);
    if(mpz_sgn(s->lo)<0 || mpz_cmp(s->lo,s->n)>=0) fail("canonical residue bound");
    mpz_set(y,s->lo);
}
static void check_chain(ctx *s, const mpz_t x0, unsigned steps) {
    mpz_t x,y,r,d;
    mpz_inits(x,y,r,d,NULL);
    mpz_set(x,x0); mpz_set(r,x0); encode(s,y,x0);
    for (unsigned i=0;i<steps;++i) {
        mpz_mul(r,r,r); mpz_mod(r,r,s->n);
        square_baseline(s,x); square_scaled(s,y); decode(s,d,y);
        if(mpz_cmp(r,x) || mpz_cmp(r,d)) fail("exact chain comparison");
    }
    mpz_clears(x,y,r,d,NULL);
}
static void check_suite(ctx *s, gmp_randstate_t rs, unsigned random_cases,
                        unsigned chain_steps) {
    mpz_t x;
    mpz_init(x);
    mpz_set_ui(x,0); check_chain(s,x,1);
    mpz_set_ui(x,1); check_chain(s,x,1);
    mpz_sub_ui(x,s->n,1); check_chain(s,x,1);
    /* Explicitly exercise y=N-1 as well as x=N-1. */
    mpz_sub_ui(x,s->n,1); decode(s,x,x); check_chain(s,x,1);
    for (unsigned j=0;j<random_cases;++j) {
        mpz_urandomm(x,rs,s->n);
        check_chain(s,x,chain_steps);
    }
    printf("EXACT_CROSS_CHECK_OK exponent=%lu random_cases=%u chain_steps=%u\n",
           s->e,random_cases,chain_steps);
    mpz_clear(x);
}
static double run_phase(ctx *s, const mpz_t x0, int scaled, unsigned round) {
    mpz_t x;
    mpz_init(x);
    if (scaled) encode(s,x,x0); else mpz_set(x,x0);
    double start=now(), elapsed;
    unsigned long count=0;
    do {
        if (scaled) square_scaled(s,x); else square_baseline(s,x);
        ++count;
        elapsed=now()-start;
    } while (count<MAX_ITERATIONS && (elapsed<PHASE_SECONDS || count<3));
    if(elapsed<=0 || count==0) fail("invalid timing");
    double sec=elapsed/(double)count;
    printf("PHASE round=%u mode=%s iterations=%lu elapsed_s=%.6f us_per_square=%.3f projected_hours=%.6f\n",
           round, scaled?"scaled":"baseline",count,elapsed,sec*1e6,sec*E/3600.0);
    mpz_clear(x);
    return sec;
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    alarm(80);
    printf("SCALED_Q41_BENCHMARK_ONLY gmp=%s\n",gmp_version);
    gmp_randstate_t rs;
    gmp_randinit_mt(rs); gmp_randseed_ui(rs,20261207UL);
    ctx s;
    init(&s,13); check_suite(&s,rs,256,4); clear_ctx(&s);
    init(&s,107); check_suite(&s,rs,256,4); clear_ctx(&s);
    init(&s,E); check_suite(&s,rs,2,2);
    mpz_t x0; mpz_init(x0); mpz_urandomm(x0,rs,s.n);
    /* Alternating order reduces warm-up and temperature effects. */
    double b1=run_phase(&s,x0,0,1), a1=run_phase(&s,x0,1,1);
    double a2=run_phase(&s,x0,1,2), b2=run_phase(&s,x0,0,2);
    double b=(b1+b2)/2, a=(a1+a2)/2;
    printf("PROJECTION_ONLY baseline_us=%.3f scaled_us=%.3f measured_kernel_speedup=%.6f required_us=%.6f scaled_projected_hours=%.6f\n",
           b*1e6,a*1e6,b/a,3600.0/E*1e6,a*E/3600.0);
    mpz_clear(x0); clear_ctx(&s); gmp_randclear(rs);
    puts("SCALED_Q41_PREFLIGHT_COMPLETE no full-chain computation launched");
    alarm(0);
    return 0;
}
