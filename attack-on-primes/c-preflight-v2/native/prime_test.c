#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <stdint.h>
#include <inttypes.h>
#include <math.h>
#include <string.h>

/* Q41 = 82*2^e-81; sparse Qj = 2^e+2*j*(2^r-1)-2^t+1. */
#define E 136279841UL
#define R 57885161UL
#define T 20509519UL
#define J 12UL

typedef struct {
    unsigned long e,r,t,j;
    int sparse;
    mpz_t n,z,hi,lo,q,tmp;
} ctx;

static double now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) { perror("clock_gettime"); exit(3); }
    return (double)ts.tv_sec + 1e-9*(double)ts.tv_nsec;
}
static void fail(const char *msg) { fprintf(stderr,"ERROR: %s\n",msg); exit(3); }
static void init(ctx *c, int sparse, unsigned long e, unsigned long r, unsigned long t, unsigned long j) {
    c->sparse=sparse; c->e=e; c->r=r; c->t=t; c->j=j;
    mpz_inits(c->n,c->z,c->hi,c->lo,c->q,c->tmp,NULL);
    mpz_set_ui(c->n,1); mpz_mul_2exp(c->n,c->n,e);
    if (!sparse) { mpz_mul_ui(c->n,c->n,82); mpz_sub_ui(c->n,c->n,81); }
    else {
        if (e != 2*r+t || e<=2*(r+6) || t<2 || j==0 || j>16) fail("unsupported sparse shape");
        mpz_set_ui(c->tmp,2*j); mpz_mul_2exp(c->tmp,c->tmp,r); mpz_add(c->n,c->n,c->tmp);
        mpz_set_ui(c->tmp,1); mpz_mul_2exp(c->tmp,c->tmp,t); mpz_sub(c->n,c->n,c->tmp);
        mpz_sub_ui(c->n,c->n,2*j-1);
        mpz_fdiv_r_2exp(c->q,c->n,e);
        mpz_mul_ui(c->tmp,c->q,2); mpz_add_ui(c->tmp,c->tmp,1); mpz_mul(c->tmp,c->tmp,c->q);
        if (mpz_sgn(c->q)<=0 || mpz_sizeinbase(c->tmp,2)>e) fail("sparse fold bound failed");
    }
}
static void clear_ctx(ctx *c) { mpz_clears(c->n,c->z,c->hi,c->lo,c->q,c->tmp,NULL); }

/* Exact two-fold reduction with GMP fallback. */
static void reduce(ctx *c, mpz_t out) {
    for (unsigned k=0;k<2;k++) {
        mpz_fdiv_q_2exp(c->hi,c->z,c->e);
        mpz_fdiv_r_2exp(c->lo,c->z,c->e);
        if (!c->sparse) {
            unsigned long rem=mpz_fdiv_q_ui(c->q,c->hi,82);
            mpz_mul_ui(c->q,c->q,81);
            mpz_add(c->z,c->lo,c->q);
            mpz_set_ui(c->tmp,rem); mpz_mul_2exp(c->tmp,c->tmp,c->e);
            mpz_add(c->z,c->z,c->tmp);
        } else {
            mpz_mul_ui(c->q,c->hi,2*c->j); mpz_mul_2exp(c->q,c->q,c->r);
            mpz_sub(c->z,c->lo,c->q);
            mpz_mul_2exp(c->tmp,c->hi,c->t); mpz_add(c->z,c->z,c->tmp);
            mpz_addmul_ui(c->z,c->hi,2*c->j-1);
        }
    }
    if (mpz_cmp(c->z,c->n)>=0) mpz_sub(c->z,c->z,c->n);
    if (mpz_sgn(c->z)<0 || mpz_cmp(c->z,c->n)>=0) mpz_mod(c->z,c->z,c->n);
    mpz_set(out,c->z);
}
static void sq(ctx *c, mpz_t x) { mpz_mul(c->z,x,x); reduce(c,x); }
static void check_square(ctx *c, mpz_t x, mpz_t expected) {
    mpz_mul(expected,x,x); mpz_mod(expected,expected,c->n);
    sq(c,x);
    if (mpz_cmp(expected,x)) fail("fold disagrees with GMP mpz_mod");
}
static void self_test(void) {
    gmp_randstate_t rs; gmp_randinit_mt(rs); gmp_randseed_ui(rs,20261207UL);
    mpz_t x,y; mpz_inits(x,y,NULL);
    for(int s=0;s<2;s++) {
        ctx c; init(&c,s,107,43,21,J);
        mpz_set_ui(x,0); check_square(&c,x,y);
        mpz_set_ui(x,1); check_square(&c,x,y);
        mpz_sub_ui(x,c.n,1); check_square(&c,x,y);
        for(unsigned k=0;k<4096;k++) {
            mpz_urandomm(x,rs,c.n); check_square(&c,x,y);
        }
        clear_ctx(&c);
    }
    mpz_clears(x,y,NULL); gmp_randclear(rs);
    puts("SELF_TEST_OK small-size exact cross-checks");
}
static const char *name(const ctx *c) {return c->sparse ? "sparse-Q12" : "original-Q41";}
static double bench(ctx *c) {
    mpz_t x,y; mpz_inits(x,y,NULL);
    gmp_randstate_t rs; gmp_randinit_mt(rs); gmp_randseed_ui(rs,41);
    mpz_urandomm(x,rs,c->n); check_square(c,x,y);
    mpz_sub_ui(x,c->n,1); check_square(c,x,y);
    mpz_urandomm(x,rs,c->n); check_square(c,x,y);
    printf("CROSS_CHECK_OK %s bits=%zu\n",name(c),mpz_sizeinbase(c->n,2));
    double start=now(), elapsed=0; unsigned long count=0;
    do { sq(c,x); ++count; elapsed=now()-start; } while(elapsed<5.0 || count<3);
    double per=elapsed/count;
    printf("BENCH %s backend=GMP exact squares=%lu elapsed_s=%.6f us_per_square=%.3f projected_full_hours=%.6f\n",name(c),count,elapsed,per*1e6,per*c->e/3600.0);
    if(c->sparse) printf("WITNESS_ONLY_PROJECTION %s hours=%.6f (excludes witness generation)\n",name(c),per*c->r/3600.0);
    mpz_clears(x,y,NULL); gmp_randclear(rs); return per;
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    printf("BENCHMARK_ONLY backend=GMP version=%s exponent=%lu\n",gmp_version,E);
    self_test();
    ctx a,b; init(&a,0,E,R,T,J); init(&b,1,E,R,T,J);
    double pa=bench(&a), pb=bench(&b);
    if(!isfinite(pa) || !isfinite(pb) || pa<=0 || pb<=0) fail("invalid benchmark");
    printf("ADMISSION_PROJECTION_ONLY required_us_per_square=%.6f best_us_per_square=%.6f speedup_needed=%.6f\n", 3600.0/E*1e6, fmin(pa,pb)*1e6, fmin(pa,pb)*E/3600.0);
    clear_ctx(&a); clear_ctx(&b);
    puts("BENCHMARK_COMPLETE no full-chain computation launched");
    return 0;
}
