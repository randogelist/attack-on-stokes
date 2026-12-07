/*
 * C_LOCAL_1H, round 22: bounded reverse-order GCD preflight.
 * PREPARED ONLY. No automatic execution or new worker request.
 * Requires existing GMP; no dependency installation.
 *
 * N = 41*2^D - 81, D=136279842.
 * gcd(N,2^(D*m)-1) = gcd(N,81^m-41^m) since gcd(41,N)=1.
 * To compute the latter, use modulus S=81^m-41^m and exponent D.
 * Removing powers of two from S preserves the gcd since N is odd.
 * All S are strictly smaller than N (m<=1,000,000).
 * No full-size candidate or full primality exponent is constructed.
 *
 * Suggested standalone build, only on an authorized native worker:
 * cc -O3 -march=native -std=c11 -Wall -Wextra -Wpedantic \
 *    q41_reverse_order_gcd.c -lgmp -o q41_reverse_order_gcd
 * timeout --kill-after=2s 90s ./q41_reverse_order_gcd
 *
 * A nontrivial verified gcd certifies compositeness, not primality.
 * No factor found is only a negative screen. No hash or uploads.
 */
#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#include <stdint.h>

#define D 136279842UL
#define K 4096UL
#define MAX_M 1000000UL
#define SOFT_SECONDS 70.0
#define FACTOR_FILE "q41-reverse-order-factor.hex"

typedef struct {
    mpz_t a,b,s,r,g,t,z;
} ctx;

static void die(const char *msg) {
    fprintf(stderr,"REVERSE_ORDER_ERROR %s\n",msg);
    exit(3);
}
static double now(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) die("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}
static void init(ctx *c) {
    mpz_inits(c->a,c->b,c->s,c->r,c->g,c->t,c->z,NULL);
}
static void clear_ctx(ctx *c) {
    mpz_clears(c->a,c->b,c->s,c->r,c->g,c->t,c->z,NULL);
}

/* Exact independent check of candidate divisibility, without N.
 * Left-to-right binary exponentiation is used rather than the
 * mpz_powm_ui path used in the search.
 */
static void verify_factor(ctx *c,unsigned long exponent) {
    if(mpz_cmp_ui(c->g,1)<=0 ||
       mpz_sizeinbase(c->g,2)>=exponent) die("not a proper factor");
    mpz_set_ui(c->z,1);
    for(int i=27;i>=0;--i) {
        mpz_mul(c->z,c->z,c->z);
        mpz_mod(c->z,c->z,c->g);
        if((exponent>>i)&1UL) {
            mpz_mul_2exp(c->z,c->z,1);
            if(mpz_cmp(c->z,c->g)>=0) mpz_sub(c->z,c->z,c->g);
        }
    }
    mpz_mul_ui(c->z,c->z,41);
    mpz_sub_ui(c->z,c->z,81);
    if(!mpz_divisible_p(c->z,c->g)) die("independent factor check");
}

/* Given precomputed a=81^m, b=41^m, return 1 iff proper gcd. */
static int reverse_gcd(ctx *c,unsigned long exponent,unsigned long m) {
    if(m==0 || m>MAX_M) die("order bound");
    mpz_sub(c->s,c->a,c->b);
    if(mpz_sgn(c->s)<=0 || mpz_sizeinbase(c->s,2)>=exponent)
        die("small modulus bound");
    mpz_fdiv_q_2exp(c->s,c->s,mpz_scan1(c->s,0));
    if(mpz_cmp_ui(c->s,1)==0) {
        mpz_set_ui(c->g,1);
        return 0;
    }
    mpz_set_ui(c->t,2);
    mpz_powm_ui(c->r,c->t,exponent,c->s);
    mpz_mul_ui(c->r,c->r,41);
    mpz_sub_ui(c->r,c->r,81);
    mpz_gcd(c->g,c->r,c->s);
    if(mpz_cmp_ui(c->g,1)<=0) return 0;
    verify_factor(c,exponent);
    return 1;
}
static void powers(ctx *c,unsigned long m) {
    mpz_ui_pow_ui(c->a,81,m);
    mpz_ui_pow_ui(c->b,41,m);
}

/* Test the exact GCD identity against explicitly constructed SMALL N.
 * The actual candidate is never constructed.
 */
static void self_test(ctx *c) {
    mpz_t n,ref,s;
    mpz_inits(n,ref,s,NULL);
    unsigned hits=0;
    for(unsigned long d=257;d<290;++d) {
        mpz_set_ui(n,41);
        mpz_mul_2exp(n,n,d);
        mpz_sub_ui(n,n,81);
        for(unsigned long m=1;m<=32;++m) {
            powers(c,m);
            mpz_sub(s,c->a,c->b);
            mpz_gcd(ref,n,s);
            int found=reverse_gcd(c,d,m);
            if(mpz_cmp(ref,c->g)) die("small identity mismatch");
            hits+=(unsigned)found;
        }
    }
    if(hits==0) die("self-test did not exercise factor path");
    mpz_clears(n,ref,s,NULL);
    printf("SELF_TEST_OK small_cases=1056 factor_cases=%u\n",hits);
}
static void report_factor(ctx *c,unsigned long m,double start) {
    size_t bits=mpz_sizeinbase(c->g,2);
    /* Preserve complete factor even if native log tail is size-limited.
       Never overwrite an existing receipt. */
    FILE *f=fopen(FACTOR_FILE,"wx");
    if(!f) die("factor receipt path unavailable");
    if(mpz_out_str(f,16,c->g)==0 || fputc('\n',f)==EOF || fflush(f))
        die("factor receipt write");
    if(fclose(f)) die("factor receipt close");
    f=fopen(FACTOR_FILE,"r");
    if(!f) die("factor receipt reopen");
    if(mpz_inp_str(c->z,f,16)==0 || mpz_cmp(c->z,c->g))
        die("factor receipt readback");
    if(fclose(f)) die("factor receipt close");
    printf("Q41_FACTOR_VERIFIED order_multiple=%lu factor_bits=%zu elapsed_s=%.6f file=%s\n",
           m,bits,now()-start,FACTOR_FILE);
    if(bits<=16384) {
        gmp_printf("FACTOR_DECIMAL=%Zd\n",c->g);
    }
    puts("Q41_COMPOSITE exact proper divisor verified; no full chain");
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    alarm(80);
    double start=now();
    ctx c;
    init(&c);
    self_test(&c);
    puts("REVERSE_ORDER_PREFLIGHT_ONLY exponent=136279842 hard_limit_s=80");
    /* Every integer d<=K divides some m in (K/2,K].
       Scan those m, rather than all m=1,...,K.
       Descending powers are maintained by exact division. */
    powers(&c,K);
    unsigned long low=K+1,checks=0;
    for(unsigned long m=K;m>K/2;--m) {
        if(now()-start>=SOFT_SECONDS) break;
        if(reverse_gcd(&c,D,m)) {
            report_factor(&c,m,start);
            goto done;
        }
        low=m;
        ++checks;
        mpz_divexact_ui(c.a,c.a,81);
        mpz_divexact_ui(c.b,c.b,41);
        if((checks&255UL)==0)
            printf("ORDER_SWEEP_PROGRESS checked=%lu interval=[%lu,%lu] seconds=%.3f\n",
                   checks,low,K,now()-start);
    }
    if(low==K/2+1)
        printf("ORDER_SWEEP_COMPLETE every order <=%lu excluded\n",K);
    else
        printf("ORDER_SWEEP_PARTIAL checked=%lu interval=[%lu,%lu]\n",checks,low,K);
    /* Highly divisible selected m. All are <=1,000,000.
       These extend divisibility coverage, not the contiguous order bound. */
    static const unsigned long extra[]={720720,471240,526680,637560,803880,859320};
    unsigned completed=0;
    for(unsigned i=0;i<sizeof extra/sizeof *extra;++i) {
        if(now()-start>=SOFT_SECONDS) break;
        unsigned long m=extra[i];
        double phase=now();
        powers(&c,m);
        if(reverse_gcd(&c,D,m)) {
            report_factor(&c,m,start);
            goto done;
        }
        ++completed;
        printf("SELECTED_ORDER_EXCLUDED m=%lu odd_modulus_bits=%zu seconds=%.6f\n",
               m,mpz_sizeinbase(c.s,2),now()-phase);
    }
    printf("REVERSE_ORDER_NO_FACTOR interval_low=%lu interval_high=%lu selected_completed=%u elapsed_s=%.6f\n",
           low,K,completed,now()-start);
    puts("PRESIEVE_NOT_PRIMALITY");
done:
    clear_ctx(&c);
    puts("REVERSE_ORDER_PREFLIGHT_COMPLETE no full-chain computation launched");
    alarm(0);
    return 0;
}
