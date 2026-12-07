/*
 * C_LOCAL_1H, round 31: exact Euclidean exponent compression.
 * Prepared only, no automatic dispatch. Existing GMP, native LP64 C.
 * No full N in the production path, no full primality chain, no uploads.
 *
 * N=41*2^D-81, D=136279842.
 * For a>0 and signed b define
 * T=abs(41^a*2^max(b,0)-81^a*2^max(-b,0)).
 * Then gcd(N,T)=gcd(N,2^K-1), K=|aD-b|.
 * If k divides K, this screens every order of 2 dividing k, plus any
 * additional orders dividing K. K=0 is rejected (no useful screen).
 * Short relations are selected among extended Euclidean remainders.
 * 81^50<2^317 gives bitlength(T)<=ceil(317*a/50)+abs(b).
 * A GCD of one does NOT prove primality. A verified proper factor does
 * prove compositeness. Execution must be separately authorized.
 *
 * Suggested native build:
 * cc -O3 -march=native -std=c11 -Wall -Wextra -Wpedantic \
 *    q41_euclidean_order_gcd.c -lgmp -o q41_euclidean_order_gcd
 * timeout --kill-after=2s 90s ./q41_euclidean_order_gcd
 */
#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include <stdint.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

#if ULONG_MAX < UINT64_MAX
#error Native 64-bit unsigned long is required
#endif
#define D UINT64_C(136279842)
#define MAX_K UINT64_C(1000000000000000)
#define MAX_BITS UINT64_C(3000000)
#define SOFT_SECONDS 70.0
#define FACTOR_FILE "q41-euclidean-factor.hex"

typedef struct {
    uint64_t k,a,K,bits;
    int64_t b;
} relation;
typedef struct { mpz_t x,y,t,r,g,z; } ctx;

static void die(const char *msg) {
    fprintf(stderr,"EUCLIDEAN_ORDER_ERROR %s\n",msg); exit(3);
}
static double now(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) die("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}
static uint64_t abs64(int64_t x) {
    if(x==INT64_MIN) die("signed magnitude overflow");
    return (uint64_t)(x<0?-x:x);
}
static void init(ctx *c) { mpz_inits(c->x,c->y,c->t,c->r,c->g,c->z,NULL); }
static void clear_ctx(ctx *c) { mpz_clears(c->x,c->y,c->t,c->r,c->g,c->z,NULL); }

/* Euclidean invariant t_i*exponent == r_i mod k.
 * The consecutive determinant gives
 * |t_i|*r_(i-1)+|t_(i-1)|*r_i=k.
 * Consequently coefficient magnitudes and intermediate products
 * are <=k; k<=10^15 fits int64_t with ample headroom. */
static relation select_relation(uint64_t exponent,uint64_t k) {
    if(!exponent || exponent>D || !k || k>MAX_K) die("relation range");
    uint64_t r0=k,r1=exponent%k;
    int64_t t0=0,t1=1;
    relation best={k,0,0,UINT64_MAX,0};
    for(;;) {
        uint64_t a=abs64(t1);
        int64_t b=t1<0?-(int64_t)r1:(int64_t)r1;
        uint64_t absb=abs64(b);
        if(a && a<=(UINT64_MAX-absb)/exponent) {
            uint64_t ad=a*exponent,K;
            if(b<0) K=ad+absb;
            else K=ad>=absb?ad-absb:absb-ad;
            uint64_t bits=(317*a+49)/50+absb;
            if(K && K%k==0 && bits<best.bits)
                best=(relation){k,a,K,bits,b};
        }
        if(!r1) break;
        uint64_t q=r0/r1,r2=r0%r1;
        if(t1 && q>k/abs64(t1)) die("coefficient product bound");
        int64_t t2=t0-(int64_t)q*t1;
        if(abs64(t2)>k) die("coefficient bound");
        r0=r1; r1=r2; t0=t1; t1=t2;
    }
    if(!best.a || !best.K || best.K%best.k) die("no usable relation");
    return best;
}
static void construct(ctx *c,relation s) {
    if(s.bits>MAX_BITS || !s.a) die("precision admission");
    mpz_ui_pow_ui(c->x,41,(unsigned long)s.a);
    mpz_ui_pow_ui(c->y,81,(unsigned long)s.a);
    if(s.b>=0) mpz_mul_2exp(c->x,c->x,(mp_bitcnt_t)s.b);
    else mpz_mul_2exp(c->y,c->y,(mp_bitcnt_t)abs64(s.b));
    mpz_sub(c->t,c->x,c->y); mpz_abs(c->t,c->t);
    if(!mpz_sgn(c->t) || mpz_sizeinbase(c->t,2)>s.bits)
        die("constructed modulus bound");
    /* Removing powers of two preserves the GCD with odd N. */
    mpz_fdiv_q_2exp(c->t,c->t,mpz_scan1(c->t,0));
    if(!mpz_odd_p(c->t)) die("odd modulus");
}
static void reverse_gcd(ctx *c,uint64_t exponent) {
    if(mpz_cmp_ui(c->t,1)==0) {mpz_set_ui(c->g,1);return;}
    mpz_set_ui(c->z,2);
    mpz_powm_ui(c->r,c->z,(unsigned long)exponent,c->t);
    mpz_mul_ui(c->r,c->r,41); mpz_sub_ui(c->r,c->r,81);
    mpz_gcd(c->g,c->r,c->t);
}
/* Small explicit-N reference; not used in production. */
static void self_test(ctx *c,double deadline) {
    mpz_t n,ref,small,base;
    mpz_inits(n,ref,small,base,NULL); mpz_set_ui(base,2);
    mpz_ui_pow_ui(c->x,81,50);
    if(mpz_sizeinbase(c->x,2)>317) die("precision constant");
    unsigned hits=0;
    for(uint64_t d=17;d<=32;++d) {
        mpz_set_ui(n,41); mpz_mul_2exp(n,n,(mp_bitcnt_t)d);
        mpz_sub_ui(n,n,81);
        for(uint64_t k=1;k<=64;++k) {
            if(now()>=deadline) die("self-test deadline");
            relation s=select_relation(d,k);
            construct(c,s); reverse_gcd(c,d);
            mpz_gcd(ref,n,c->t);
            if(mpz_cmp(ref,c->g)) die("reverse GCD mismatch");
            mpz_powm_ui(ref,base,(unsigned long)s.K,n);
            mpz_sub_ui(ref,ref,1); mpz_gcd(ref,ref,n);
            if(mpz_cmp(ref,c->g)) die("order identity mismatch");
            mpz_powm_ui(small,base,(unsigned long)k,n);
            mpz_sub_ui(small,small,1); mpz_gcd(small,small,n);
            if(!mpz_divisible_p(c->g,small)) die("order coverage mismatch");
            if(mpz_cmp_ui(c->g,1)>0) ++hits;
        }
    }
    if(!hits) die("no self-test factor cases");
    mpz_clears(n,ref,small,base,NULL);
    puts("EUCLIDEAN_SELF_TEST_OK small_cases=1024");
}
static void verify_and_report(ctx *c,relation s,double start) {
    if(mpz_cmp_ui(c->g,1)<=0 || mpz_sizeinbase(c->g,2)>=D)
        die("proper factor bound");
    /* Independent left-to-right power, not mpz_powm_ui. */
    mpz_set_ui(c->z,1);
    for(int bit=27;bit>=0;--bit) {
        mpz_mul(c->z,c->z,c->z); mpz_mod(c->z,c->z,c->g);
        if((D>>bit)&1U) {
            mpz_mul_2exp(c->z,c->z,1);
            if(mpz_cmp(c->z,c->g)>=0) mpz_sub(c->z,c->z,c->g);
        }
    }
    mpz_mul_ui(c->z,c->z,41); mpz_sub_ui(c->z,c->z,81);
    if(!mpz_divisible_p(c->z,c->g)) die("factor verification");
    FILE *f=fopen(FACTOR_FILE,"wx");
    if(!f) die("factor receipt unavailable");
    if(!mpz_out_str(f,16,c->g) || fputc('\n',f)==EOF || fflush(f))
        die("factor receipt write");
    if(fclose(f)) die("factor receipt close");
    f=fopen(FACTOR_FILE,"r");
    if(!f) die("factor receipt reopen");
    if(!mpz_inp_str(c->z,f,16) || mpz_cmp(c->z,c->g))
        die("factor receipt readback");
    if(fclose(f)) die("factor receipt close");
    size_t bits=mpz_sizeinbase(c->g,2);
    printf("Q41_FACTOR_VERIFIED K=%" PRIu64 " bits=%zu elapsed_s=%.6f file=%s\n",
           s.K,bits,now()-start,FACTOR_FILE);
    if(bits<=16384) gmp_printf("FACTOR_DECIMAL=%Zd\n",c->g);
    puts("Q41_COMPOSITE exact proper divisor verified; no full chain");
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0); alarm(80);
    double start=now(),deadline=start+SOFT_SECONDS;
    ctx c; init(&c); self_test(&c,deadline);
    puts("EUCLIDEAN_ORDER_PREFLIGHT_ONLY no full-size candidate constructed");
    static const uint64_t plan[]={
        UINT64_C(4096),UINT64_C(30030),UINT64_C(720720),
        UINT64_C(9699690),UINT64_C(5354228880),
        UINT64_C(80313433200),UINT64_C(2329089562800),
        UINT64_C(144403552893600)
    };
    unsigned completed=0,skipped=0,partial=0,found=0;
    for(unsigned i=0;i<sizeof plan/sizeof *plan;++i) {
        relation s=select_relation(D,plan[i]);
        printf("ORDER_RELATION k=%" PRIu64 " a=%" PRIu64 " b=%" PRId64
               " K=%" PRIu64 " bit_bound=%" PRIu64 "\n",
               s.k,s.a,s.b,s.K,s.bits);
        if(s.bits>MAX_BITS) {
            puts("ORDER_SKIPPED precision cap"); ++skipped; continue;
        }
        if(now()>=deadline) {partial=1;break;}
        double begin=now();
        construct(&c,s);
        double construction=now()-begin;
        if(now()>=deadline) {partial=1;break;}
        begin=now();
        reverse_gcd(&c,D);
        printf("ORDER_TIMING K=%" PRIu64 " modulus_bits=%zu construction_s=%.6f gcd_s=%.6f\n",
               s.K,mpz_sizeinbase(c.t,2),construction,now()-begin);
        if(mpz_cmp_ui(c.g,1)>0) {
            verify_and_report(&c,s,start); found=1; break;
        }
        if(mpz_cmp_ui(c.g,1)) die("unexpected GCD");
        ++completed;
        printf("ORDER_MULTIPLE_EXCLUDED K=%" PRIu64 " gcd=1\n",s.K);
    }
    if(!found) {
        printf("EUCLIDEAN_NO_FACTOR completed=%u skipped=%u partial=%u elapsed_s=%.6f\n",
               completed,skipped,partial,now()-start);
        puts("PRESIEVE_NOT_PRIMALITY");
    }
    clear_ctx(&c);
    puts("EUCLIDEAN_ORDER_PREFLIGHT_COMPLETE no full-chain computation launched");
    alarm(0); return 0;
}
