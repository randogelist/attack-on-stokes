/*
 * C_LOCAL_1H, round 43: search an exact auxiliary field for ONE twisted NTT.
 * Prepared only, uncompiled; no automatic dispatch or dependency installation.
 *
 * Q41 = 41*2^D - 81, D=136279842, e=D-1, m=2^23.
 * Centered mixed-radix digits give |A_i| <= 2567739627494965412.
 * Require 2*bound < p < 2^63, p=1+m*h, h odd, p prime.
 * alpha = 81/(41*2^D) mod p. Need alpha^h=1.
 * Then gamma=alpha^(m^-1 mod h) satisfies gamma^m=alpha.
 * A primitive m-th root omega is obtained from a certified generator.
 *
 * Search only a bounded window below 2^63. A segmented small-prime
 * sieve, quadratic-residue filter modulo 41 and Montgomery root test
 * precede exact auxiliary-prime certification. No GMP needed.
 * No big candidate N is constructed. No full-size NTT is performed.
 *
 * The Lucas certificate factors p-1 by trial division and records
 * a witness g with g^(p-1)=1 and gcd(g^((p-1)/l)-1,p)=1
 * for each prime l|p-1. This is a deterministic primality proof for p,
 * not for Q41. A root-search miss proves nothing globally.
 *
 * Only on explicitly authorized native E worker:
 * cc -O3 -march=native -std=c11 -Wall -Wextra -fopenmp \
 *   q41_twisted_ntt_field_search.c -o q41_twisted_ntt_field_search
 * timeout --kill-after=2s 90s ./q41_twisted_ntt_field_search
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <stdatomic.h>
#include <omp.h>

typedef uint64_t u64;
typedef __uint128_t u128;
#define D UINT64_C(136279842)
#define M (UINT64_C(1)<<23)
#define LOWER UINT64_C(5135479254989930824)
#define HMAX ((UINT64_C(1)<<40)-1)
#define BLOCK (UINT64_C(1)<<16)
#define NBLOCK (UINT64_C(1)<<14)
#define SMALL 65521U
#define MAX_BASE 256U
#define SOFT_SECONDS 72.0

typedef struct { u64 p, nprime, one; } mont;
typedef struct { uint32_t q, first; } sieve_prime;
typedef struct { u64 prime; unsigned power; } prime_power;

static atomic_int found=0;
static sieve_prime sieve[SMALL];
static unsigned nsieve=0;
static unsigned inv41[41],qr41[41];

static void fail(const char *msg) {
    fprintf(stderr,"TWIST_FIELD_ERROR %s\n",msg); exit(3);
}
static double now(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) fail("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}
static u64 gcd64(u64 a,u64 b) {
    while(b) {u64 r=a%b;a=b;b=r;} return a;
}
static u64 normal_pow(u64 a,u64 n,u64 p) {
    u64 r=1%p; a%=p;
    while(n) {
        if(n&1) r=(u64)((u128)r*a%p);
        a=(u64)((u128)a*a%p); n>>=1;
    }
    return r;
}
static mont make_mont(u64 p) {
    if(!(p&1) || p<3 || p>=(UINT64_C(1)<<63)) fail("Montgomery range");
    u64 inv=1;
    for(unsigned i=0;i<6;++i) inv*=2-p*inv; /* wrap mod 2^64 */
    if(p*inv!=1) fail("Montgomery inverse");
    mont c={p,0-inv,(u64)(((u128)1<<64)%p)};
    return c;
}
static inline u64 mm(mont c,u64 a,u64 b) {
    /* a,b<p<2^63: sum cannot overflow 128 bits. */
    u128 t=(u128)a*b;
    u64 k=(u64)t*c.nprime;
    u64 u=(u64)((t+(u128)k*c.p)>>64);
    return u>=c.p?u-c.p:u;
}
static u64 mpow(mont c,u64 a,u64 n) {
    u64 r=c.one;
    while(n) {
        if(n&1) r=mm(c,r,a);
        n>>=1;
        if(n) a=mm(c,a,a);
    }
    return r;
}
static inline u64 half_mod(u64 a,u64 p) {
    return (a+(a&1)*p)>>1; /* p<2^63, so a+p<2^64 */
}
static u64 to_mont(mont c,u64 a) {
    return (u64)(((u128)(a%c.p)<<64)%c.p);
}
static u64 from_mont(mont c,u64 a) { return mm(c,a,1); }

/* Calculate alpha in Montgomery representation with no large inverse.
 * Compute 2^-D using square-and-half; divide 81*2^-D by 41 using a
 * single word correction t with 0<=t<41, (a+t*p) divisible by 41.
 */
static u64 twist_alpha(mont c) {
    u64 a=c.one;
    for(int bit=27;bit>=0;--bit) {
        a=mm(c,a,a);
        if((D>>bit)&1) a=half_mod(a,c.p);
    }
    a=(u64)((u128)81*a%c.p);
    unsigned pr=(unsigned)(c.p%41);
    if(!pr || !inv41[pr]) fail("division by 41");
    unsigned t=(41-(unsigned)(a%41))*inv41[pr]%41;
    u128 z=(u128)a+(u128)t*c.p;
    if(z%41) fail("small division check");
    return (u64)(z/41);
}
static void init_sieve(void) {
    unsigned char *composite=calloc(SMALL+1,1);
    if(!composite) fail("sieve allocation");
    for(unsigned j=1;j<41;++j) {
        qr41[j*j%41]=1;
        for(unsigned k=1;k<41;++k) if(j*k%41==1) inv41[j]=k;
    }
    u64 p0=HMAX*M+1,step=2*M;
    /* p_i=p0-step*i. Exclude i congruent to p0/step mod q. */
    for(unsigned q=3;q<=SMALL;q+=2) {
        if(composite[q]) continue;
        if((u64)q*q<=SMALL)
            for(unsigned k=q*q;k<=SMALL;k+=2*q) composite[k]=1;
        u64 a=step%q, inv=normal_pow(a,q-2,q);
        if(a*inv%q!=1) fail("sieve inverse");
        sieve[nsieve++]=(sieve_prime){q,(uint32_t)(p0%q*inv%q)};
    }
    free(composite);
}
static void self_test(void) {
    static const u64 primes[]={97,257,65537,2147483647,2305843009213693951ULL};
    for(unsigned j=0;j<sizeof primes/sizeof *primes;++j) {
        u64 p=primes[j];
        mont c=make_mont(p);
        for(u64 i=0;i<128;++i) {
            u64 a=(i*UINT64_C(19088743)+1)%p;
            u64 b=(p-1-i%p)%p;
            u64 x=to_mont(c,a),y=to_mont(c,b);
            if(from_mont(c,mm(c,x,y))!=(u64)((u128)a*b%p))
                fail("Montgomery product reference");
            if(from_mont(c,mpow(c,x,93))!=normal_pow(a,93,p))
                fail("Montgomery power reference");
        }
        u64 alpha=from_mont(c,twist_alpha(c));
        u64 z=(u64)((u128)41*normal_pow(2,D,p)%p);
        if((u64)((u128)alpha*z%p)!=81%p) fail("twist reference");
    }
    /* Full-width composite/prime-agnostic Montgomery checks. */
    mont c=make_mont(HMAX*M+1);
    for(u64 i=1;i<=128;++i) {
        u64 a=c.p-i,b=c.p-2*i;
        if(from_mont(c,mm(c,to_mont(c,a),to_mont(c,b)))!=
           (u64)((u128)a*b%c.p)) fail("near-2^63 reference");
    }
    puts("TWIST_FIELD_SELF_TEST_OK");
}
/* Exact trial division of h<=2^40. Complete factorization of p-1.
 * The small order certificates are self-contained; no probable-prime
 * assertion is accepted as a field-prime certificate.
 */
static unsigned factor_pm1(u64 h,prime_power f[32]) {
    unsigned n=0;
    f[n++]=(prime_power){2,23};
    for(u64 q=3;q<=h/q;q+=2) if(h%q==0) {
        unsigned e=0;
        do {h/=q;++e;} while(h%q==0);
        if(n>=31) fail("factor list");
        f[n++]=(prime_power){q,e};
    }
    if(h>1) f[n++]=(prime_power){h,1};
    return n;
}
static int certify(mont c,u64 h,u64 alpha,double deadline) {
    prime_power f[32];
    unsigned n=factor_pm1(h,f);
    u128 prod=1;
    for(unsigned j=0;j<n;++j)
        for(unsigned e=0;e<f[j].power;++e) prod*=f[j].prime;
    if(prod!=c.p-1) fail("factorization readback");
    u64 generator=0;
    for(u64 g=2;g<=MAX_BASE;++g) {
        if(now()>=deadline || atomic_load(&found)) return 0;
        u64 gm=to_mont(c,g);
        if(mpow(c,gm,c.p-1)!=c.one) return 0;
        int ok=1;
        for(unsigned j=0;j<n;++j) {
            u64 r=mpow(c,gm,(c.p-1)/f[j].prime);
            u64 delta=r>=c.one?r-c.one:c.one-r;
            if(gcd64(delta,c.p)!=1) {ok=0;break;}
        }
        if(ok) {generator=g;break;}
    }
    if(!generator) return 0;
    /* m^-1 mod h, since h is odd, by repeated exact modular halving. */
    u64 u=1;
    for(unsigned j=0;j<23;++j) u=half_mod(u,h);
    if((u64)((u128)M*u%h)!=1) fail("twist exponent inverse");
    u64 gamma=from_mont(c,mpow(c,alpha,u));
    u64 omega=from_mont(c,mpow(c,to_mont(c,generator),h));
    u64 an=from_mont(c,alpha);
    /* Independent ordinary-remainder certificate readback. */
    if(normal_pow(generator,c.p-1,c.p)!=1) fail("Lucas readback");
    for(unsigned j=0;j<n;++j) {
        u64 r=normal_pow(generator,(c.p-1)/f[j].prime,c.p);
        if(gcd64(r?r-1:c.p-1,c.p)!=1) fail("Lucas factor readback");
    }
    u64 den=(u64)((u128)41*normal_pow(2,D,c.p)%c.p);
    if((u64)((u128)an*den%c.p)!=81 ||
       normal_pow(an,h,c.p)!=1 ||
       normal_pow(gamma,M,c.p)!=an ||
       normal_pow(omega,M/2,c.p)!=c.p-1 ||
       normal_pow(omega,M,c.p)!=1) fail("root readback");
    #pragma omp critical(field_receipt)
    {
        if(!atomic_load(&found)) {
            printf("AUXILIARY_PRIME_CERTIFIED p=%" PRIu64 " h=%" PRIu64
                   " alpha=%" PRIu64 " gamma=%" PRIu64 " omega=%" PRIu64
                   " lucas_witness=%" PRIu64 "\n",c.p,h,an,gamma,omega,generator);
            printf("P_MINUS_ONE_FACTORS");
            for(unsigned j=0;j<n;++j)
                printf(" %" PRIu64 "^%u",f[j].prime,f[j].power);
            putchar('\n');
            puts("SINGLE_TWIST_FIELD_READY exact auxiliary field only");
            atomic_store(&found,1);
        }
    }
    return 1;
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    alarm(80);
    double start=now(),deadline=start+SOFT_SECONDS;
    init_sieve(); self_test();
    unsigned threads=omp_get_max_threads();
    if(threads>16) threads=16;
    omp_set_dynamic(0); omp_set_num_threads((int)threads);
    printf("TWIST_FIELD_SEARCH_ONLY threads=%u window=%" PRIu64
           " prime_lower_bound=%" PRIu64 " small_primes=%u\n",
           threads,BLOCK*NBLOCK,LOWER,nsieve);
    u64 inspected=0,root_checks=0,root_hits=0,completed=0;
    #pragma omp parallel reduction(+:inspected,root_checks,root_hits,completed)
    {
        unsigned char *s=malloc((size_t)BLOCK);
        if(!s) fail("segment allocation");
        #pragma omp for schedule(dynamic,1)
        for(u64 block=0;block<NBLOCK;++block) {
            if(atomic_load(&found)||now()>=deadline) continue;
            u64 offset=block*BLOCK;
            memset(s,0,(size_t)BLOCK);
            for(unsigned j=0;j<nsieve;++j) {
                unsigned q=sieve[j].q;
                u64 r=(sieve[j].first+q-offset%q)%q;
                for(;r<BLOCK;r+=q) s[r]=1;
            }
            int full=1;
            for(u64 i=0;i<BLOCK;++i) {
                if((i&255)==0 && (atomic_load(&found)||now()>=deadline)) {
                    full=0;break;
                }
                ++inspected;
                if(s[i]) continue;
                u64 h=HMAX-2*(offset+i),p=h*M+1;
                if(p<=LOWER || p>=(UINT64_C(1)<<63) || !(h&1))
                    fail("field admission");
                if(!qr41[p%41]) continue;
                mont c=make_mont(p);
                u64 alpha=twist_alpha(c);
                ++root_checks;
                if(mpow(c,alpha,h)!=c.one) continue;
                ++root_hits;
                if(certify(c,h,alpha,deadline)) {full=0;break;}
            }
            completed+=(u64)full;
        }
        free(s);
    }
    printf("TWIST_FIELD_SEARCH_RESULT found=%d inspected=%" PRIu64
           " root_checks=%" PRIu64 " root_hits=%" PRIu64
           " completed_blocks=%" PRIu64 " elapsed_s=%.6f\n",
           atomic_load(&found),inspected,root_checks,root_hits,completed,now()-start);
    if(!atomic_load(&found))
        puts("NO_CERTIFIED_FIELD_IN_OBSERVED_WINDOW not a nonexistence proof");
    puts("TWIST_FIELD_PREFLIGHT_COMPLETE no full Q41 arithmetic executed");
    alarm(0); return 0;
}
