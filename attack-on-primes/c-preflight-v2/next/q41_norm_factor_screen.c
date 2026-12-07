/*
 * C_LOCAL_1H: bounded standalone factor screen, prepared, uncompiled.
 * Q41 = 41*2^136279842 - 81 = 41*(2^68139921)^2 - 9^2.
 * For any prime q|Q41, q!=2,3,41, quadratic reciprocity gives
 * q mod 41 in the nonzero quadratic residues modulo 41.
 * Thus skip half of prime moduli before modular exponentiation.
 *
 * Search q <= 2^32-1, subject to 75 s soft / 80 s hard limits.
 * No big integers, external dependencies, full chain, hashes or uploads.
 * A factor is a definite composite verdict, a survivor is not prime.
 * No automatic execution or additional worker request.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define EXPONENT UINT32_C(136279842)
#define LIMIT UINT64_C(4294967295)
#define ROOT 65535U
#define BLOCK (UINT64_C(1)<<21)
#define BUDGET 75.0

static double now(void) {
    struct timespec ts;
    if(clock_gettime(CLOCK_MONOTONIC,&ts)) {
        perror("clock_gettime"); exit(3);
    }
    return (double)ts.tv_sec+1e-9*(double)ts.tv_nsec;
}
/* q is odd and q>=5. mu=floor(2^64/q).
 * For z<2^64, u=floor(z*mu/2^64) is floor(z/q) or one less.
 * One conditional subtraction is sufficient. */
static inline uint64_t red(uint64_t z,uint64_t q,uint64_t mu) {
    uint64_t u=(uint64_t)(((__uint128_t)z*mu)>>64);
    uint64_t r=z-u*q;
    return r>=q?r-q:r;
}
static uint64_t pow2fast(uint64_t q) {
    const uint64_t mu=UINT64_MAX/q;
    uint64_t r=2;
    /* EXPONENT has bit length 28, with top bit already represented. */
    for(int i=26;i>=0;--i) {
        r=red(r*r,q,mu);
        if((EXPONENT>>i)&1U) {
            r+=r;
            if(r>=q) r-=q;
        }
    }
    return red(41*r,q,mu);
}
/* Independent ordinary remainder path for any reported divisor. */
static uint64_t reference(uint64_t q) {
    uint64_t r=1,b=2;
    for(uint32_t e=EXPONENT;e;e>>=1) {
        if(e&1U) r=r*b%q;
        b=b*b%q;
    }
    return 41*r%q;
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    alarm(80);
    const double start=now();
    uint64_t mask=0;
    for(unsigned a=1;a<41;++a) mask|=UINT64_C(1)<<((a*a)%41);
    unsigned char *small=calloc(ROOT+1,1);
    unsigned char *seg=malloc((size_t)BLOCK);
    unsigned *primes=malloc((ROOT+1)*sizeof *primes);
    if(!small||!seg||!primes) { fputs("ERROR allocation\n",stderr); return 3; }
    unsigned nprimes=0;
    for(unsigned p=3;p<=ROOT;p+=2) {
        if(small[p]) continue;
        primes[nprimes++]=p;
        if((uint64_t)p*p<=ROOT)
            for(unsigned k=p*p;k<=ROOT;k+=2*p) small[k]=1;
    }
    /* Cross-check exact kernel for all odd base primes, including excluded
       classes. Separately verify the quadratic restriction on actual hits. */
    for(unsigned i=0;i<nprimes;++i) {
        uint64_t p=primes[i];
        if(p<5) continue;
        if(pow2fast(p)!=reference(p)) {fputs("ERROR kernel cross-check\n",stderr); return 3;}
        if(p!=41 && reference(p)==81%p && !(mask>>(p%41)&1U)) {
            fputs("ERROR norm restriction\n",stderr); return 3;
        }
    }
    printf("Q41_NORM_SCREEN_START limit=%" PRIu64 " budget_s=%.0f base_primes=%u\n",LIMIT,BUDGET,nprimes);
    uint64_t covered=2, prime_count=0, screened=0, excluded=0;
    for(uint64_t lo=3;lo<=LIMIT;) {
        if(now()-start>=BUDGET) break;
        uint64_t hi=lo+2*(BLOCK-1);
        if(hi>LIMIT) hi=LIMIT;
        size_t count=(size_t)((hi-lo)/2+1);
        memset(seg,0,count);
        for(unsigned j=0;j<nprimes;++j) {
            uint64_t p=primes[j], pp=p*p;
            if(pp>hi) break;
            uint64_t k=((lo+p-1)/p)*p;
            if(k<pp) k=pp;
            if(!(k&1U)) k+=p;
            for(;k<=hi;k+=2*p) seg[(size_t)((k-lo)/2)]=1;
        }
        for(size_t i=0;i<count;++i) {
            if((i&4095U)==0 && now()-start>=BUDGET) goto done;
            uint64_t q=lo+2*i;
            if(!seg[i]) {
                ++prime_count;
                if(q==3 || q==41 || !(mask>>(q%41)&1U)) ++excluded;
                else {
                    ++screened;
                    if(pow2fast(q)==81%q) {
                        if(reference(q)!=81%q) { fputs("ERROR factor readback\n",stderr); return 3; }
                        printf("Q41_FACTOR_VERIFIED q=%" PRIu64 " residue=%" PRIu64 " elapsed_s=%.6f\n",q,reference(q),now()-start);
                        puts("Q41_COMPOSITE proper divisor; no full chain executed");
                        free(small); free(seg); free(primes); alarm(0); return 0;
                    }
                }
            }
            covered=q;
        }
        lo=hi+2;
    }
done:
    printf("NO_FACTOR_THROUGH bound=%" PRIu64 " odd_primes=%" PRIu64 " norm_excluded=%" PRIu64 " modular_checks=%" PRIu64 " elapsed_s=%.6f\n",
           covered,prime_count,excluded,screened,now()-start);
    puts("PRESIEVE_NOT_PRIMALITY");
    free(small); free(seg); free(primes); alarm(0); return 0;
}
