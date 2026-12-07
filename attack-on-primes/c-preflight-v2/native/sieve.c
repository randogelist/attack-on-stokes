#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define E UINT32_C(136279841)
#define R UINT32_C(57885161)
#define T UINT32_C(20509519)
#define B UINT32_C(100000000)
#define J UINT32_C(1000000)
#define SECONDS 45.0

static double now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) { perror("clock_gettime"); exit(3); }
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static uint32_t powmod(uint32_t a, uint32_t e, uint32_t p) {
    uint64_t r=1, b=a%p;
    for (; e; e>>=1) {
        if(e&1U) r=r*b%p;
        b=b*b%p;
    }
    return (uint32_t)r;
}
static uint32_t inverse(uint32_t a, uint32_t p) {
    int64_t t=0, nt=1, r=p, nr=a;
    while(nr) {
        int64_t q=r/nr, tmp=t-q*nt;
        t=nt; nt=tmp;
        tmp=r-q*nr; r=nr; nr=tmp;
    }
    if(r!=1) { fputs("ERROR inverse unavailable\n",stderr); exit(3); }
    t%=p; if(t<0) t+=p;
    return (uint32_t)t;
}
static void exclude(uint32_t *f, uint32_t p, uint32_t a, uint32_t c) {
    if(!a) {
        if(!c) {
            for(uint32_t j=1;j<=J;++j) if(!f[j]) f[j]=p;
        }
        return;
    }
    uint32_t v=(uint32_t)((uint64_t)((p-c)%p)*inverse(a,p)%p);
    for(uint32_t j=v?v:p; j<=J; j+=p) if(!f[j]) f[j]=p;
}
static uint32_t residue(uint32_t j, uint32_t p, int sparse) {
    uint32_t e=powmod(2,E,p);
    if(!sparse) return (uint32_t)((2*(uint64_t)j*((e+p-1)%p)+1)%p);
    uint32_t r=powmod(2,R,p), t=powmod(2,T,p);
    return (uint32_t)((e+2*(uint64_t)j*((r+p-1)%p)+p-t+1)%p);
}
static void report(const char *family, const uint32_t *f, uint32_t j, uint32_t covered, int sparse) {
    uint32_t p=f[j];
    if(p) {
        if(residue(j,p,sparse)!=0) { fputs("ERROR factor readback failed\n",stderr); exit(3); }
        printf("FACTOR_VERIFIED family=%s j=%" PRIu32 " factor=%" PRIu32 "\n",family,j,p);
    } else printf("SURVIVOR_NOT_PRIME family=%s j=%" PRIu32 " factors_excluded_through=%" PRIu32 "\n",family,j,covered);
}
static void summary(const char *family, const uint32_t *f) {
    uint32_t count=0;
    printf("FIRST_SURVIVORS family=%s j=",family);
    for(uint32_t j=1;j<=J;++j) if(!f[j]) {
        if(count<16) printf("%s%" PRIu32,count?",":"",j);
        ++count;
    }
    printf("\nSIEVE_COUNTS family=%s candidates=%" PRIu32 " survivors=%" PRIu32 " eliminated=%" PRIu32 "\n",family,J,count,J-count);
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    double start=now();
    unsigned char *composite=calloc((size_t)B/2+1,1);
    uint32_t *original=calloc((size_t)J+1,sizeof *original);
    uint32_t *sparse=calloc((size_t)J+1,sizeof *sparse);
    if(!composite || !original || !sparse) { fputs("ERROR sieve allocation failed\n",stderr); return 3; }
    printf("PRESIEVE_START bound=%" PRIu32 " candidates_per_family=%" PRIu32 " budget_s=%.0f\n",B,J,SECONDS);
    for(uint32_t p=3; (uint64_t)p*p<=B; p+=2) {
        if(now()-start>=SECONDS) { puts("PRESIEVE_INCOMPLETE prime table not built"); return 2; }
        if(!composite[p/2]) for(uint32_t k=p*p; k<=B; k+=2*p) composite[k/2]=1;
    }
    uint32_t covered=2, count=0;
    int complete=1;
    for(uint32_t p=3;p<=B;p+=2) {
        if((p&8191U)==1U && now()-start>=SECONDS) { complete=0; break; }
        if(composite[p/2]) { covered=p; continue; }
        uint32_t e=powmod(2,E,p), r=powmod(2,R,p), t=powmod(2,T,p);
        uint32_t a=(uint32_t)(2ULL*((e+p-1)%p)%p);
        uint32_t ar=(uint32_t)(2ULL*((r+p-1)%p)%p);
        uint32_t c=(e+p-t+1)%p;
        exclude(original,p,a,1);
        exclude(sparse,p,ar,c);
        covered=p; ++count;
    }
    if(complete) covered=B;
    printf("PRESIEVE_%s checked_through=%" PRIu32 " odd_primes=%" PRIu32 " elapsed_s=%.3f\n",complete?"COMPLETE":"PARTIAL",covered,count,now()-start);
    report("original",original,41,covered,0);
    report("sparse",sparse,12,covered,1);
    summary("original",original); summary("sparse",sparse);
    free(composite); free(original); free(sparse);
    return 0;
}
