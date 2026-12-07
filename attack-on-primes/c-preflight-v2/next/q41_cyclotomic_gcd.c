/*
 * C_LOCAL_1H, round 27: precision-bounded homogeneous cyclotomic GCD.
 * Prepared only; no automatic execution or additional worker request.
 * Requires existing GMP. No installation, hash, uploads, or full N.
 *
 * N=41*2^D-81, F_m=Phi_m(81,41).
 * F_m=prod_{d|m}(81^d-41^d)^mu(m/d).
 * v2(81^d-41^d)=3+v2(d).
 * Let rho=41/81. Uniformly F_m<8*81^phi(m).
 * Since 81^50<2^317, L=ceil(317*phi(m)/50)+3 suffices.
 * Strip valuations, accumulate odd products modulo 2^L, invert the odd
 * denominator by Newton lifting, restore the valuation, truncate to L bits.
 * This recovers F_m uniquely without constructing the large powers 81^m
 * and 41^m (except where those powers already fit the precision bound).
 * Main construction temporaries have at most 2*(L+3+v2(m)) bits,
 * excluding library workspace. Reference quotient is limited to m<=30030.
 *
 * A nontrivial verified proper GCD proves composite. GCD=1 excludes only
 * the corresponding cyclotomic factor; never a positive primality verdict.
 * Complete coverage of a selected base m requires all divisors to finish.
 *
 * Suggested future native-worker build, only if separately authorized:
 * cc -O3 -march=native -std=c11 -Wall -Wextra -Wpedantic \
 *    q41_cyclotomic_gcd.c -lgmp -o q41_cyclotomic_gcd
 * timeout --kill-after=2s 90s ./q41_cyclotomic_gcd
 */
#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#include <stdint.h>

#define D 136279842UL
#define MAX_M 9699690UL
#define MAX_PREC 12000000UL
#define MAX_FACTORS 16U
#define MAX_ORDERS 1024U
#define SOFT_SECONDS 70.0
#define FACTOR_FILE "q41-cyclotomic-factor.hex"

typedef struct {
    mpz_t a,b,term,num,den,tmp,inv,f,ref,g,r,z;
} ctx;
typedef struct { unsigned long m; int done; } order;

static void die(const char *msg) {
    fprintf(stderr,"CYCLOTOMIC_ERROR %s\n",msg); exit(3);
}
static double now(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) die("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}
static void init(ctx *c) {
    mpz_inits(c->a,c->b,c->term,c->num,c->den,c->tmp,c->inv,
              c->f,c->ref,c->g,c->r,c->z,NULL);
}
static void clear_ctx(ctx *c) {
    mpz_clears(c->a,c->b,c->term,c->num,c->den,c->tmp,c->inv,
               c->f,c->ref,c->g,c->r,c->z,NULL);
}
static unsigned factor_distinct(unsigned long m, unsigned long *p,
                                unsigned long *totient) {
    if(!m || m>MAX_M) die("order range");
    unsigned n=0;
    unsigned long v=m;
    *totient=m;
    for(unsigned long q=2;q<=v/q;q+=(q==2?1:2)) {
        if(v%q) continue;
        if(n==MAX_FACTORS) die("factor capacity");
        p[n++]=q;
        *totient=(*totient/q)*(q-1);
        do {v/=q;} while(v%q==0);
    }
    if(v>1) {
        if(n==MAX_FACTORS) die("factor capacity");
        p[n++]=v; *totient=(*totient/v)*(v-1);
    }
    return n;
}
static unsigned valuation(unsigned long d) {
    if(!d) die("zero divisor index");
    unsigned v=3;
    while(!(d&1UL)){++v;d>>=1;}
    return v;
}
static unsigned long divisor(unsigned long m,const unsigned long *p,
                             unsigned n,unsigned mask,int *sign) {
    *sign=1;
    for(unsigned i=0;i<n;++i) {
        if(mask&(1U<<i)){m/=p[i];*sign=-*sign;}
    }
    return m;
}
/* Small-base exponentiation, with exact power-of-two truncation.
 * No general large-modulus divisions are used in this construction. */
static int pow_truncated(mpz_t out,unsigned long base,unsigned long d,
                         mp_bitcnt_t bits,double deadline) {
    if(!d || !bits) die("invalid power parameters");
    unsigned long bit=1;
    while(bit<=d/2) bit<<=1;
    mpz_set_ui(out,1);
    for(;bit;bit>>=1) {
        if(now()>=deadline) return 0;
        mpz_mul(out,out,out);
        mpz_fdiv_r_2exp(out,out,bits);
        if(d&bit) {
            mpz_mul_ui(out,out,base);
            mpz_fdiv_r_2exp(out,out,bits);
        }
    }
    return 1;
}
static int inverse_odd(ctx *c,mp_bitcnt_t bits,double deadline) {
    if(!mpz_odd_p(c->den)) die("even denominator");
    mpz_set_ui(c->inv,1);
    for(mp_bitcnt_t prec=1;prec<bits;) {
        if(now()>=deadline) return 0;
        mp_bitcnt_t next=prec>bits-prec?bits:2*prec;
        mpz_mul(c->tmp,c->den,c->inv);
        mpz_fdiv_r_2exp(c->tmp,c->tmp,next);
        mpz_ui_sub(c->tmp,2,c->tmp);
        mpz_mul(c->inv,c->inv,c->tmp);
        mpz_fdiv_r_2exp(c->inv,c->inv,next);
        prec=next;
    }
    mpz_mul(c->tmp,c->den,c->inv);
    mpz_fdiv_r_2exp(c->tmp,c->tmp,bits);
    if(mpz_cmp_ui(c->tmp,1)) die("inverse readback");
    return 1;
}
static int construct(ctx *c,unsigned long m,double deadline,
                     unsigned long *phi_out,mp_bitcnt_t *prec_out) {
    unsigned long p[MAX_FACTORS],phi;
    unsigned n=factor_distinct(m,p,&phi);
    mp_bitcnt_t L=(mp_bitcnt_t)((UINT64_C(317)*phi+49)/50+3);
    if(!L || L>MAX_PREC) die("precision admission");
    *phi_out=phi; *prec_out=L;
    long val=0;
    mpz_set_ui(c->num,1); mpz_set_ui(c->den,1);
    for(unsigned mask=0;mask<(1U<<n);++mask) {
        if(now()>=deadline) return 0;
        int sign;
        unsigned long d=divisor(m,p,n,mask,&sign);
        unsigned v=valuation(d);
        mp_bitcnt_t bits=L+v;
        if(!pow_truncated(c->a,81,d,bits,deadline) ||
           !pow_truncated(c->b,41,d,bits,deadline)) return 0;
        mpz_sub(c->term,c->a,c->b);
        mpz_fdiv_r_2exp(c->term,c->term,bits);
        if(mpz_sgn(c->term)<=0 || mpz_scan1(c->term,0)!=v)
            die("term valuation mismatch");
        mpz_fdiv_q_2exp(c->term,c->term,v);
        if(!mpz_odd_p(c->term)) die("odd part");
        if(sign>0) {
            mpz_mul(c->num,c->num,c->term);
            mpz_fdiv_r_2exp(c->num,c->num,L);
        } else {
            mpz_mul(c->den,c->den,c->term);
            mpz_fdiv_r_2exp(c->den,c->den,L);
        }
        val+=sign*(long)v;
    }
    if(val<0 || (mp_bitcnt_t)val>=L) die("valuation sum");
    if(!inverse_odd(c,L,deadline)) return 0;
    mpz_mul(c->f,c->num,c->inv);
    mpz_fdiv_r_2exp(c->f,c->f,L);
    mpz_mul_2exp(c->f,c->f,(mp_bitcnt_t)val);
    mpz_fdiv_r_2exp(c->f,c->f,L);
    if(mpz_sgn(c->f)<=0 || mpz_scan1(c->f,0)!=(mp_bitcnt_t)val ||
       mpz_sizeinbase(c->f,2)>L) die("reconstructed value bounds");
    return 1;
}
/* Independent ordinary exact quotient, deliberately bounded to small
 * reference orders. The large-order path does not call this routine. */
static int direct_reference(ctx *c,unsigned long m,double deadline) {
    if(m>30030UL) die("reference order bound");
    unsigned long p[MAX_FACTORS],phi;
    unsigned n=factor_distinct(m,p,&phi);
    mpz_set_ui(c->num,1); mpz_set_ui(c->den,1);
    for(unsigned mask=0;mask<(1U<<n);++mask) {
        if(now()>=deadline) return 0;
        int sign;
        unsigned long d=divisor(m,p,n,mask,&sign);
        mpz_ui_pow_ui(c->a,81,d); mpz_ui_pow_ui(c->b,41,d);
        mpz_sub(c->term,c->a,c->b);
        if(sign>0) mpz_mul(c->num,c->num,c->term);
        else mpz_mul(c->den,c->den,c->term);
    }
    if(!mpz_divisible_p(c->num,c->den)) die("reference quotient");
    mpz_divexact(c->ref,c->num,c->den);
    return 1;
}
static void self_test(ctx *c,double deadline) {
    /* Exact integer confirmation of the rational logarithm bound. */
    mpz_ui_pow_ui(c->a,81,50);
    if(mpz_sizeinbase(c->a,2)>317) die("precision constant");
    for(unsigned long m=1;m<=128;++m) {
        unsigned long phi; mp_bitcnt_t L;
        if(!construct(c,m,deadline,&phi,&L) ||
           !direct_reference(c,m,deadline)) die("self-test budget");
        if(mpz_cmp(c->f,c->ref)) die("small exact quotient mismatch");
    }
    /* Explicitly check product decomposition for small orders. */
    for(unsigned long m=1;m<=32;++m) {
        mpz_t product,expected,other;
        mpz_inits(product,expected,other,NULL);
        mpz_set_ui(product,1);
        for(unsigned long d=1;d<=m;++d) if(m%d==0) {
            unsigned long phi; mp_bitcnt_t L;
            if(!construct(c,d,deadline,&phi,&L)) die("product test budget");
            mpz_mul(product,product,c->f);
        }
        mpz_ui_pow_ui(expected,81,m); mpz_ui_pow_ui(other,41,m);
        mpz_sub(expected,expected,other);
        if(mpz_cmp(product,expected)) die("small product identity");
        mpz_clears(product,expected,other,NULL);
    }
    puts("CYCLOTOMIC_SELF_TEST_OK quotient_cases=128 product_cases=32");
}
static void verify_factor(ctx *c) {
    if(mpz_cmp_ui(c->g,1)<=0 || mpz_sizeinbase(c->g,2)>=D)
        die("proper factor bound");
    /* Independent left-to-right exponentiation modulo the found factor. */
    mpz_set_ui(c->z,1);
    for(int bit=27;bit>=0;--bit) {
        mpz_mul(c->z,c->z,c->z); mpz_mod(c->z,c->z,c->g);
        if((D>>bit)&1UL) {
            mpz_mul_2exp(c->z,c->z,1);
            if(mpz_cmp(c->z,c->g)>=0) mpz_sub(c->z,c->z,c->g);
        }
    }
    mpz_mul_ui(c->z,c->z,41); mpz_sub_ui(c->z,c->z,81);
    if(!mpz_divisible_p(c->z,c->g)) die("factor verification");
}
static void report_factor(ctx *c,unsigned long m,double start) {
    verify_factor(c);
    FILE *f=fopen(FACTOR_FILE,"wx");
    if(!f) die("factor receipt unavailable");
    if(!mpz_out_str(f,16,c->g) || fputc('\n',f)==EOF || fflush(f))
        die("factor write");
    if(fclose(f)) die("factor close");
    f=fopen(FACTOR_FILE,"r");
    if(!f) die("factor reopen");
    if(!mpz_inp_str(c->z,f,16) || mpz_cmp(c->z,c->g)) die("factor readback");
    if(fclose(f)) die("factor close");
    size_t bits=mpz_sizeinbase(c->g,2);
    printf("Q41_FACTOR_VERIFIED cyclotomic_order=%lu factor_bits=%zu elapsed_s=%.6f file=%s\n",
           m,bits,now()-start,FACTOR_FILE);
    if(bits<=16384) gmp_printf("FACTOR_DECIMAL=%Zd\n",c->g);
    puts("Q41_COMPOSITE exact proper divisor verified; no full chain");
}
/* Return -1 for unfinished, 0 for gcd=1, 1 for verified factor. */
static int screen(ctx *c,unsigned long m,double deadline,double start) {
    if(now()>=deadline) return -1;
    double begin=now();
    unsigned long phi; mp_bitcnt_t L;
    if(!construct(c,m,deadline,&phi,&L)) return -1;
    double build=now()-begin;
    if(m==30030UL || m==4096UL) {
        double refstart=now();
        if(!direct_reference(c,m,deadline)) return -1;
        if(mpz_cmp(c->f,c->ref)) die("medium exact quotient mismatch");
        printf("CONSTRUCTION_COMPARE order=%lu truncated_s=%.6f direct_s=%.6f\n",
               m,build,now()-refstart);
    }
    size_t fbits=mpz_sizeinbase(c->f,2);
    if(now()>=deadline) return -1;
    double gcdstart=now();
    mpz_set_ui(c->z,2);
    mpz_powm_ui(c->r,c->z,D,c->f);
    mpz_mul_ui(c->r,c->r,41); mpz_sub_ui(c->r,c->r,81);
    mpz_gcd(c->g,c->r,c->f);
    printf("CYCLOTOMIC_RESULT order=%lu phi=%lu precision_bits=%lu modulus_bits=%zu construction_s=%.6f gcd_s=%.6f\n",
           m,phi,(unsigned long)L,fbits,build,now()-gcdstart);
    if(mpz_cmp_ui(c->g,1)>0) {report_factor(c,m,start);return 1;}
    if(mpz_cmp_ui(c->g,1)) die("unexpected gcd");
    printf("CYCLOTOMIC_ORDER_EXCLUDED m=%lu gcd=1\n",m);
    return 0;
}
static void add_order(order *o,unsigned *n,unsigned long m) {
    for(unsigned i=0;i<*n;++i) if(o[i].m==m) return;
    if(*n>=MAX_ORDERS) die("order capacity");
    o[*n]=(order){m,0}; ++*n;
}
static void add_divisors(order *o,unsigned *n,unsigned long m) {
    for(unsigned long d=1;d<=m/d;++d) if(m%d==0) {
        add_order(o,n,d); add_order(o,n,m/d);
    }
}
static int compare_order(const void *a,const void *b) {
    unsigned long x=((const order*)a)->m,y=((const order*)b)->m;
    return (x>y)-(x<y);
}
static void coverage(const order *o,unsigned n,unsigned long base) {
    unsigned total=0,done=0;
    for(unsigned i=0;i<n;++i) if(base%o[i].m==0) {
        ++total; done+=(unsigned)o[i].done;
    }
    printf("DIVISOR_COVERAGE base=%lu completed=%u total=%u status=%s\n",
           base,done,total,done==total?"COMPLETE":"PARTIAL");
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0); alarm(80);
    double start=now(),deadline=start+SOFT_SECONDS;
    ctx c; init(&c); self_test(&c,deadline);
    puts("CYCLOTOMIC_PREFLIGHT_ONLY no full-size candidate constructed");
    static const unsigned long bases[]={4096,30030,720720,9699690};
    order o[MAX_ORDERS]; unsigned n=0;
    for(unsigned i=0;i<sizeof bases/sizeof *bases;++i) add_divisors(o,&n,bases[i]);
    qsort(o,n,sizeof *o,compare_order);
    int found=0,unfinished=0;
    /* Priority checks characterize the largest selected moduli before
       spending the remainder of the budget on lower divisor coverage. */
    for(unsigned j=0;j<sizeof bases/sizeof *bases;++j) {
        int rc=screen(&c,bases[j],deadline,start);
        if(rc==1){found=1;goto done;}
        if(rc<0){unfinished=1;goto done;}
        for(unsigned i=0;i<n;++i) if(o[i].m==bases[j]) o[i].done=1;
    }
    for(unsigned i=0;i<n;++i) {
        if(o[i].done) continue;
        int rc=screen(&c,o[i].m,deadline,start);
        if(rc==1){found=1;goto done;}
        if(rc<0){unfinished=1;goto done;}
        o[i].done=1;
    }
done:
    if(!found) {
        for(unsigned j=0;j<sizeof bases/sizeof *bases;++j) coverage(o,n,bases[j]);
        printf("CYCLOTOMIC_NO_FACTOR partial=%d elapsed_s=%.6f\n",unfinished,now()-start);
        puts("PRESIEVE_NOT_PRIMALITY");
    }
    clear_ctx(&c);
    puts("CYCLOTOMIC_PREFLIGHT_COMPLETE no full-chain computation launched");
    alarm(0); return 0;
}
