/*
 * C_LOCAL_1H, round 56 -- exact packed quadratic-extension radix-4 NTT.
 * Prepared only; no automatic execution or additional worker request.
 * Native LP64 GNU C with OpenMP and existing GMP. No installation.
 *
 * p=2^63-125829121, i^2=-1, omega of exact order 2^23 and norm 1.
 * Q41 = 41*2^D-81, D=136279842. Centered scaled residue y=x/41
 * obeys y_next=41*y^2 mod Q41. m=2^23 mixed-radix digits.
 * Use real-field weights w_j=2^s_j*gamma^j, gamma^m=81/(41*2^D).
 * Pack consecutive weighted digits into fp2, n=m/2=4^11.
 * Forward DIF radix 4, paired conjugate spectral reconstruction,
 * inverse DIT radix 4, with normalization fused into inverse weights.
 * Carry recovery uses signed coefficients and one small quotient by 41.
 *
 * The source contains a recursive Lucas certificate of p, independently
 * checked with ordinary remainder arithmetic. Small NTT and exact GMP
 * checks precede any full-size benchmark. All arithmetic is integer exact.
 * --full permits at most two full-size single-square comparisons.
 * It CANNOT launch a full exponentiation or a primality test.
 * Default is small checks only. Projections are not measured full tests.
 * No hashing, uploads, new dependencies or change to the worker scheduler.
 *
 * Suggested separate native-worker admission, NOT executed here:
 * cc -O3 -march=native -std=c11 -Wall -Wextra -fopenmp \
 *   q41_radix4_ntt_benchmark.c -lgmp -o q41_radix4_ntt_benchmark
 * timeout --kill-after=2s 90s ./q41_radix4_ntt_benchmark --full
 */
#define _POSIX_C_SOURCE 200809L
#include <gmp.h>
#include <stdint.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <omp.h>

#if ULONG_MAX < UINT64_MAX
#error Native LP64 unsigned long required
#endif
_Static_assert((-1 >> 1)==-1,"Arithmetic signed right shift required");
typedef uint64_t u64;
typedef __uint128_t u128;
typedef struct {u64 re,im;} fp2;
#define P UINT64_C(9223372036728946687)
#define C UINT64_C(125829121)
#define MASK UINT64_C(9223372036854775807)
#define ROOT_RE UINT64_C(4984004637115342013)
#define ROOT_IM UINT64_C(7123683555490661129)
#define GAMMA_FULL UINT64_C(1518128513470343766)
#define D_FULL UINT64_C(136279842)
#define E_FULL (D_FULL-1)
#define M_FULL (UINT32_C(1)<<23)
#define SOFT_SECONDS 70.0
#define MAX_FULL_CHECKS 2U

typedef struct {
    uint32_t m,n,lgm,lgn,q;
    u64 D,gamma,step0,step1,invstep0,invstep1,ninv,bound;
    fp2 omega,*tab,*z;
    u64 *words;
    size_t nw;
    mpz_t mod,half,tmp;
} plan;
typedef struct {
    double encode,forward,spectral,inverse,decode,total;
} timing;

static void die(const char *msg) {
    fprintf(stderr,"RADIX4_Q41_ERROR %s\n",msg);exit(3);
}
static double now(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) die("clock");
    return (double)t.tv_sec+1e-9*(double)t.tv_nsec;
}
static void *alloc64(size_t n,size_t size) {
    void *p=NULL;
    if(!size || n>SIZE_MAX/size || posix_memalign(&p,64,n*size))
        die("aligned allocation");
    return p;
}
static inline u64 fa(u64 a,u64 b) {
    u64 r=a+b;return r>=P?r-P:r;
}
static inline u64 fs(u64 a,u64 b) {return a>=b?a-b:a+P-b;}
static inline u64 fn(u64 a) {return a?P-a:0;}
static inline u64 fh(u64 a) {return (a+((a&1)?P:0))>>1;}
static inline u64 fm(u64 a,u64 b) {
    u128 z=(u128)a*b;
    z=(z&MASK)+(u128)C*(z>>63);
    z=(z&MASK)+(u128)C*(z>>63);
    u64 r=(u64)z;
    return r>=P?r-P:r;
}
static u64 fpow(u64 a,u64 e) {
    u64 r=1;
    while(e) {if(e&1) r=fm(r,a);a=fm(a,a);e>>=1;}
    return r;
}
static inline fp2 ca(fp2 a,fp2 b) {return (fp2){fa(a.re,b.re),fa(a.im,b.im)};}
static inline fp2 cs(fp2 a,fp2 b) {return (fp2){fs(a.re,b.re),fs(a.im,b.im)};}
static inline fp2 cc(fp2 a) {return (fp2){a.re,fn(a.im)};}
static inline fp2 ci(fp2 a) {return (fp2){fn(a.im),a.re};}
static inline fp2 cmi(fp2 a) {return (fp2){a.im,fn(a.re)};}
static inline fp2 ch(fp2 a) {return (fp2){fh(a.re),fh(a.im)};}
static inline fp2 cm(fp2 a,fp2 b) {
    u64 ac=fm(a.re,b.re),bd=fm(a.im,b.im);
    u64 cross=fm(fa(a.re,a.im),fa(b.re,b.im));
    return (fp2){fs(ac,bd),fs(fs(cross,ac),bd)};
}
static inline fp2 cq(fp2 a) {
    u64 ab=fm(a.re,a.im);
    return (fp2){fm(fa(a.re,a.im),fs(a.re,a.im)),fa(ab,ab)};
}
static fp2 cpow(fp2 a,u64 e) {
    fp2 r={1,0};
    while(e) {if(e&1) r=cm(r,a);a=cq(a);e>>=1;}
    return r;
}
static int eq(fp2 a,fp2 b) {return a.re==b.re&&a.im==b.im;}
static u64 gcd64(u64 a,u64 b) {while(b){u64 r=a%b;a=b;b=r;}return a;}
static u64 refpow(u64 a,u64 e,u64 p) {
    u64 r=1;
    a%=p;
    while(e) {
        if(e&1) r=(u64)((u128)r*a%p);
        a=(u64)((u128)a*a%p);e>>=1;
    }
    return r;
}
/* Recursive complete factorization / Lucas witnesses.
 * All listed factors precede their dependent certificate. */
typedef struct {u64 q,g;unsigned n;u64 f[12];} cert;
static void certify_field(void) {
    static const cert list[]={
        {3,2,1,{2}},
        {5,2,2,{2,2}},
        {61,2,4,{2,2,3,5}},
        {101,2,4,{2,2,5,5}},
        {193,5,7,{2,2,2,2,2,2,3}},
        {769,11,9,{2,2,2,2,2,2,2,2,3}},
        {1931,2,3,{2,5,193}},
        {3863,5,2,{2,1931}},
        {7727,5,2,{2,3863}},
        {112659661,2,9,{2,2,3,3,3,3,3,5,7727}},
        {UINT64_C(82466871853),2,5,{2,2,3,61,112659661}},
        {UINT64_C(15220085869189681),31,8,{2,2,2,2,3,5,769,UINT64_C(82466871853)}},
        {P,3,4,{2,3,101,UINT64_C(15220085869189681)}}
    };
    for(unsigned j=0;j<sizeof list/sizeof *list;++j) {
        const cert *v=&list[j];
        u128 product=1;
        if(refpow(v->g,v->q-1,v->q)!=1) die("Lucas Fermat check");
        for(unsigned k=0;k<v->n;++k) {
            u64 f=v->f[k];int established=(f==2);
            for(unsigned l=0;l<j;++l) if(list[l].q==f) established=1;
            if(!established) die("Lucas factor not certified");
            product*=f;
            u64 r=refpow(v->g,(v->q-1)/f,v->q);
            if(gcd64(r?r-1:v->q-1,v->q)!=1)
                die("Lucas witness check");
        }
        if(product!=v->q-1) die("Lucas complete factorization");
    }
    fp2 w={ROOT_RE,ROOT_IM};
    if(P%4!=3 || !eq(cpow(w,M_FULL),(fp2){1,0}) ||
       !eq(cpow(w,M_FULL/4),(fp2){0,1}) ||
       !eq(cm(w,cc(w)),(fp2){1,0})) die("extension root certificate");
    u64 alpha=fm(81,fm(fpow(41,P-2),fpow(fpow(2,P-2),D_FULL)));
    if(alpha!=UINT64_C(887558088951141326) ||
       fpow(GAMMA_FULL,M_FULL)!=alpha) die("full twist certificate");
    printf("AUXILIARY_FIELD_CERTIFIED p=%" PRIu64 " root_order=%u\n",P,M_FULL);
}
static u64 rng_state=UINT64_C(912345678901234567);
static u64 rnd(void) {
    rng_state=rng_state*UINT64_C(6364136223846793005)+UINT64_C(1442695040888963407);
    return rng_state%P;
}
static void check_field(void) {
    static const u64 edges[]={0,1,P-1,P-2,P/2,UINT64_C(4294967295)};
    unsigned count=0;
    for(unsigned i=0;i<sizeof edges/sizeof *edges;++i)
        for(unsigned j=0;j<sizeof edges/sizeof *edges;++j) {
            u64 a=edges[i],b=edges[j];
            if(fm(a,b)!=(u64)((u128)a*b%P)) die("field boundary product");
            ++count;
        }
    for(unsigned j=0;j<4096;++j) {
        u64 a=rnd(),b=rnd();
        if(fm(a,b)!=(u64)((u128)a*b%P)) die("field product reference");
        ++count;
    }
    printf("FIELD_FOLD_CHECK_OK cases=%u\n",count);
}
static unsigned log2exact(uint32_t m) {
    unsigned l=0;uint32_t x=m;
    if(!m||(m&(m-1))) die("transform length");
    while(x>1){++l;x>>=1;}return l;
}
static inline uint32_t pos(const plan *s,uint32_t i) {
    return (uint32_t)((s->D*i+s->m-1)>>s->lgm);
}
static void plan_init(plan *s,u64 D,uint32_t m) {
    memset(s,0,sizeof *s);
    if(D>D_FULL || D<16 || (D&1) || m<8 || m>M_FULL)
        die("plan range");
    s->D=D;s->m=m;s->n=m/2;s->lgm=log2exact(m);s->lgn=s->lgm-1;
    if(s->lgn&1) die("half-length must be a power of four");
    s->q=(uint32_t)(D/m);
    if(s->q<2||s->q>30) die("digit width");
    u64 r=D%m,shorts=m-r,high=(UINT64_C(41)<<s->q)/2+1;
    u128 bound=(u128)162*(
        (u128)r*((u128)1<<(2*s->q))+
        (u128)(shorts-1)*((u128)1<<(2*(s->q-1)))+
        (u128)high*high);
    if(2*bound>=P) die("coefficient range does not fit signed field");
    s->bound=(u64)bound;
    if(D==D_FULL && m==M_FULL &&
       s->bound!=UINT64_C(2535549040438935714)) die("full-size bound");
    fp2 root={ROOT_RE,ROOT_IM};
    s->omega=cpow(root,M_FULL/m);
    if(!eq(cpow(s->omega,m/4),(fp2){0,1}) ||
       !eq(cpow(s->omega,m),(fp2){1,0})) die("plan primitive root");
    u64 alpha=fm(81,fm(fpow(41,P-2),fpow(fpow(2,P-2),D)));
    u64 h=(P-1)/2,exponent=1;
    if(fpow(alpha,h)!=1) die("twist not a quadratic residue");
    for(unsigned j=0;j<s->lgm;++j) exponent=(exponent+(exponent&1)*h)>>1;
    if((u64)((u128)m*exponent%h)!=1) die("twist exponent inverse");
    s->gamma=fpow(alpha,exponent);
    if(fpow(s->gamma,m)!=alpha) die("twist root");
    if(D==D_FULL && m==M_FULL && s->gamma!=GAMMA_FULL) die("full gamma");
    s->step0=fm(s->gamma,UINT64_C(1)<<s->q);
    s->step1=fa(s->step0,s->step0);
    s->invstep0=fpow(s->step0,P-2);
    s->invstep1=fh(s->invstep0);
    s->ninv=fpow(s->n,P-2);
    s->z=alloc64(s->n,sizeof *s->z);
    uint32_t quarter=m/4;
    s->tab=alloc64(quarter,sizeof *s->tab);
    s->nw=(size_t)((D+6+63)/64+1);
    s->words=alloc64(s->nw,sizeof *s->words);
    #pragma omp parallel if(quarter>=65536)
    {
        unsigned id=(unsigned)omp_get_thread_num(),nt=(unsigned)omp_get_num_threads();
        uint32_t lo=(uint32_t)((u64)quarter*id/nt);
        uint32_t hi=(uint32_t)((u64)quarter*(id+1)/nt);
        fp2 w=cpow(s->omega,lo);
        for(uint32_t j=lo;j<hi;++j){s->tab[j]=w;w=cm(w,s->omega);}
    }
    if(!eq(s->tab[0],(fp2){1,0}) ||
       !eq(cm(s->tab[quarter-1],s->omega),(fp2){0,1}))
        die("twiddle table endpoints");
    mpz_inits(s->mod,s->half,s->tmp,NULL);
    mpz_set_ui(s->mod,41);mpz_mul_2exp(s->mod,s->mod,D);
    mpz_sub_ui(s->mod,s->mod,81);
    mpz_fdiv_q_2exp(s->half,s->mod,1);
}
static void plan_clear(plan *s) {
    free(s->z);free(s->tab);free(s->words);
    mpz_clears(s->mod,s->half,s->tmp,NULL);
}
static inline fp2 tw(const plan *s,uint32_t e) {
    e&=s->m-1;
    uint32_t quadrant=e>>(s->lgm-2);
    fp2 a=s->tab[e&(s->m/4-1)];
    switch(quadrant) {
        case 0:return a;
        case 1:return ci(a);
        case 2:return (fp2){fn(a.re),fn(a.im)};
        default:return cmi(a);
    }
}
static inline uint32_t rev4(uint32_t x,unsigned bits) {
    x=((x&UINT32_C(0x33333333))<<2)|((x>>2)&UINT32_C(0x33333333));
    x=((x&UINT32_C(0x0f0f0f0f))<<4)|((x>>4)&UINT32_C(0x0f0f0f0f));
    x=((x&UINT32_C(0x00ff00ff))<<8)|((x>>8)&UINT32_C(0x00ff00ff));
    x=(x<<16)|(x>>16);
    return x>>(32-bits);
}
static inline void butterfly(fp2 a,fp2 b,fp2 c,fp2 d,int inverse,fp2 *out) {
    fp2 x=ca(a,c),y=cs(a,c),z=ca(b,d),t=cs(b,d);
    t=inverse?cmi(t):ci(t);
    out[0]=ca(x,z);out[1]=ca(y,t);
    out[2]=cs(x,z);out[3]=cs(y,t);
}
/* Positive-sign DFT, natural input to base-four digit-reversed output. */
static void forward(plan *s) {
    for(uint32_t len=s->n;len>=4;len>>=2) {
        uint32_t q=len/4,stride=s->m/len;
        #pragma omp parallel for schedule(static) if(s->n>=65536)
        for(uint32_t b=0;b<s->n/4;++b) {
            uint32_t j=b&(q-1),k=4*(b-j)+j;
            fp2 a[4];
            butterfly(s->z[k],s->z[k+q],s->z[k+2*q],s->z[k+3*q],0,a);
            s->z[k]=a[0];
            for(uint32_t t=1;t<=3;++t)
                s->z[k+t*q]=j?cm(a[t],tw(s,t*j*stride)):a[t];
        }
    }
}
/* Unnormalized inverse, digit-reversed input to natural output. */
static void inverse(plan *s) {
    for(uint32_t len=4;len<=s->n;len<<=2) {
        uint32_t q=len/4,stride=s->m/len;
        #pragma omp parallel for schedule(static) if(s->n>=65536)
        for(uint32_t b=0;b<s->n/4;++b) {
            uint32_t j=b&(q-1),k=4*(b-j)+j;
            fp2 a[4],r[4];a[0]=s->z[k];
            for(uint32_t t=1;t<=3;++t)
                a[t]=j?cm(s->z[k+t*q],cc(tw(s,t*j*stride))):s->z[k+t*q];
            butterfly(a[0],a[1],a[2],a[3],1,r);
            for(uint32_t t=0;t<4;++t) s->z[k+t*q]=r[t];
        }
    }
}
/* Each disjoint pair is owned by its smaller array index.
 * Only that iteration reads or writes the pair. Thus in-place OpenMP
 * recombination has no overlapping accesses between pair owners.
 */
static void spectrum(plan *s) {
    #pragma omp parallel for schedule(static) if(s->n>=65536)
    for(uint32_t i=0;i<s->n;++i) {
        uint32_t k=rev4(i,s->lgn);
        uint32_t j=rev4((s->n-k)&(s->n-1),s->lgn);
        if(i>j) continue;
        fp2 a=s->z[i],b=cc(s->z[j]);
        fp2 E=ch(ca(a,b)),O=cmi(ch(cs(a,b)));
        fp2 F=ca(cq(E),cq(cm(tw(s,k),O)));
        fp2 G=cm(E,O);G=ca(G,G);
        if(i==j && (F.im||G.im)) die("self-conjugate frequency");
        s->z[i]=ca(F,ci(G));
        if(i!=j) s->z[j]=ca(cc(F),ci(cc(G)));
    }
}
static inline u64 get_digit(const plan *s,uint32_t i,unsigned width) {
    unsigned off=i&63;size_t j=i>>6;
    u64 v=s->words[j]>>off;
    if(off+width>64) v|=s->words[j+1]<<(64-off);
    return v&((UINT64_C(1)<<width)-1);
}
static inline void put_digit(plan *s,uint32_t i,unsigned width,u64 v) {
    unsigned off=i&63;size_t j=i>>6;
    s->words[j]|=v<<off;
    if(off+width>64) s->words[j+1]|=v>>(64-off);
}
static inline u64 encode_signed(int64_t v) {
    return v<0?P-(u64)(-v):(u64)v;
}
static void center(const plan *s,mpz_t x) {
    if(mpz_sgn(x)<0 || mpz_cmp(x,s->mod)>=0) mpz_mod(x,x,s->mod);
    if(mpz_cmp(x,s->half)>0) mpz_sub(x,x,s->mod);
}
/* Linear-time export of magnitude, then signed balanced digits.
 * Last digit has six extra bits to accommodate the coefficient 41.
 */
static void pack(plan *s,const mpz_t y) {
    if(mpz_cmpabs(y,s->half)>0) die("noncentered input");
    memset(s->words,0,s->nw*sizeof *s->words);
    size_t used=0;mpz_export(s->words,&used,-1,sizeof(u64),0,0,y);
    if(used>s->nw) die("export length");
    u64 weight=1,carry=0;uint32_t at=0;
    int sign=mpz_sgn(y)<0?-1:1;
    for(uint32_t i=0;i<s->m;++i) {
        uint32_t next=pos(s,i+1);unsigned width=next-at;
        if(width!=s->q&&width!=s->q+1) die("mixed-radix width");
        u64 base=UINT64_C(1)<<width;
        int64_t v;
        if(i+1==s->m) {
            v=(int64_t)(get_digit(s,at,width+6)+carry);
        } else {
            u64 raw=get_digit(s,at,width)+carry;
            carry=raw>=base/2;
            v=(int64_t)raw-(carry?(int64_t)base:0);
        }
        v*=sign;
        u64 u=fm(encode_signed(v),weight);
        if(i&1) s->z[i/2].im=u;else s->z[i/2].re=u;
        weight=fm(weight,width==s->q?s->step0:s->step1);
        at=next;
    }
    if(at!=s->D || weight!=fm(81,fpow(41,P-2)))
        die("packing weight closure");
}
/* Recover exact signed coefficients, fused 41/n and inverse weight.
 * The final carry c represents c*2^D. Euclidean c=41*q+r permits
 * replacement by 81*q+r*2^D. Only small-word division is required.
 */
static void unpack(plan *s,mpz_t out) {
    memset(s->words,0,s->nw*sizeof *s->words);
    u64 weight=fm(41,s->ninv);int64_t carry=0;uint32_t at=0;
    for(uint32_t i=0;i<s->m;++i) {
        uint32_t next=pos(s,i+1);unsigned width=next-at;
        u64 v=(i&1)?s->z[i/2].im:s->z[i/2].re;
        u64 a=fm(v,weight),mag=a<=P/2?a:P-a;
        if(mag>s->bound) die("signed coefficient bound");
        int64_t coeff=a<=P/2?(int64_t)a:-(int64_t)(P-a);
        /* Width>=2, |coeff|<P/2, hence |carry|<=ceil(P/6)+1;
           the signed sum stays within int64_t. */
        int64_t accum=coeff+carry;
        u64 low=(u64)accum&((UINT64_C(1)<<width)-1);
        carry=accum>>width;
        put_digit(s,at,width,low);
        weight=fm(weight,width==s->q?s->invstep0:s->invstep1);
        at=next;
    }
    if(at!=s->D) die("unpack width");
    mpz_import(out,s->nw,-1,sizeof(u64),0,0,s->words);
    int64_t q=carry/41,r=carry%41;
    if(r<0){r+=41;--q;}
    mpz_set_si(s->tmp,(long)q);mpz_mul_ui(s->tmp,s->tmp,81);
    mpz_add(out,out,s->tmp);
    mpz_set_ui(s->tmp,(unsigned long)r);
    mpz_mul_2exp(s->tmp,s->tmp,s->D);mpz_add(out,out,s->tmp);
    if(mpz_sgn(out)<0) mpz_add(out,out,s->mod);
    if(mpz_cmp(out,s->mod)>=0) mpz_sub(out,out,s->mod);
    if(mpz_sgn(out)<0||mpz_cmp(out,s->mod)>=0) {
        if(s->D==D_FULL) die("full carry normalization bound");
        mpz_mod(out,out,s->mod);
    }
    if(mpz_cmp(out,s->half)>0) mpz_sub(out,out,s->mod);
}
static timing square(plan *s,mpz_t y) {
    timing t;double begin=now(),a=begin,b;
    pack(s,y);b=now();t.encode=b-a;a=b;
    forward(s);b=now();t.forward=b-a;a=b;
    spectrum(s);b=now();t.spectral=b-a;a=b;
    inverse(s);b=now();t.inverse=b-a;a=b;
    unpack(s,y);b=now();t.decode=b-a;t.total=b-begin;
    return t;
}
/* Independent GMP exact square. Outside measured NTT interval. */
static timing checked_square(plan *s,mpz_t y,double *reference_s) {
    mpz_t ref;mpz_init(ref);
    double begin=now();
    mpz_mul(ref,y,y);mpz_mul_ui(ref,ref,41);
    mpz_mod(ref,ref,s->mod);center(s,ref);
    *reference_s=now()-begin;
    timing t=square(s,y);
    if(mpz_cmp(ref,y)) die("exact GMP scaled square mismatch");
    mpz_clear(ref);
    return t;
}
static void check_raw_convolution(plan *s) {
    if(s->m>512) die("raw quadratic reference bound");
    u64 *u=alloc64(s->m,sizeof *u),*r=alloc64(s->m,sizeof *r);
    fp2 *orig=alloc64(s->n,sizeof *orig);
    for(uint32_t i=0;i<s->n;++i)
        s->z[i]=(fp2){rnd(),rnd()};
    memcpy(orig,s->z,s->n*sizeof *orig);
    forward(s);inverse(s);
    for(uint32_t i=0;i<s->n;++i)
        if(s->z[i].re!=fm(orig[i].re,s->n) ||
           s->z[i].im!=fm(orig[i].im,s->n)) die("radix4 round trip");
    for(uint32_t i=0;i<s->m;++i) u[i]=rnd();
    memset(r,0,s->m*sizeof *r);
    for(uint32_t i=0;i<s->m;++i)
        for(uint32_t j=0;j<s->m;++j) {
            uint32_t k=(i+j)&(s->m-1);
            r[k]=fa(r[k],fm(u[i],u[j]));
        }
    for(uint32_t i=0;i<s->n;++i) s->z[i]=(fp2){u[2*i],u[2*i+1]};
    forward(s);spectrum(s);inverse(s);
    for(uint32_t i=0;i<s->n;++i)
        if(fm(s->z[i].re,s->ninv)!=r[2*i] ||
           fm(s->z[i].im,s->ninv)!=r[2*i+1]) die("packed convolution reference");
    free(orig);free(r);free(u);
}
static void small_tests(gmp_randstate_t rs) {
    static const struct {u64 D;uint32_t m;} sizes[]={
        {30,8},{86,32},{350,128},{1400,512}
    };
    unsigned convolutions=0,squares=0;
    mpz_t y;mpz_init(y);double ref;
    for(unsigned j=0;j<sizeof sizes/sizeof *sizes;++j) {
        plan s;plan_init(&s,sizes[j].D,sizes[j].m);
        for(unsigned k=0;k<5;++k){check_raw_convolution(&s);++convolutions;}
        mpz_set_ui(y,0);checked_square(&s,y,&ref);++squares;
        mpz_set_ui(y,1);checked_square(&s,y,&ref);++squares;
        mpz_set_si(y,-1);checked_square(&s,y,&ref);++squares;
        mpz_set(y,s.half);checked_square(&s,y,&ref);++squares;
        mpz_neg(y,s.half);checked_square(&s,y,&ref);++squares;
        for(unsigned k=0;k<8;++k) {
            mpz_urandomm(y,rs,s.mod);center(&s,y);
            checked_square(&s,y,&ref);++squares;
        }
        plan_clear(&s);
    }
    mpz_clear(y);
    printf("SMALL_NTT_REFERENCE_OK roundtrips=%u convolutions=%u scaled_squares=%u\n",
           convolutions,convolutions,squares);
}
int main(int argc,char **argv) {
    setvbuf(stdout,NULL,_IOLBF,0);alarm(80);
    int full=argc==2&&!strcmp(argv[1],"--full");
    if(argc>2 || (argc==2&&!full)) die("usage: benchmark [--full]");
    unsigned threads=(unsigned)omp_get_max_threads();
    if(threads>16) threads=16;
    omp_set_dynamic(0);omp_set_num_threads((int)threads);
    double start=now(),deadline=start+SOFT_SECONDS;
    printf("RADIX4_NTT_PREFLIGHT_ONLY threads=%u full=%d gmp=%s\n",
           threads,full,gmp_version);
    certify_field();check_field();
    gmp_randstate_t rs;gmp_randinit_mt(rs);gmp_randseed_ui(rs,20261207UL);
    small_tests(rs);
    if(!full) {
        gmp_randclear(rs);
        puts("RADIX4_SMALL_TESTS_COMPLETE no full-size benchmark launched");
        alarm(0);return 0;
    }
    double t0=now();
    plan s;plan_init(&s,D_FULL,M_FULL);
    printf("FULL_PLAN m=%u packed_n=%u data_bytes=%zu twiddle_bytes=%zu "
           "signed_bound=%" PRIu64 " setup_s=%.6f\n",
           s.m,s.n,(size_t)s.n*sizeof(fp2),(size_t)s.m/4*sizeof(fp2),
           s.bound,now()-t0);
    mpz_t y;mpz_init(y);
    unsigned completed=0;double sum=0,last_wall=0;
    for(unsigned j=0;j<MAX_FULL_CHECKS;++j) {
        if(now()>=deadline || (j&&now()+1.25*last_wall>=deadline)) break;
        double wall=now();
        mpz_urandomm(y,rs,s.mod);center(&s,y);
        double ref;timing t=checked_square(&s,y,&ref);
        if(t.total<=0) die("invalid measurement");
        last_wall=now()-wall;++completed;sum+=t.total;
        printf("FULL_EXACT_CHECK_OK case=%u gmp_reference_s=%.6f "
               "pack_s=%.6f forward_s=%.6f spectrum_s=%.6f "
               "inverse_s=%.6f carry_s=%.6f complete_square_s=%.6f\n",
               j+1,ref,t.encode,t.forward,t.spectral,t.inverse,t.decode,t.total);
    }
    if(!completed) die("full-size verification not completed within budget");
    double mean=sum/completed;
    printf("PROJECTION_ONLY checked_squares=%u mean_us=%.3f "
           "projected_hours=%.6f required_us=%.6f speedup_needed=%.6f\n",
           completed,mean*1e6,mean*E_FULL/3600.0,3600.0/E_FULL*1e6,
           mean*E_FULL/3600.0);
    mpz_clear(y);plan_clear(&s);gmp_randclear(rs);
    puts("RADIX4_NTT_PREFLIGHT_COMPLETE no full primality computation launched");
    alarm(0);return 0;
}
