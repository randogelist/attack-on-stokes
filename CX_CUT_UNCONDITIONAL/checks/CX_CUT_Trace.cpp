// Exact finite level-one trace check for the CX_CUT divisor prefix m <= 115.
// C++17, GNU MP C++ interface.  No floating point, external input or Lean.
// This is an independent arithmetic check, not a Lean proof.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Series = std::vector<Z>;
using Word = std::uint64_t;
using Buffer = std::vector<Word>;
constexpr unsigned last = 115;
constexpr unsigned stride = 5;  // 320 bits per coefficient
constexpr unsigned bits = 64 * stride;
void require(bool ok, const std::string& msg) {
    if (!ok) throw std::runtime_error(msg);
}
Z power(unsigned n, unsigned k) {
    Z t;
    mpz_ui_pow_ui(t.get_mpz_t(), n, k);
    return t;
}
unsigned cutoff(unsigned k) {
    const Z x = power(3, 4*k);
    Z n;
    if (!mpz_root(n.get_mpz_t(), x.get_mpz_t(), 9)) ++n;
    require(n > 0 && n <= 1000000, "unexpected cutoff");
    const unsigned r = n.get_ui();
    require(power(r-1,9) < x && x <= power(r,9), "cutoff check");
    return r;
}
unsigned dimension(unsigned w) { return w/12 - unsigned(w%12 == 2); }

// 240 sigma_3 for E4, or 504 sigma_5 for B = 1 - E6.
Series lambert(unsigned N, unsigned exponent) {
    Series a(N+1);
    a[0] = (exponent==3 ? 1 : 0);
    for (unsigned d=1; d<=N; ++d) {
        const Z v = power(d,exponent) * (exponent==3 ? 240 : 504);
        for (unsigned n=d; n<=N; n+=d) a[n] += v;
    }
    return a;
}
Z unpack(const Buffer& b, unsigned n) {
    Z v;
    mpz_import(v.get_mpz_t(),stride,-1,sizeof(Word),0,0,b.data()+stride*n);
    return v;
}
// Kronecker substitution.  Every coefficient of every product is
// nonnegative and at most (sum a)^e < 2^320, checked before multiplying.
Buffer packedPower(const Series& a, unsigned e) {
    require(e==2 || e==3, "bad exponent");
    Buffer b(stride*a.size());
    Z sum=0;
    for (std::size_t n=0; n<a.size(); ++n) {
        require(a[n]>=0 && mpz_sizeinbase(a[n].get_mpz_t(),2)<=bits, "digit overflow");
        sum += a[n];
        mpz_export(b.data()+stride*n,nullptr,-1,sizeof(Word),0,0,a[n].get_mpz_t());
    }
    Z mass;
    mpz_pow_ui(mass.get_mpz_t(),sum.get_mpz_t(),e);
    require(mass < power(2,bits), "possible carry");
    Z x,y;
    mpz_import(x.get_mpz_t(),b.size(),-1,sizeof(Word),0,0,b.data());
    const mp_bitcnt_t keep = bits*a.size();
    y = x*x;
    mpz_fdiv_r_2exp(y.get_mpz_t(),y.get_mpz_t(),keep);
    if (e==3) {
        y *= x;
        mpz_fdiv_r_2exp(y.get_mpz_t(),y.get_mpz_t(),keep);
    }
    std::fill(b.begin(),b.end(),Word(0));
    mpz_export(b.data(),nullptr,-1,sizeof(Word),0,0,y.get_mpz_t());
    return b;
}
Z divideDelta(const Z& v) {
    require(mpz_divisible_ui_p(v.get_mpz_t(),1728)!=0, "nonintegral Delta");
    return v/1728;
}
Series largeDelta(unsigned N) {
    const Buffer cube = packedPower(lambert(N,3),3);
    const Series B = lambert(N,5);
    const Buffer sq = packedPower(B,2);
    Series out(N+1);
    for (unsigned n=0; n<=N; ++n)
        out[n] = divideDelta(unpack(cube,n)-unpack(sq,n)+2*B[n]-(n==0?1:0));
    return out;
}
Series conv(const Series& a, const Series& b) {
    require(a.size()==b.size(),"convolution length mismatch");
    Series c(a.size());
    for (std::size_t i=0; i<a.size(); ++i)
        for (std::size_t j=0; i+j<a.size(); ++j)
            c[i+j]+=a[i]*b[j];
    return c;
}
Series seriesPower(const Series& a, unsigned p) {
    Series r(a.size());
    r[0]=1;
    for (unsigned t=0; t<p; ++t) r=conv(r,a);
    return r;
}
using Basis = std::vector<Series>;
Basis directBasis(unsigned w, unsigned N) {
    const Series e4 = lambert(N,3);
    Series e6 = lambert(N,5);
    e6[0]=1;
    for (unsigned i=1; i<=N; ++i) e6[i] = -e6[i];
    Series delta = seriesPower(e4,3);
    const Series sq = conv(e6,e6);
    for (unsigned i=0; i<=N; ++i) delta[i]=divideDelta(delta[i]-sq[i]);
    Basis f(dimension(w)+1);
    const unsigned c=(w%4==2);
    for (unsigned a=1; a<=dimension(w); ++a) {
        require(w>=12*a+6*c && (w-12*a-6*c)%4==0,"basis exponents");
        const unsigned b=(w-12*a-6*c)/4;
        f[a]=conv(seriesPower(delta,a),conv(seriesPower(e4,b),seriesPower(e6,c)));
        for (unsigned n=0; n<=a; ++n) require(f[a][n]==(n==a?1:0),"triangular basis");
    }
    return f;
}
Z trace(unsigned w, unsigned p, const Basis& f) {
    Z t=0;
    for (unsigned a=1; a<=dimension(w); ++a) {
        Series v(a+1);
        for (unsigned n=1; n<=a; ++n) {
            v[n]=f[a][p*n];
            if (n%p==0) v[n]+=power(p,w-1)*f[a][n/p];
        }
        for (unsigned i=1; i<a; ++i) {
            const Z factor=v[i];
            for (unsigned n=1; n<=a; ++n) v[n]-=factor*f[i][n];
        }
        t+=v[a];
    }
    return t;
}
int main() try {
    const unsigned N=cutoff(last/4);
    std::vector<bool> prime(N+1,true);
    prime[0]=prime[1]=false;
    for (unsigned a=2; a<=N/a; ++a) if (prime[a])
        for (unsigned n=a*a; n<=N; n+=a) prime[n]=false;
    unsigned rows=0, checks=0;
    for (unsigned j=4; j<=last; j+=3) {
        const unsigned w=12+2*((j-4)/3), d=dimension(w), k=last/j, limit=cutoff(k);
        Basis f;
        if (w==12) {
            f.resize(2);
            f[1]=largeDelta(limit);
            const auto sample=directBasis(12,256);
            require(std::equal(sample[1].begin(),sample[1].end(),f[1].begin()),"packed cross-check");
            require(f[1][2]==-24 && f[1][3]==252 && f[1][5]==4830,"Delta reference");
        } else if (d) f=directBasis(w,d*limit);
        unsigned count=0;
        for (unsigned p=2; p<=limit; ++p) if (prime[p]) {
            const Z t=trace(w,p,f);
            if (w==24 && p==2) require(t==1080,"trace reference");
            if (t*t > 4*d*d*power(p,w-1))
                throw std::runtime_error("trace bound at w="+std::to_string(w)+" p="+std::to_string(p));
            ++count;
        }
        std::cout << "j="<<j<<" w="<<w<<" d="<<d<<" k_max="<<k<<" N="<<limit
                  <<" prime_checks="<<count<<"\n";
        ++rows;
        checks+=count;
    }
    std::cout<<"PASS  m <= "<<last<<"  rows="<<rows<<"  weight-prime pairs="<<checks<<"\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr<<"FAIL  "<<e.what()<<"\n";
    return 1;
}
