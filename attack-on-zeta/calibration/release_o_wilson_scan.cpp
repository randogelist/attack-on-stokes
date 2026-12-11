// Release O, K=h+3. Exact constant-coefficient obstruction to the Wilson test.
// Build: c++ -O2 -std=c++17 release_o_wilson_scan.cpp -lgmpxx -lgmp -o release_o_wilson_scan
// Run:   ./release_o_wilson_scan             (all 1 <= h <= 70)
//        ./release_o_wilson_scan 16          (a shorter prefix)
// Requires a C++17 compiler and GMP's C++ development library.
// Exit 0: every tested den(Delta_h(0))*R_h >= 1. Exit 1: a comparison failed
// or input/computation was invalid. A comparison below 1 would be inconclusive
// about d_h*R_h. This program never asserts a denominator bound for all h.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;
using Rational = mpq_class;

Rational ratio(const Integer& numerator, const Integer& denominator) {
    Rational result(numerator, denominator);
    result.canonicalize();
    return result;
}

Integer power(const Integer& base, unsigned exponent) {
    Integer result;
    mpz_pow_ui(result.get_mpz_t(), base.get_mpz_t(), exponent);
    return result;
}

std::vector<Integer> factorial_table(unsigned end) {
    std::vector<Integer> result(end + 1, 1);
    for (unsigned i = 1; i <= end; ++i) result[i] = result[i-1] * i;
    return result;
}

// sum_{j=0}^n binom(n+1,j) B_j = 0 for n>=1, with B_0=1.
std::vector<Rational> bernoulli_table(unsigned end) {
    std::vector<Rational> result(end + 1);
    result[0] = 1;
    for (unsigned n = 1; n <= end; ++n) {
        Integer binomial = 1;
        Rational sum = 0;
        for (unsigned j = 0; j < n; ++j) {
            sum += binomial * result[j];
            binomial = binomial * (n + 1 - j) / (j + 1);
        }
        result[n] = -sum / (n + 1);
    }
    return result;
}

Rational polynomial_moment(unsigned e, const std::vector<Rational>& bernoulli,
                           const std::vector<Integer>& factorial) {
    Rational result = bernoulli[2*e+2] * ratio(factorial[2*e+7], 720 * factorial[2*e+2]);
    return (e % 2 == 0) ? result : -result;
}

// H_e = I_0(t^e/D_K), including its polynomial quotient for e>=K.
std::vector<Rational> hankel_entries(unsigned h, const std::vector<Rational>& bernoulli,
                                     const std::vector<Integer>& factorial) {
    const unsigned k = h+3;
    std::vector<Integer> polynomial(1, 1), nodes;
    std::vector<Rational> pole_weights;
    Rational harmonic = 0;
    for (unsigned j = 1; j <= k; ++j) {
        Integer square = Integer(j) * j;
        std::vector<Integer> next(polynomial.size()+1);
        for (size_t i = 0; i < polynomial.size(); ++i) {
            next[i] += square * polynomial[i];
            next[i+1] += polynomial[i];
        }
        polynomial.swap(next);
        harmonic += ratio(1, power(Integer(j),7));
        const Rational phi = -power(Integer(j),6) * harmonic - ratio(1,6) + ratio(1,2*j);
        // 1/D'_K(-j^2)=(-1)^(j-1)*2j^2 / ((K-j)!(K+j)!).
        Rational weight = phi * ratio(2*square, factorial[k-j]*factorial[k+j]);
        pole_weights.push_back((j%2 == 0) ? -weight : weight);
        nodes.push_back(-square);
    }
    std::vector<Rational> entries(2*h-1);
    for (unsigned e = 0; e < entries.size(); ++e) {
        if (e < k) {
            for (unsigned j = 0; j < k; ++j) {
                entries[e] += pole_weights[j];
                pole_weights[j] *= nodes[j];
            }
        } else {
            // t^(e-K) = (t^e + sum_{i<K} D_i t^(e-K+i))/D_K.
            entries[e] = polynomial_moment(e-k, bernoulli, factorial);
            for (unsigned i = 0; i < k; ++i)
                entries[e] -= polynomial[i]*entries[e-k+i];
        }
    }
    return entries;
}

Integer bareiss(std::vector<Integer>& a, unsigned n) {
    int sign = 1;
    Integer previous = 1;
    for (unsigned k = 0; k+1 < n; ++k) {
        if (a[k*n+k] == 0) {
            unsigned r = k+1;
            while (r < n && a[r*n+k] == 0) ++r;
            if (r == n) return 0;
            for (unsigned j=k;j<n;++j) std::swap(a[k*n+j],a[r*n+j]);
            sign = -sign;
        }
        const Integer pivot = a[k*n+k];
        for (unsigned i=k+1;i<n;++i) {
            for (unsigned j=k+1;j<n;++j) {
                const Integer value = a[i*n+j]*pivot - a[i*n+k]*a[k*n+j];
                if (!mpz_divisible_p(value.get_mpz_t(), previous.get_mpz_t()))
                    throw std::runtime_error("nonexact Bareiss division");
                mpz_divexact(a[i*n+j].get_mpz_t(), value.get_mpz_t(), previous.get_mpz_t());
            }
        }
        previous = pivot;
    }
    return sign*a.back();
}

Rational constant_coefficient(unsigned h, const std::vector<Rational>& entries) {
    Integer common=1;
    for (const Rational& entry : entries)
        mpz_lcm(common.get_mpz_t(),common.get_mpz_t(),entry.get_den_mpz_t());
    std::vector<Integer> matrix(h*h);
    for (unsigned i=0;i<h;++i)
        for (unsigned j=0;j<h;++j) {
            const Rational& entry=entries[i+j];
            matrix[i*h+j]=entry.get_num()*(common/entry.get_den());
        }
    return ratio(bareiss(matrix,h),power(common,h));
}

unsigned valuation(Integer value, unsigned p) {
    unsigned v=0;
    while (mpz_divisible_ui_p(value.get_mpz_t(),p)) {
        mpz_divexact_ui(value.get_mpz_t(),value.get_mpz_t(),p);
        ++v;
    }
    return v;
}

int main(int argc, char** argv) {
    try {
        unsigned long request=70;
        if (argc>2) throw std::invalid_argument("usage: release_o_wilson_scan [positive maximum h]");
        if (argc==2) {
            const std::string argument=argv[1];
            if (argument.empty() || argument.find_first_not_of("0123456789")!=std::string::npos)
                throw std::invalid_argument("expected a positive integer");
            request=std::stoul(argument);
        }
        if (request==0 || request>1000) throw std::out_of_range("supported maximum h is 1 through 1000");
        const auto limit=static_cast<unsigned>(request);
        const auto factorial=factorial_table(2*limit+10);
        const auto bernoulli=bernoulli_table(2*limit+2);
        Rational wilson_product=1;
        std::cout<<"h\tconstant_denominator_bits\tWilson_product_ge_one\touter_saturated\touter_tested\n";
        for (unsigned h=1;h<=limit;++h) {
            unsigned n=h-1,k=h+3;
            Integer block=factorial[n]*factorial[n+1]*factorial[n+2]*factorial[n+3];
            wilson_product*=ratio(block*block,4*(n+2)*power(factorial[2*n+3],2));
            const Rational R=wilson_product*ratio(power(Integer(5),h),power(factorial[k],2*h));
            const auto constant=constant_coefficient(h,hankel_entries(h,bernoulli,factorial));
            if ((h==1 && constant!=ratio(20333255,20155392)) ||
                (h==2 && constant!=ratio(Integer("-264626800660764421"),Integer("259993489071144960"))))
                throw std::runtime_error("Release O reference coefficient mismatch");
            const Integer den=constant.get_den();
            const bool fails_wilson=(den*R >= 1);
            unsigned tested=0,saturated=0;
            for (unsigned p=std::max(7u,k/2+1);p<=k;++p) {
                bool prime=true;
                for (unsigned v=2;v<=p/v;++v)
                    if (p%v==0) {prime=false; break;}
                if (!prime) continue;
                ++tested;
                unsigned v=valuation(den,p), bound=9*(k-p)+1;
                if (v>bound) throw std::runtime_error("Release O outer-prime bound exceeded");
                if (v==bound) ++saturated;
            }
            std::cout<<h<<'\t'<<mpz_sizeinbase(den.get_mpz_t(),2)<<'\t'<<(fails_wilson?1:0)
                     <<'\t'<<saturated<<'\t'<<tested<<'\n';
            if (!fails_wilson) {
                std::cerr<<"The constant coefficient does not rule out the Wilson test at h="<<h<<".\n";
                return 1;
            }
        }
        std::cout<<"All Wilson comparisons den(Delta_h(0))*R_h >= 1 passed, 1 <= h <= "<<limit<<".\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
