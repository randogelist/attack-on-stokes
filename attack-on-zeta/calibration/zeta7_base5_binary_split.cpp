/*
  Certify the fractional base-five digits of zeta(7) with GMP integers.
  Build and run on a system with GMP C++ development headers:
    g++ -O3 -std=c++17 zeta7_base5_binary_split.cpp -lgmpxx -lgmp -o zeta7_digits
    ./zeta7_digits 1000040 zeta7_base5.txt
  The output is one line, beginning "1.", followed by exactly the requested
  number of fractional digits and a newline. An optional third argument
  sets a larger initial guard in bits (default 128). Existing output is replaced
  only after the floor has been certified. No floating-point proof steps.

  Source: G. Almkvist and A. Granville, Borwein and Bradley's Apéry-like
  formulae for zeta(4n+3), Experimental Mathematics 8 (1999), 197–203.
  https://doi.org/10.1080/10586458.1999.10504398
  With u=x^4, the proved identity is
    sum_{k>=0} zeta(4k+3) u^k = (5/2) sum_{n>=1} a_n/(1-u/n^4)
                                    * prod_{j<n} (1+4u/j^4)/(1-u/j^4),
    a_n=(-1)^(n-1)/(n^3 binom(2n,n)).
  Its linear coefficient is zeta(7)=(5/2) sum a_n (1/n^4+5H_{n-1}^{(4)}).

  Tail proof: H_{n-1}^{(4)} <= 1+integral_1^infty x^-4 dx = 4/3.
  The central binomial coefficient is the largest of 2n+1 terms summing
  to 4^n, and (2n+1)/n^3 <= 3. Thus the absolute error after N terms is
  at most (5/2)(1+20/3)3 sum_{n>N}4^-n = (115/6)4^-N < 20*4^-N.
  The final check compares both ends of this interval to integers.
*/
#include <gmpxx.h>
#include <charconv>
#include <chrono>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

namespace {
// On the state (a,b,S), a=a_n, b=a_n H_{n-1}^{(4)}, each consecutive
// range acts by [[p,0,0],[j,p,0],[u,v,q]] / q. S is the sum without 5/2.
struct Block {
    mpz_class p, j, u, v, q;
};

void cancel_common_content(Block& block) {
    mpz_class gcd;
    mpz_gcd(gcd.get_mpz_t(), block.p.get_mpz_t(), block.q.get_mpz_t());
    for (const auto* entry : {&block.j, &block.u, &block.v}) {
        if (gcd == 1) return;
        mpz_gcd(gcd.get_mpz_t(), gcd.get_mpz_t(), entry->get_mpz_t());
    }
    if (gcd == 1) return;
    for (auto* entry : {&block.p, &block.j, &block.u, &block.v, &block.q}) {
        mpz_divexact(entry->get_mpz_t(), entry->get_mpz_t(), gcd.get_mpz_t());
    }
}

Block split(unsigned long begin, unsigned long end) {
    if (end - begin == 1) {
        const mpz_class n = begin;
        const mpz_class n2 = n*n, n3 = n2*n, n4 = n2*n2;
        // a_{n+1}/a_n = -n^3/[2(n+1)^2(2n+1)] and H_n=H_{n-1}+1/n^4.
        Block step;
        step.u = 2*(n+1)*(n+1)*(2*n+1);
        step.q = n4*step.u;
        step.p = -n3*n4;
        step.j = -n3;
        step.v = 5*step.q;
        return step;
    }
    const unsigned long middle = begin + (end-begin)/2;
    const Block left = split(begin, middle);
    const Block right = split(middle, end);
    // Compose in application order, so the matrix product is right * left.
    Block both;
    both.p = right.p*left.p;
    both.j = right.j*left.p + right.p*left.j;
    both.u = right.u*left.p + right.v*left.j + right.q*left.u;
    both.v = right.v*left.p + right.q*left.v;
    both.q = right.q*left.q;
    cancel_common_content(both);
    return both;
}

bool certified_floor(const mpz_class& scale, unsigned long terms, mpz_class& floor) {
    const Block block = split(1, terms+1);
    // Initial state is (1/2,0,0), hence the partial zeta sum is 5u/(4q).
    const mpz_class numerator = 5*block.u*scale;
    const mpz_class denominator = 4*block.q;
    mpz_class remainder;
    mpz_fdiv_qr(floor.get_mpz_t(), remainder.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
    // Compare the scaled truncation error with both distances to integers.
    // Each distance is represented with the denominator of the partial sum.
    mpz_class edge_error = 20*scale*denominator;
    mpz_fdiv_q_2exp(edge_error.get_mpz_t(), edge_error.get_mpz_t(), 2*terms);
    return remainder > edge_error && denominator-remainder > edge_error;
}
} // namespace

unsigned long decimal_argument(const std::string& argument) {
    unsigned long number = 0;
    const auto parsed = std::from_chars(argument.data(), argument.data()+argument.size(), number);
    if (parsed.ec != std::errc{} || parsed.ptr != argument.data()+argument.size() || number == 0)
        throw std::invalid_argument("digit count and guard must be positive decimal integers");
    return number;
}

int main(int argc, char** argv) {
    try {
        if (argc < 3 || argc > 4) throw std::invalid_argument("usage: zeta7_digits DIGITS OUTPUT_FILE [GUARD_BITS]");
        const unsigned long digits = decimal_argument(argv[1]);
        const unsigned long guard = (argc == 4) ? decimal_argument(argv[3]) : 128;
        const auto max_index = std::numeric_limits<unsigned long>::max();
        if (guard > max_index-4 || digits > (max_index-guard-4)/3)
            throw std::out_of_range("digit count and guard exceed the term index range");
        auto start = std::chrono::steady_clock::now();
        mpz_class scale, floor;
        mpz_ui_pow_ui(scale.get_mpz_t(), 5, digits);
        const unsigned long terms = (mpz_sizeinbase(scale.get_mpz_t(), 2)+guard)/2 + 1;
        if (!certified_floor(scale, terms, floor))
            throw std::runtime_error("interval crosses an integer; rerun with a larger GUARD_BITS");
        const std::string encoded = floor.get_str(5);
        if (encoded.size() != digits+1 || encoded[0] != '1') throw std::runtime_error("unexpected integer part");
        std::ofstream output(argv[2], std::ios::binary);
        output.exceptions(std::ios::failbit | std::ios::badbit);
        output << "1.";
        output.write(encoded.data()+1, digits);
        output.put('\n');
        output.close();
        const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cerr << "Certified " << digits << " base-five places using " << terms << " terms in " << elapsed << " seconds.\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
