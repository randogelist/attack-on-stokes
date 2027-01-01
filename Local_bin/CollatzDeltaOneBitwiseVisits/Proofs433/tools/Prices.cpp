// SPDX-License-Identifier: Apache-2.0
// Upstream format and decoding algorithm copyright 2026 Rahil Banthia.
// Based on anotb/collatz-density-pairs, revision
// 324fc1d7c4b9c81da40908e73bdc0077183e664f, witness/prices.py.
// Modified here to decode the Lean literals directly in C++17, with structural
// and arithmetic validation. This is a data preparer, not a proof checker.
//
// Input: the CollatzPairs source directory. stdout: raw prices.bin for
// witness/survival.cpp, diagnostics on stderr. Discard output on any error.
#include <charconv>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

namespace {
namespace fs = std::filesystem;
using Word = std::uint64_t;
using View = std::string_view;
using Table = std::vector<Word>;
constexpr std::size_t bands = 11, states = 1024, edges = 4, side = 18;
constexpr std::size_t plane = side * side;
constexpr std::size_t words = bands * states * edges * plane;
static_assert(CHAR_BIT == 8 && sizeof(Word) == 8);
static_assert(words * sizeof(Word) == 116785152);

std::string twoDigits(std::size_t i) {
    return (i < 10 ? "0" : "") + std::to_string(i);
}

std::string readSheet(const fs::path& path) {
    if (!fs::is_regular_file(fs::symlink_status(path)))
        throw std::runtime_error("expected a regular sheet");
    const auto size = fs::file_size(path);
    if (size == 0 || size > 2 * 1024 * 1024)
        throw std::runtime_error("unexpected sheet size");
    std::ifstream in(path, std::ios::binary);
    std::string text(static_cast<std::size_t>(size), '\0');
    if (!in.read(text.data(), static_cast<std::streamsize>(size)) ||
        in.peek() != std::char_traits<char>::eof() || in.bad())
        throw std::runtime_error("sheet read failed or size changed");
    return text;
}

void consume(View& s, View token) {
    const auto pos = s.find_first_not_of(" \t\r\n");
    if (pos == View::npos || s.substr(pos, token.size()) != token)
        throw std::runtime_error("unexpected cell layout");
    s.remove_prefix(pos + token.size());
}

// Each field is a single natural number. Its low 64 bits give state e=0.
// Parse from the right so omitted leading zeroes also cover entire words.
void decodeField(View& s, Word* first) {
    consume(s, "0x");
    const auto digits = s.find_first_not_of("0123456789abcdef");
    if (digits == 0 || digits > states * 16)
        throw std::runtime_error("empty or oversized 1024-word literal");
    View value = s.substr(0, digits);
    s.remove_prefix(digits);
    for (std::size_t e = 0; !value.empty(); ++e) {
        const auto n = value.size() < 16 ? value.size() : 16;
        const char* end = value.data() + value.size();
        Word w = 0;
        const auto parsed = std::from_chars(end - n, end, w, 16);
        // D37DyadRaw.Cell.bounds uses the 48-bit narrow condition. This
        // also implies survival.cpp's looser 52-bit bound for each price.
        if (parsed.ec != std::errc{} || parsed.ptr != end || w >= (Word{1} << 48))
            throw std::runtime_error("invalid dyadic word");
        if (first) first[e * edges * plane] = w;
        value.remove_suffix(n);
    }
}

void decodeSheet(View s, const std::string& tag, std::size_t k, std::size_t x,
                 Table& prices) {
    const std::string header = "def sheet" + tag + " (i : Nat) : Cell :=";
    const auto start = s.find(header);
    if (start == View::npos || s.find("0x") < start)
        throw std::runtime_error("missing or misplaced sheet declaration");
    s.remove_prefix(start + header.size());
    for (std::size_t y = 0; y < side; ++y) {
        const auto open = s.find(u8"⟨");
        if (open == View::npos || s.find("0x") < open)
            throw std::runtime_error("expected 18 cells of five literals");
        s.remove_prefix(open);
        consume(s, u8"⟨");
        decodeField(s, nullptr);  // Cell.p is not a transition price.
        for (std::size_t j = 0; j < edges; ++j) {
            consume(s, ",");
            // Cell.f, g, h, j correspond to the edge index 2*b+c.
            // survival.cpp reads [k][e][2*b+c][x][y] in this order.
            const auto base = (k * states * edges + j) * plane + x * side + y;
            decodeField(s, prices.data() + base);
        }
        consume(s, u8"⟩");
    }
    if (s.find("0x") != View::npos || s.find(u8"⟨") != View::npos)
        throw std::runtime_error("unexpected extra cell or literal");
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::fputs("usage: Prices COLLATZ_PAIRS_DIRECTORY > prices.bin\n", stderr);
        return 2;
    }
    try {
        const Word one = 1;
        if (*reinterpret_cast<const unsigned char*>(&one) != 1)
            throw std::runtime_error("survival.cpp requires little-endian words");
#ifdef _WIN32
        if (_setmode(_fileno(stdout), _O_BINARY) == -1)
            throw std::runtime_error("binary stdout unavailable");
#endif
        // Validate every input before writing. Zero initialization supplies
        // the high words absent from shorter literals, including 0x0.
        Table prices(words, 0);
        for (std::size_t k = 0; k < bands; ++k) {
            for (std::size_t x = 0; x < side; ++x) {
                const auto tag = twoDigits(k) + twoDigits(x);
                const auto name = "D37DyadSheet" + tag + ".lean";
                try {
                    decodeSheet(readSheet(fs::path(argv[1]) / name), tag, k, x, prices);
                } catch (const std::exception& e) {
                    throw std::runtime_error(name + ": " + e.what());
                }
            }
        }
        if (std::fwrite(prices.data(), sizeof(Word), words, stdout) != words ||
            std::fflush(stdout) != 0 || std::ferror(stdout))
            throw std::runtime_error("prices.bin write failed");
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "Prices: %s\n", e.what());
        return 1;
    }
}
