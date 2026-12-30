// Check possible shortcut returns to the fixed passing address in Banthia's K=4 construction.
// C++17. One thread. The table stores full residues, never fingerprints.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <limits>
#include <vector>
using U = std::uint64_t;
constexpr U pow3(int k) { return k ? 3*pow3(k-1) : 1; }
constexpr U a = 231286882018804460ULL;
constexpr U P = pow3(37), Q = pow3(33);
constexpr int L = 358;
constexpr U size = U(1) << 24;
static_assert(Q < (std::numeric_limits<U>::max() >> 9) && L < 512);
static_assert(a < P && P < std::numeric_limits<U>::max()/4);
std::vector<U> tab(size,0);
U used=0, leftcount[5]={}, rightcount[4]={}, equal_residue=0, hits=0;
U slot(U x) {
    // Overflow in this unsigned product is intentional for the table index only.
    U i = (x*11400714819323198485ULL) >> 40;
    while(tab[i] && (tab[i]>>9)!=x) i=(i+1)&(size-1);
    return i;
}
void put(U x, int length) {
    U &t=tab[slot(x)];
    if (!t && ++used>=size-1) std::abort();
    if (!t || (t&511)>U(length)) t=(x<<9)|U(length);
}
// Inverse letters act by r -> 2r and r -> (2r-1)/3, losing a trit for the latter.
// Stop immediately after mark four. For fewer marks test every possible final position.
void left(U x,U p,int d,int m){
    if(m==4){ assert(p==Q); ++leftcount[4]; put(x,d); return; }
    const U goal=a%p;
    for(;;){
        ++leftcount[m];
        if(d>0 && x==goal) { ++hits; std::printf("short return d=%d m=%d\n",d,m); }
        if(d==L) break;
        U y=2*x;
        if(y%3==1) left(((y-1)/3)%(p/3),p/3,d+1,m+1);
        x= y>=p ? y-p : y;
        ++d;
    }
}
// Traverse the other end in the forward shortcut direction, ignoring parity for
// an overestimate. Division by two here means the inverse of two modulo Q.
inline U half(U x){return (x+(x%2)*Q)/2;}
template<int m> void right(U x,int d){
    for(;;){
        ++rightcount[m];
        U t=tab[slot(x)];
        if(t){
            ++equal_residue;
            std::printf("midpoint %llu: min prefix %u, suffix %d, total %d, marks %d\n",
                (unsigned long long)x,unsigned(t&511),d,int(t&511)+d,m+4);
            if((t&511)+d<=L){
                ++hits;
                std::printf("possible return, lengths %u + %d, marks %d\n",unsigned(t&511),d,m+4);
            }
        }
        if(d==L-4) break;
        if constexpr(m<3) right<m+1>(half((3*x+1)%Q),d+1);
        x=half(x);
        ++d;
    }
}
U choose(int n,int k){
    U a=1; for(int i=1;i<=k;i++) a=a*(n-i+1)/i; return a;
}
int main(){
    left(a,P,0,0);
    right<0>(a%Q,0);
    for(int k=0;k<=4;k++) std::printf("inverse nodes with %d marks: %llu\n",k,(unsigned long long)leftcount[k]);
    for(int k=0;k<=3;k++){
        if(rightcount[k]!=choose(L-3,k+1)) std::abort();
        std::printf("forward nodes with %d marks: %llu\n",k,(unsigned long long)rightcount[k]);
    }
    std::printf("distinct midpoints %llu, matches before length test %llu, possible returns %llu\n",
        (unsigned long long)used,(unsigned long long)equal_residue,(unsigned long long)hits);
    return hits ? 1:0;
}
