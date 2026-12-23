// Independent C++17 replay. Reads the CSV only. No generator code is used.
// g++ -std=c++17 -O3 -Wall -Wextra verify.cpp -o verify && ./verify
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using I = __int128_t;
constexpr I S = 100000000; // fixed point units, natural logarithms
void check(bool good, const char* message) {
    if (!good) throw runtime_error(message);
}
I up(I a,I b) {
    check(a>=0 && b>0,"invalid upward rounding");
    return (a+b-1)/b;
}
I floorroot(I a,int k) {
    I l=0,h=1;
    auto power=[&](I x){return k==2 ? x*x : x*x*x;};
    while(power(h)<=a) h*=2;
    while(h-l>1) {
        I m=(l+h)/2;
        if(power(m)<=a) l=m; else h=m;
    }
    return l;
}
struct Interval { I lo,hi; };
// For 0 <= v = a/b <= 1/3, enclose 2 atanh v in fixed point.
// After exponent 23 the tail is at most 2/(25*3^25*(1-1/9)) < 1/S.
Interval series(I a,I b) {
    check(0<=a && 3*a<=b && b<=30000000,"atanh domain");
    I l=S*a/b,h=up(S*a,b),lo=0,hi=0;
    for(int j=1;j<=23;j+=2){
        lo+=2*l/j; hi+=up(2*h,j);
        l=l*a*a/(b*b); h=up(h*a*a,b*b);
    }
    return {lo,hi+1};
}
Interval logarithm(int x) {
    check(x>0 && x<13000000,"log domain");
    static const Interval two=series(1,3);
    int e=31-__builtin_clz(unsigned(x)),b=1<<e;
    auto t=series(x-b,x+b);
    return {t.lo+two.lo*e,t.hi+two.hi*e};
}
// Use the true totient. Bounds are rounded against the desired inequality.
void margins() {
    I least=S*100; int at=0;
    auto two=logarithm(2);
    for(int q=2;q<100;++q){
        int phi=0;
        for(int i=1;i<=q;++i) {
            int a=q,b=i;
            while(b){ int r=a%b; a=b; b=r; }
            phi+=(a==1);
        }
        I n=256,Y=q*n*(n+q),X=2*q*n*n;
        I y=floorroot(Y*S*S,2),x=floorroot(X*S*S,2);
        I M=(4*Y*Y-X*X)*S*S/(2*(4*Y*(y+1)+X*(x+1)));
        auto L=logarithm(q);
        I Z=q==2 ? 30*S/100 : up((phi-1)*L.hi+3*S,phi)-1414*S/1000;
        I logY=logarithm(int(Y)).hi;
        I E=up((7*S+3*L.hi+logY+up(L.hi*logY,two.lo))*S,y)+up(26*S+L.hi,Y);
        I sixth=floorroot(y*S*S,3);
        I gap=M/phi-Z-E-555*S/1000-up(1575*S*S,1000*sixth);
        check(gap>0,"nonpositive analytic margin");
        if(gap<least){least=gap;at=q;}
    }
    cout<<"Analytic margins at n=256: 98 positive. Minimum lower bound "
        <<int64_t(least)<<"/100000000 at q="<<at<<".\n";
}
// Separate sieve and log intervals. The update F(t+1) = F(t)+theta(t)
// inserts each log p exactly t-j times in F(t).
void products(){
    const int T=2*255*255,M=99*T+1;
    vector<bool> prime(M+1,true);
    prime[0]=prime[1]=false;
    for(int i=2;i*i<=M;i++) if(prime[i])
        for(int j=i*i;j<=M;j+=i) prime[j]=false;
    int total=0,same=0,q0=0,n0=0;
    I least=I(1)<<90;
    vector<Interval> F(T+1);
    for(int q=2;q<=99;q++){
        I l=0,h=0;
        for(int j=1;j<=T;j++){
            F[j]={F[j-1].lo+l,F[j-1].hi+h};
            int p=q*j+1;
            if(prime[p]){
                auto w=logarithm(p); l+=w.lo; h+=w.hi;
            }
        }
        for(int n=q+1;n<=255;n++){
            I gap=4*F[n*(n+q)].lo-F[2*n*n].hi;
            check(gap>0,"failed product inequality");
            total++; same+=((q+n)%2==0);
            if(gap<least){least=gap;q0=q;n0=n;}
        }
    }
    check(total==20041,"range");
    cout<<"Product inequalities: "<<total<<" strict, including "<<same
        <<" with matched parity. Minimum lower bound for the natural log gap "
        <<int64_t(least)<<"/100000000 at ("<<q0<<","<<n0<<").\n";
}

struct Action { int w,dir,dest; };
Action tab[149][2];
void load(){
    ifstream f("Dirichlet_GRH_149.csv");
    string s;
    getline(f,s);
    int h=0;
    for(int q=0;q<149;q++){
        check(bool(getline(f,s)),"missing state");
        replace(s.begin(),s.end(),',',' ');
        istringstream row(s);
        int i; check(bool(row>>i)&&i==q,"bad state number");
        for(int b=0;b<=1;b++){
            string next; int w; char d;
            check(bool(row>>w>>d>>next),"bad row");
            int z=next=="H"?-1:stoi(next);
            check((w==0||w==1)&&(d=='R'||d=='L')&&z>=-1&&z<149,"bad action");
            check(next=="H"||next==to_string(z),"bad next state");
            if(z<0){++h; check(q==145&&b==0&&w==0&&d=='R',"unexpected halt");}
            tab[q][b]={w,d=='R'?1:-1,z};
        }
        check(!(row>>s),"extra field");
    }
    while(getline(f,s)) check(s.empty()||s=="\r","extra state");
    check(h==1,"wrong halt count");
    cout<<"CSV: 149 states, 298 actions, unique halt at state 145 on 0.\n";
}
struct Tape {
    array<unsigned char,2048> t{};
    int pos=900,q=0,steps=0;
    void step(){
        check(pos>=0&&pos<int(t.size())&&q>=0&&++steps<2000000,"tape/step guard");
        auto a=tab[q][t[pos]];
        t[pos]=a.w; pos+=a.dir; q=a.dest;
    }
    void seed(const vector<int>& r,int k,int state){
        q=state;
        int j=800;
        for(int i=0;i<int(r.size());++i){
            if(i==k) pos=j;
            for(int u=0;u<=r[i];u++) t.at(j++)=1;
            j++;
        }
    }
    void expect(const vector<int>& r,int k) const {
        int j=0;
        while(j<int(t.size())&&!t[j]) j++;
        for(int i=0;i<int(r.size());++i){
            if(i==k) check(j==pos,"wrong head position");
            for(int u=0;u<=r[i];u++) check(t.at(j++)==1,"run too short");
            check(!t.at(j++),"run too long");
        }
        while(j<int(t.size())) check(!t[j++],"unexpected suffix");
    }
};
void tests(){
    Tape t;
    while(t.q!=22) t.step();
    t.expect({4,1,0,0,0,1,0,0},5);
    while(t.q!=0) t.step();
    t.expect({4,1,0,0,0,0,1,0},5);
    cout<<"Blank tape reaches (2,0) at step "<<t.steps<<".\n";
    while(t.q!=22) t.step();
    t.expect({4,1,0,0,0,0,1,0},5);
    while(t.q!=0) t.step();
    t.expect({4,1,0,0,0,2,1,0},5);
    cout<<"Equality passes. Blank tape reaches (2,2) at step "<<t.steps<<".\n";
    int count=0;
    for(int d=2;d<=128;d+=2)for(int q=2;q<=d;++q){
        int n=d-q;
        Tape a; a.seed({4,1,0,0,0,n,q-1,0},5,22);
        while(a.q!=0) a.step();
        a.expect({4,1,0,0,0,n?n-1:q,n?q:1,0},5);
        count++;
    }
    cout<<"Successor tests on synthetic tapes: "<<count<<" passed.\n";
    int passes=0;
    for(int p=3;p<=64;p++){
        bool prime=true;
        for(int d=2;d*d<=p;d++) if(p%d==0) prime=false;
        Tape a;
        vector<int> r{3,1,0,0,0,1,p-2,p-1};
        a.seed(r,7,23);
        // Packed state 79 also occurs in the division setup. The exit
        // signal requires the head on the singleton a (offset 10).
        while(a.pos!=810 || (a.q!=54 && a.q!=79)) a.step();
        check((a.q==54)==prime,"trial division");
        if(prime) {r.push_back(0);++passes;}
        a.expect(r,3);
    }
    cout<<"Trial division on synthetic tapes: 62 passed, "<<passes<<" primes.\n";
    int halt=0;
    for(int x=1;x<=128;x++)for(int y=1;y<=128;y++){
        Tape a; a.seed({0,x,y+1,0,0,1,2,0},2,135);
        while(a.q>=0&&a.q!=22) a.step();
        check((a.q<0)==(x>y),"comparison sign");
        if(a.q<0) halt++; else a.expect({4,1,0,0,0,1,2,0},5);
    }
    cout<<"Comparator tests on synthetic tapes: 16384 passed, "<<halt
        <<" strict halts. All equalities reset.\n";
}
int main(){
    try { load(); tests(); margins(); products(); }
    catch(const exception& e){ cerr<<"FAIL: "<<e.what()<<'\n'; return 1; }
    return 0;
}
