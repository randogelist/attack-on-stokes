// R14 Erdős128 balanced separator bounds, exact rational endpoint monotonicity.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),sq=a=>mul(a,a),lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
for(const [q,s] of [[Q(23,1000),Q(1067,10000)],[Q(27,1024),Q(111,1250)],[Q(1,50),Q(76,625)]]){let d=sub(Q(1,4),q),m=sub(Q(1),s),h=sub(Q(1,2),s);let F=mul(Q(1,2),add(mul(q,sq(m)),mul(d,mul(s,m)))),G=add(mul(q,add(Q(1,4),sq(h))),mul(d,mul(s,h)));let D1=add(mul(Q(1,2),sub(d,mul(Q(2),q))),mul(sub(q,d),s)),D2=add(sub(mul(d,Q(1,2)),q),mul(Q(2),mul(sub(q,d),s)));if(!lt(F,Q(1,50))||!lt(G,Q(1,50))||!lt(Q(0),D1)||!lt(Q(0),D2))throw Error("failed");console.log([q,s,F,G,D1,D2].map(a=>a.map(String)))}
