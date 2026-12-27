// R9 #02: exact rational verification of exceptional paired-component charge bounds.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return[a/g,b/g]};
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>plus(a,Q(-b[0],b[1]));
const div=(a,b)=>mul(a,Q(b[1],b[0]));
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const falling=(n,d)=>{let r=1n;for(let i=0;i<d;i++)r*=BigInt(n-i);return r};
const w=(R,j)=>Q((2n**BigInt(2*j-1))-1n,2n**BigInt(2*j-2)*falling(R,2*j-2));
const sum=(a)=>a.reduce(plus,Q(0));
const c4=(S,b)=>sum([mul(b,w(6,2)),mul(plus(mul(Q(4),S),Q(8)),w(6,3)),mul(plus(mul(Q(10),S),Q(20)),w(6,4))]);
const c5=(S,b)=>sum([mul(b,w(8,2)),mul(plus(mul(Q(54,5),S),Q(18)),w(8,3)),mul(plus(mul(Q(108),S),Q(180)),w(8,4)),mul(plus(mul(Q(1512,5),S),Q(504)),w(8,5))]);
const bounds=[["n8 S<=14.5",c4(Q(29,2),Q(3))],["n8 S>=14.5",sum([mul(Q(30,29),w(6,2)),mul(Q(72),w(6,3)),mul(Q(180),w(6,4))])],["n10 S<=21",c5(Q(21),Q(4))],["n10 S21..22",c5(Q(22),Q(15,7))],["n10 S22..23",c5(Q(23),Q(20,11))],["n10 S23..24",c5(Q(24),Q(0))],["n10 S24..25 incl positive b",sub(c5(Q(25),Q(0)),Q(16,5*56))]];
for(const [label,x] of bounds){if(!lt(x,Q(1)))throw Error(label);console.log(label,x.map(String).join("/"),Number(x[0])/Number(x[1]));}
