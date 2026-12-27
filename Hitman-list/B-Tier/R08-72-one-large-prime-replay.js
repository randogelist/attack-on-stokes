// Exact paper-level replay for #72: unbounded one-large-prime extension.
// Low-base v=1 tables overinclude composite q. Complete for p,n≤1000,
// n=4 small Mersenne p≤1000, and the known Nagell–Ljunggren exception.
// A collision with n>1000 requires 3^(n−1)≤1000^1000, so n≤7000.
let B=1000,P=[];
for(let p=2;p<=7000;p++)if(P.every(q=>q*q>p||p%q))P.push(p);
let small=P.filter(p=>p<=B),rows=new Map(),mx=0n;
let add=(q,row)=>{let a=rows.get(q.toString())??[];a.push(row);rows.set(q.toString(),a);if(q>mx)mx=q};
for(let p of small.slice(1))for(let n of small.slice(1)){
 let x=BigInt(p),q=(x**BigInt(n)-1n)/(x-1n);add(q,[p,n,1])
}
for(let k of small){let p=2n**BigInt(k)-1n;if(p<=1000n)add((p*p+1n)/2n,[p.toString(),4,1])}
add(11n,[3,5,2]);
let collisions=[],tested=0;
for(let p of small.slice(1))for(let n of P.filter(n=>n>B)){
 let x=BigInt(p),q=(x**BigInt(n)-1n)/(x-1n);
 if(q>mx)break;tested++;
 if(rows.has(q.toString()))collisions.push([p,n,rows.get(q.toString())])
}
const result={size:rows.size,count:[...rows.values()].reduce((s,a)=>s+a.length,0),smallDup:[...rows].filter(([q,a])=>a.length>1).length,maxdigits:mx.toString().length,tested,collisions};
console.log(JSON.stringify(result));
if(result.size!==27894||result.count!==27894||result.smallDup||result.maxdigits!==2987||tested!==6884||collisions.length)throw Error("unexpected replay");
// Two independent exact runs matched. No general amicable nonexistence proof.
