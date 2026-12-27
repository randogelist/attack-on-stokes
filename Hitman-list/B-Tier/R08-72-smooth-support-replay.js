// Paper-level arithmetic enumeration for the #72 smooth-support exclusion.
// Exact BigInt; deliberately overincludes composite candidate q and Mersenne bases.
// Source: Nagell–Ljunggren constraints plus the n=4 calculation in R07/R08.
// Not a Lean check or full amicable-number theorem.
const B=1000;
let p=[];
for(let i=2;i<=B;i++) if(p.every(q=>q*q>i||i%q!==0)) p.push(i);
let rows=new Map();
const smooth=x=>{for(let q of p){const Q=BigInt(q);while(x%Q===0n)x/=Q;}return x===1n;};
let add=(q,row)=>{let k=q.toString();let ar=rows.get(k)||[];ar.push(row);rows.set(k,ar)};
for(const x of p.slice(1))for(const n of p.slice(1)){
  const X=BigInt(x),Q=(X**BigInt(n)-1n)/(X-1n);
  if(smooth(Q-1n))add(Q,[x,n,1]);
}
for(const k of p){
  const P=2n**BigInt(k)-1n,Q=(P*P+1n)/2n;
  if(smooth(Q-1n))add(Q,[P.toString(),4,1]);
}
add(11n,[3,5,2]);
const result={B,rows:rows.size,duplicates:[...rows].filter(([_,a])=>a.length>1),count:[...rows.values()].reduce((s,a)=>s+a.length,0),maxQ:[...rows.keys()].reduce((a,b)=>BigInt(a)>BigInt(b)?a:b,"0")};
console.log(JSON.stringify(result));
if(result.rows!==285||result.count!==285||result.duplicates.length||result.maxQ!=="9444732965601851473921")throw Error("unexpected replay");
// Two independent exact runs: 285 rows, 285 distinct q, no duplicate; maximum q as above.
