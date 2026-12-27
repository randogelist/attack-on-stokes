// R9 #02: exact rational paired-core min-side-six verification (paper receiver).
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return[a/g,b/g]};
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>plus(a,Q(-b[0],b[1]));
const div=(a,b)=>mul(a,Q(b[1],b[0]));
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const min=(a,b)=>lt(a,b)?a:b;
const pow=(a,k)=>Q(a[0]**BigInt(k),a[1]**BigInt(k));
const falling=(n,d)=>{let r=1n;for(let i=0;i<d;i++)r*=BigInt(n-i);return r};
const choose=(n,k)=>k>n?0n:falling(n,k)/falling(k,k);
const w=(R,j)=>Q((2n**BigInt(2*j-1))-1n,2n**BigInt(2*j-2)*falling(R,2*j-2));
const sum=(a)=>a.reduce(plus,Q(0));
const cde=(S)=>sum([mul(plus(mul(Q(64,3),S),Q(32)),w(10,3)),mul(plus(mul(Q(480),S),Q(720)),w(10,4)),mul(plus(mul(Q(5376),S),Q(8064)),w(10,5))]);
const fp=(S)=>plus(mul(Q(16128),S),Q(24192));
const fb=(lo,hi)=>div(mul(Q(30240),pow(plus(Q(66,100),mul(Q(39,600),hi)),6)),lo);
let mx=plus(plus(mul(Q(5),w(10,2)),cde(Q(1))),mul(fp(Q(1)),w(10,6))),arg="S<=1";
if(!lt(mx,Q(1)))throw Error(arg);
for(let i=10;i<360;i++){
 const lo=Q(i,10),hi=Q(i+1,10);
 let b=Q(5),u=sub(lo,Q(30));
 let bterm;
 if(i<330){
  const lb=lt(u,Q(3,2))?Q(-9):mul(Q(4),mul(u,sub(u,Q(3))));
  b=min(b,div(mul(Q(-15),lb),mul(Q(2),lo)));
  bterm=mul(b,w(10,2));
 } else {
  const pos=div(mul(Q(30),mul(u,sub(u,Q(3)))),hi);
  bterm=Q(-pos[0],pos[1]*90n);
 }
 const total=sum([bterm,cde(hi),mul(min(fp(hi),fb(lo,hi)),w(10,6))]);
 if(!lt(total,Q(1)))throw Error("interval "+i);
 if(lt(mx,total)){mx=total;arg=i;}
}
console.log("n12 max",arg,mx.map(String).join("/"),Number(mx[0])/Number(mx[1]));
const K=[0,0,1,8,180,8064,604800];
for(let v=1;v<=5;v++){
 let x=Q(0);for(let j=2;j<=Math.min(v+1,6);j++){let z=Q(2n*BigInt(K[j])*choose(v,j-1)**2n,falling(2*v,2*j-2));x=plus(x,z);}
 console.log("Q",v,x.map(String).join("/"),Number(x[0])/Number(x[1]));if(!lt(mul(Q(4,7),x),Q(1)))throw Error("k>=2");
}
for(let R of [11,12]){let v=Math.floor(R/2);let x=sum([mul(Q(5),w(R,2)),mul(Q(80n*choose(v,2)),w(R,3)),mul(Q(1800n*choose(v,3)),w(R,4)),mul(Q(40320n*choose(v,4)),w(R,5)),mul(Q(604800n*choose(v,5)),w(R,6))]);console.log("R",R,x.map(String).join("/"),Number(x[0])/Number(x[1]));if(!lt(x,Q(1)))throw Error("R>=11");}

// Verify f(k)=(k!)^(1/k) <= 0.66+0.39k for k=1..6.
for(let k=1;k<=6;k++)if((66n+39n*BigInt(k))**BigInt(k)<falling(k,k)*100n**BigInt(k))throw Error("Bregman slope");
// Verify integer numerators of central convolution eigenvalues times 2^k.
function partitions(n,max=n,pre=[],acc=[]){if(n===0){acc.push(pre);return acc}for(let i=Math.min(n,max);i>=1;i--)partitions(n-i,i,[...pre,i],acc);return acc;}
for(let k of [4,5,6]){
 let minval=Math.min(...partitions(k).map(p=>p.reduce((a,x,i)=>a*Array.from({length:x},(_,j)=>1+2*(j-i)).reduce((x,y)=>x*y,1),1)));
 if(minval!==({4:-15,5:-105,6:-945})[k])throw Error("content");
}
