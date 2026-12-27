// R10 #02: exact rational paired-core min-side-seven receiver.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>plus(a,Q(-b[0],b[1]));
const div=(a,b)=>mul(a,Q(b[1],b[0]));
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const min=(a,b)=>lt(a,b)?a:b,max=(a,b)=>lt(a,b)?b:a;
const pow=(a,k)=>Q(a[0]**BigInt(k),a[1]**BigInt(k));
const falling=(n,d)=>{let r=1n;for(let i=0;i<d;i++)r*=BigInt(n-i);return r};
const choose=(n,k)=>k>n?0n:falling(n,k)/falling(k,k);
const w=(R,j)=>Q((2n**BigInt(2*j-1))-1n,2n**BigInt(2*j-2)*falling(R,2*j-2));
const sum=(a)=>a.reduce(plus,Q(0));
const C=[0,0,8,24,240,3360,60480,1330560],K=[0,0,1,8,180,8064,604800,68428800];
const pair=(S,j)=>mul(Q(BigInt(C[j])*choose(5,j-2)**2n*falling(j-2,j-2),2n*choose(j,2)),plus(mul(Q(5,14),S),Q(1,2)));
const f=(j,x)=>pow(plus(Q(66,100),mul(Q(39,100*j),x)),j);
const br=(a,b,j)=>{const l=max(Q(0),plus(sub(a,Q(49)),Q(j*j))),h=min(b,Q(j*j)),m=mul(Q(j*j,49),b);if(lt(m,l)||lt(h,m)||!lt(l,h))throw Error("secant range");
return mul(div(Q(BigInt(C[j])*choose(7,j)**2n,2),a),div(plus(mul(sub(h,m),f(j,l)),mul(sub(m,l),f(j,h))),sub(h,l)))};
let mx=sum([mul(Q(6),w(12,2)),...Array.from({length:5},(_,i)=>mul(pair(Q(1),i+3),w(12,i+3)))]),arg="S<=1";
if(!lt(mx,Q(1)))throw Error(arg);
for(let i=100;i<4900;i++){
 const a=Q(i,100),b=Q(i+1,100),u=max(Q(3,2),sub(a,Q(42))),lb=mul(Q(4),mul(u,sub(u,Q(3))));
 const bterm=lt(lb,Q(0))?mul(min(Q(6),div(mul(Q(-21),lb),mul(Q(2),a))),w(12,2)):div(mul(Q(-21),lb),mul(Q(264),b));
 const total=sum([bterm,...Array.from({length:5},(_,k)=>{let j=k+3;return mul(min(pair(b,j),br(a,b,j)),w(12,j))})]);
 if(!lt(total,Q(1)))throw Error("interval "+i);
 if(lt(mx,total)){mx=total;arg=i;}
}
console.log("n14 max",arg,mx.map(String).join("/"),Number(mx[0])/Number(mx[1]));
for(let v=1;v<=6;v++){
 let x=Q(0);for(let j=2;j<=Math.min(v+1,7);j++)x=plus(x,Q(2n*BigInt(K[j])*choose(v,j-1)**2n,falling(2*v,2*j-2)));
 console.log("Q",v,x.map(String).join("/"));if(!lt(mul(Q(4,7),x),Q(1)))throw Error("k>=2");
}
for(let R of [13,14]){
 let v=Math.floor(R/2);let x=sum([mul(Q(6),w(R,2)),...Array.from({length:5},(_,i)=>{let j=i+3;return mul(Q(BigInt(K[j])*choose(6,j-1)*choose(v,j-1)),w(R,j))})]);
 console.log("R",R,x.map(String).join("/"));if(!lt(x,Q(1)))throw Error("R>=13");
}
for(let k=1;k<=7;k++)if((66n+39n*BigInt(k))**BigInt(k)<falling(k,k)*100n**BigInt(k))throw Error("Bregman slope");
function partitions(n,max=n,pre=[],acc=[]){if(n===0){acc.push(pre);return acc}for(let i=Math.min(n,max);i>=1;i--)partitions(n-i,i,[...pre,i],acc);return acc;}
for(let k of [4,5,6,7]){
 let minval=Math.min(...partitions(k).map(p=>p.reduce((a,x,i)=>a*Array.from({length:x},(_,j)=>1+2*(j-i)).reduce((x,y)=>x*y,1),1)));
 if(minval!==({4:-15,5:-105,6:-945,7:-10395})[k])throw Error("content");
}
