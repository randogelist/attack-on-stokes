// R12 #02: exact rational paired-core min-side-13 through 17 receiver.
// Generic k>=2 controlled in closed form; only exception squares and later k1 charges here.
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
const C=[0,0,8n,24n],K=[0,0,1n,8n];for(let j=4;j<=20;j++){C[j]=2n*C[j-1]*BigInt(2*j-3);K[j]=C[j]*falling(j-1,j-1)/BigInt(2*j);}

const v=665;let tail=Q(2);for(let h=1;h<=6;h++)tail=sub(tail,Q(2n*choose(2*h,h),4n**BigInt(h)*BigInt(h+1)));let B=plus(tail,Q(7*v,4n*falling(2*v,2)));for(let j=3;j<=7;j++)B=plus(B,Q(2n*choose(2*j,j)*choose(j,2)*BigInt(v+1)**BigInt(2*j-3),falling(2*v,2*j-2)));console.log({B:B.map(String),tail:tail.map(String),valid:lt(B,Q(1))});
function exactB(v){let A=Q(2*v,v+1);for(let h=1;h<=6;h++)A=sub(A,Q(2n*choose(v,h)**2n,BigInt(h+1)*choose(2*v,2*h)));A=plus(A,Q(7*v,4n*falling(2*v,2)));for(let j=3;j<=7;j++)A=plus(A,Q(2n*choose(2*j,j)*choose(j,2)*BigInt(v+1)**BigInt(2*j-3),falling(2*v,2*j-2)));return A}
let maxB=Q(0),idx=0;for(let i=645;i<=664;i++){let b=exactB(i);if(!lt(b,Q(1)))throw Error("failed v="+i);if(lt(maxB,b)){maxB=b;idx=i}}console.log({first:645,last:664,maxAt:idx,maxB:maxB.map(String),v644:exactB(644).map(String)});