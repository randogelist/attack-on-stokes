// R13 #02: exact rational paired-core min-side-18 through 20 receiver.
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

function sq(m,G){let R=2*m-2,E=m*m,v=m-1,T=BigInt(m*(m-1)/2),tail=Q(2*v,v+1),t=[];for(let h=1;h<=6;h++){let a=Q(2n*choose(v,h)**2n,BigInt(h+1)*choose(2*v,2*h));tail=sub(tail,a);t.push(a)}function bound(a,b){let rho=div(plus(mul(Q(m-2,m),b),Q(1)),Q(v*v));let u=max(Q(3,2),sub(mul(a,Q(2,m)),Q(m))),lb=mul(Q(4),mul(u,sub(u,Q(3))));let b2=lt(lb,Q(0))?mul(min(Q(m-1),div(mul(Q(-T),lb),mul(Q(2),a))),w(R,2)):div(mul(Q(-T),lb),mul(Q(2*R*(R-1)),b));let tot=plus(b2,mul(rho,tail));for(let j=3;j<=7;j++){let col=mul(mul(Q(choose(2*j,j)*choose(j,2)*BigInt(m),2),pow(b,j-2)),w(R,j));tot=plus(tot,min(col,mul(rho,t[j-2])))}return tot}let mx=plus(mul(Q(m-1),w(R,2)),mul(div(plus(Q(m-2,m),Q(1)),Q(v*v)),sub(Q(2*v,v+1),t[0]))),idx=-1;for(let i=0;i<G;i++){let a=max(Q(1),Q(i*E,G)),b=Q((i+1)*E,G);if(lt(b,a))continue;let x=bound(a,b);if(lt(mx,x)){mx=x;idx=i}}return {m,idx,mx,ok:lt(mx,Q(1))}}
let sm=Q(0),si;for(let m=65;m<=329;m++){let z=sq(m,200);if(!z.ok)throw Error('square '+m);if(lt(sm,z.mx)){sm=z.mx;si=[m,z.idx]}}
console.log("square",si,sm.map(String),"m64",sq(64,200).mx.map(String));
let mx=Q(0),idx=[];for(let m=21;m<=329;m++)for(let R of [2*m-1,2*m]){let v=Math.floor(R/2),x=mul(Q(m-1),w(R,2));for(let j=3;j<=m;j++){let h=j-1,gen=Q(2n*choose(m-1,h)*choose(v,h),BigInt(j)*choose(R,2*h));if(j<=8){let col=Q(choose(2*j,j)*choose(j,2)*BigInt(m)*BigInt(m*(v+1))**BigInt(j-2),falling(R,2*j-2));gen=min(gen,col)}x=plus(x,gen)}if(!lt(x,Q(1)))throw Error('later '+m+':'+R);if(lt(mx,x)){mx=x;idx=[m,R]}}
console.log("later",idx,mx.map(String));
