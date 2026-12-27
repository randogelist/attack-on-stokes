'use strict';
// Exact degree-28 split E7 Euler invariant reduction over Q.
const N=28,w=[2,3,4,5,6,7,8],keys=w.map((_,i)=>16**i);
const add=(a,b,c=1n)=>{let o=new Map(a);for(let[k,v]of b){let z=(o.get(k)||0n)+c*v;if(z)o.set(k,z);else o.delete(k)}return o};
const mul=(a,b)=>{let o=new Map;for(let[k,v]of a)for(let[l,u]of b){let t=k+l,z=(o.get(t)||0n)+v*u;if(z)o.set(t,z);else o.delete(t)}return o};
const sc=(a,c)=>new Map([...a].map(([k,v])=>[k,v*c]).filter(x=>x[1]));
const div=(a,c)=>new Map([...a].map(([k,v])=>{if(v%c)throw Error('nonintegral');return[k,v/c]}));
const E=[new Map([[0,1n]]),new Map()];for(let i=2;i<=8;i++)E[i]=new Map([[keys[i-2],1n]]);
const P=[new Map([[0,8n]]),new Map()];for(let n=2;n<=N;n++){let a=new Map;for(let i=1;i<Math.min(n,9);i++)a=add(a,mul(E[i],P[n-i]),i%2?1n:-1n);if(n<=8)a=add(a,E[n],BigInt(n)*(n%2?1n:-1n));P[n]=a;}
function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r}
const Q=[new Map([[0,28n]])];for(let n=1;n<=N;n++){let a=new Map;for(let i=0;i<=n;i++)a=add(a,mul(P[i],P[n-i]),choose(n,i));a=add(a,P[n],-(2n**BigInt(n)));Q[n]=div(a,2n);}
const R=[new Map([[0,1n]])];for(let n=1;n<=N;n++){let a=new Map;for(let i=1;i<=n;i++)a=add(a,mul(R[n-i],Q[i]),i%2?1n:-1n);R[n]=div(a,BigInt(n));}
function mons(d,i=0,k=0,out=[]){if(i===7){if(d===0)out.push(k);return out}for(let a=0;a*w[i]<=d;a++)mons(d-a*w[i],i+1,k+a*keys[i],out);return out}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let c=a%b;a=b;b=c}return a}
function norm(a){let g=0n;for(let v of a.values()){g=gcd(g,v);if(g===1n)break}if(g>1n)a=div(a,g);return a}
const basis=mons(N),piv=new Map();let num=0,steps=0,maxbits=0;
function reduce(poly,put=false){let a=norm(poly);while(a.size){let k=Math.max(...a.keys()),v=a.get(k);if(piv.has(k)){let b=piv.get(k);a=norm(add(sc(a,b.get(k)),b,-v));steps++;}else{if(put)piv.set(k,a);for(let x of a.values())maxbits=Math.max(maxbits,x.toString(2).length);return a}}return a}
for(let d of [2,6,8,10,12,14,18])for(let m of mons(N-d)){num++;reduce(new Map([...Q[d]].map(([k,v])=>[k+m,v])),true);}
const res=reduce(R[28]);if(res.size||basis.length!==274||num!==538||piv.size!==272||R[28].size!==22||steps!==4566)throw Error('nonzero residue or mismatch');
console.log(JSON.stringify({dim:basis.length,num,rank:piv.size,eulerTerms:R[28].size,res:res.size,steps,maxbits}));
