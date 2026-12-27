'use strict';
function mul(a,b,mod){let c=[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];return mod?c.map(x=>((x%mod)+mod)%mod):c;}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let c=a%b;a=b;b=c}return a;}
function reps(s){let t=[...s].reverse().map(x=>x==='0'?'1':'0').join('');return [s,t].every(w=>Array.from({length:s.length},(_,i)=>w.slice(i)+w.slice(0,i)).every(v=>s<=v));}
let rows=[],witnesses=[];
const primes=[7,13,19,31,37,43],A0=[1n,0n,-1n,1n],B0=mul(A0,[1n,-1n,1n,0n]);
for(let m of [9,11,13,15]){let n=0,old=0,newer=0;for(let mask=0;mask<2**m;mask++){let s=mask.toString(2).padStart(m,'0'),w=((m-2*[...s].filter(x=>x==='1').length)%6+6)%6;if(![1,5].includes(w)||!reps(s))continue;n++;let W=[...s].reduce((r,x)=>mul(r,x==='0'?A0:B0),[1n,0n,0n,1n]);if(gcd(gcd(W[1],W[2]),W[0]-W[3])!==1n){old++;continue;}let hit=null;for(let p of primes){let alpha=Array.from({length:p},(_,i)=>i).find(i=>(i*i-i+1)%p===0);for(let t=0;t<p;t++){let A=[0,-alpha,1-alpha,-t],B=[0,-alpha*alpha,(1-alpha)**2,-t];let M=[...s].reduce((r,x)=>mul(r,x==='0'?A:B,p),[1,0,0,1]);if(!M[1]&&!M[2]&&M[0]===M[3]){hit={s,p,alpha,t,M,W:W.map(String)};break;}}if(hit)break;}if(hit){newer++;witnesses.push(hit);}}rows.push({m,n,old,newer});}
if(rows.map(x=>[x.n,x.old,x.newer].join(':')).join()!=='19:0:0,63:3:0,211:6:0,729:18:1')throw Error('replay mismatch');
console.log(JSON.stringify({rows,witnesses}));
