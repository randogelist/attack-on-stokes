// Standalone degree 20 replay, q>=17, except char3, including F25 special translation stabilizer.
// Adapted field arithmetic and Rabin check from the project's R05-21 replay.
// These are deduplicated upper-coefficient template counts, not orbit counts.
// This separate replay retains exactly the admissible gap supports; duplicate blocks deduplicated.
const emit=console.log, Q=[17,19,23,25,29,31,37,41,43,47,49,53,59,61,67,71,73,79];
function replay(q){const m=10;
 const p=q===9||q===27?3:q===25?5:q===49?7:q,n=2*m, ext=(q!==p), B=q===25?18+4*q**2:22, K=Number(BigInt((m-1)**2)*BigInt(q)**BigInt(2*m)/(BigInt(q)**BigInt(m)-BigInt(B))**2n);
 const f27add=(a,b)=>{let r=0,base=1;for(let i=0;i<3;i++){r+=((a%3+b%3)%3)*base;a=Math.floor(a/3);b=Math.floor(b/3);base*=3}return r};const f27mul=(a,b)=>{let A=[],B=[];for(let i=0;i<3;i++){A.push(a%3);B.push(b%3);a=Math.floor(a/3);b=Math.floor(b/3)}let c=Array(5).fill(0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=A[i]*B[j];for(let i=4;i>=3;i--){c[i-2]+=c[i];c[i-3]+=c[i]}return c[0]%3+3*(c[1]%3)+9*(c[2]%3)};const add=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>q===27?f27add(a,b):ext?((a%p+b%p)%p)+p*((Math.floor(a/p)+Math.floor(b/p))%p):(a+b)%p));
 const mul=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>q===27?f27mul(a,b):ext?(((a%p)*(b%p)+(p===7?3:2)*Math.floor(a/p)*Math.floor(b/p))%p)+p*(((a%p)*Math.floor(b/p)+Math.floor(a/p)*(b%p))%p):(a*b)%p));
 const neg=Array.from({length:q},(_,a)=>add[a].indexOf(0));
 const inv=Array.from({length:q},(_,a)=>mul[a].indexOf(1));
 if(inv.slice(1).some(x=>x<1))throw Error("bad field");
 const decode=(z,k)=>Array.from({length:k},()=>{const v=z%q;z=Math.floor(z/q);return v});
 const encode=a=>a.reduceRight((s,v)=>q*s+v,0);
 const sub=(a,b)=>add[a][neg[b]];
 function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a}
 function rem(a,b){a=a.slice();while(a.length>=b.length&&a.length){const t=mul[a.at(-1)][inv[b.at(-1)]],shift=a.length-b.length;for(let j=0;j<b.length;j++)a[shift+j]=sub(a[shift+j],mul[t][b[j]]);trim(a)}return a}
 function gcd(a,b){a=trim(a.slice());b=trim(b.slice());while(b.length){let r=rem(a,b);a=b;b=r}return a}
 function prod(a,b,f){let c=Array(n*2-1).fill(0);for(let i=0;i<n;i++)if(a[i])for(let j=0;j<n;j++)if(b[j])c[i+j]=add[c[i+j]][mul[a[i]][b[j]]];for(let i=2*n-2;i>=n;i--)if(c[i])for(let j=0;j<n;j++)c[i-n+j]=sub(c[i-n+j],mul[c[i]][f[j]]);return c.slice(0,n)}
 function pow(a,e,f){let r=Array(n).fill(0);r[0]=1;while(e){if(e%2)r=prod(r,a,f);e=Math.floor(e/2);if(e)a=prod(a,a,f)}return r}
 const factors=[];for(let k=2;k<=n;k++)if(n%k===0&&!Array.from({length:k-2},(_,i)=>i+2).some(j=>j*j<=k&&k%j===0))factors.push(n/k);
 const X=Array(n).fill(0);X[1]=1;
 function irreducible(f){if(f[0]===0)return false;for(let x=1;x<q;x++){let val=1;for(let j=n-1;j>=0;j--)val=add[mul[val][x]][f[j]];if(!val)return false}let a=X;for(let i=1;i<=n;i++){a=pow(a,q,f);if(factors.includes(i)){const b=a.slice();b[1]=sub(b[1],1);if(gcd(f,b).length!==1)return false}}return a.every((v,j)=>v===X[j])}

function fullMul(a,b){const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add[c[i+j]][mul[a[i]][b[j]]];return c;}
function fullAdd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>add[a[i]??0][b[i]??0]);}
function compose(P,L){let a=[0];for(let i=P.length-1;i>=0;i--)a=fullAdd(trim(fullMul(a,L)),[P[i]]);return a;}
function LP(U){return U.reduce((f,a)=>fullMul(f,[neg[a],1]),[1]);}
const candidates=new Set();
function put(g){if(g.length!==11||g[10]!==1)throw Error('center');candidates.add(encode(fullMul(g,g).slice(10,20)));}
// Every possible empty orbit has size <=K. For p not dividing 10, translation kills trace.
// F25 u=1: scale s=8,12,24, center its lift; F25 u=5: normalize U=F5; s=2/4, use g=L_U^2+c.
for(let s=1;s<=q-1;s++)if((q-1)%s===0&&q*(q-1)/s<=K){
 const gaps=[];for(let j=2;j<=10;j++)if(j%s===0)gaps.push(j);
 if(!Number.isSafeInteger(q**gaps.length))throw Error("too many templates");
 for(let z=0;z<q**gaps.length;z++){
  const g=Array(11).fill(0);g[10]=1;decode(z,gaps.length).forEach((a,i)=>g[10-gaps[i]]=a);
  put(g);
 }
}
if(q===25)for(let a=0;a<q;a++){const g=fullMul(LP([0,1,2,3,4]),LP([0,1,2,3,4]));g[0]=add[g[0]][a];put(g);}
for(const v of candidates)if(!Number.isSafeInteger(v))throw Error("unsafe coefficient code");
let attempts=0,max=0,witnesses=[],sums=0;
for(const hi of candidates){
 let yes=false;const h=decode(hi,10);
 for(let lo=1;lo<q**10;lo++){
  attempts++;
  if(irreducible(decode(lo,10).concat(h,[1]))){max=Math.max(max,lo);sums+=lo;witnesses.push([hi,lo]);yes=true;break;}
 }
 if(!yes)throw Error('no witness '+JSON.stringify([q,hi]));
}
return {q,K,candidates:candidates.size,attempts,max,sums,witnesses:candidates.size<5?witnesses:undefined};
}
for(const q of Q)emit(JSON.stringify(replay(q)));
