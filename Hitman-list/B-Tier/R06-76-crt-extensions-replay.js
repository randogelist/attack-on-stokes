// Exact CRT extension of the R6 cluster-prime residue sieve to one additional prime.
// Counts reduced residues satisfying all necessary suffix tests, not actual primes.
let M=3*5*7*11*13*17*19,ok=new Uint8Array(M).fill(1);for(let p of [3,5,7,11,13,17,19])for(let a=0;a<M;a+=p)ok[a]=0;
let alive=[];for(let a=0;a<M;a++)if(ok[a])alive.push(a);
let isprime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
let primes=[],tests=[];for(let t=3;t<=301;t+=2){if(isprime(t)){primes.push(t)}else{let ds=primes.map(q=>t-q);tests.push({t,ds});let w=0;for(let a of alive){let found=false;for(let d of ds){let b=a-d;if(b<0)b+=M;if(ok[b]){found=true;break}}if(found)alive[w++]=a}alive.length=w}}
let ps=[23,29,31],res=Object.fromEntries(ps.map(q=>[q,{101:0,301:0}]));
function pop(x){x>>>=0;let c=0;while(x){x=(x&(x-1))>>>0;c++}return c}
for(let a of alive){let forbid=[1,1,1];for(let {t,ds} of tests){
 let first=[-1,-1,-1],diff=0;
 for(let d of ds){let b=a-d;if(b<0)b+=M;if(!ok[b])continue;for(let i=0;i<ps.length;i++)if(!(diff>>i&1)){let r=d%ps[i];if(first[i]<0)first[i]=r;else if(first[i]!==r)diff|=1<<i}if(diff===7)break}
 for(let i=0;i<ps.length;i++)if(!(diff>>i&1)){if(first[i]<0)throw Error('base survivor');forbid[i]|=1<<first[i]}
 if(t===99){for(let i=0;i<ps.length;i++)res[ps[i]][101]+=ps[i]-pop(forbid[i])}
 }
 for(let i=0;i<ps.length;i++)res[ps[i]][301]+=ps[i]-pop(forbid[i]);
}
console.log(JSON.stringify({M,base:alive.length,results:res},null,2));
