// Exact simultaneous CRT extension of R6 cluster-prime residue sieve by 23 and 29.
// Counts reduced residues satisfying all necessary suffix tests, not actual primes.
let M=3*5*7*11*13*17*19,ok=new Uint8Array(M).fill(1);for(let p of [3,5,7,11,13,17,19])for(let a=0;a<M;a+=p)ok[a]=0;
let alive=[];for(let a=0;a<M;a++)if(ok[a])alive.push(a);
let isprime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
let primes=[],tests=[];for(let t=3;t<=301;t+=2){if(isprime(t)){primes.push(t)}else{let ds=primes.map(q=>t-q);tests.push({t,ds});let w=0;for(let a of alive){let found=false;for(let d of ds){let b=a-d;if(b<0)b+=M;if(ok[b]){found=true;break}}if(found)alive[w++]=a}alive.length=w}}

// Simultaneous extension by two primes 23,29. For each t, first valid d
// says a blocked pair must lie in row d%23 or column d%29.
// Intersect these two branches with the other valid d's.
let res={101:0,301:0};
function pop(x){x>>>=0;let c=0;while(x){x=(x&(x-1))>>>0;c++}return c}
let ALL=(1<<29)-1,forbid=new Int32Array(23);
for(let a of alive){
 forbid.fill(1);forbid[0]=ALL;
 for(let {t,ds} of tests){
  let r=-1,c=-1,otherC=-1,otherR=-1,badR=false,badC=false;
  for(let d of ds){
   let b=a-d;if(b<0)b+=M;if(!ok[b])continue;
   let rr=d%23,cc=d%29;
   if(r<0){r=rr;c=cc;continue}
   if(rr!==r&&!badR){if(otherC<0)otherC=cc;else if(otherC!==cc)badR=true}
   if(cc!==c&&!badC){if(otherR<0)otherR=rr;else if(otherR!==rr)badC=true}
   if(badR&&badC)break;
  }
  if(r<0)throw Error('base survivor');
  if(!badR)forbid[r]|=otherC<0?ALL:1<<otherC;
  if(!badC){if(otherR<0){for(let rr=0;rr<23;rr++)forbid[rr]|=1<<c}else forbid[otherR]|=1<<c}
  if(t===99){let count=0;for(let rr=0;rr<23;rr++)count+=29-pop(forbid[rr]);res[101]+=count}
 }
 let count=0;for(let rr=0;rr<23;rr++)count+=29-pop(forbid[rr]);res[301]+=count;
}
let result={M,base:alive.length,ps:[23,29],res};
console.log(JSON.stringify(result));
if(result.base!==1022130||result.res[101]!==551473749||result.res[301]!==551465554)throw Error("unexpected replay");
