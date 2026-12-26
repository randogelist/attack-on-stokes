// Exact cluster-prime residue-class necessary sieve; M odd primorial to19.
// Node.js no dependencies. No claim survivors are realizable cluster primes.
let M=3*5*7*11*13*17*19,ok=new Uint8Array(M).fill(1);for(let p of [3,5,7,11,13,17,19])for(let a=0;a<M;a+=p)ok[a]=0;
let alive=[];for(let a=0;a<M;a++)if(ok[a])alive.push(a);
let isprime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
let primes=[],res={3:alive.length};
for(let t=3;t<=301;t+=2){if(isprime(t)){primes.push(t)}else{
let w=0;for(let a of alive){let found=false;for(let q of primes){let b=a-(t-q);if(b<0)b+=M;if(ok[b]){found=true;break}}if(found)alive[w++]=a}alive.length=w}
if([9,15,27,51,101,201,301].includes(t))res[t]=alive.length}
console.log(JSON.stringify({M,res},null,2));
