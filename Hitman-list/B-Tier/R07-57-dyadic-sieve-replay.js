// R07 #57: exact necessary modular sieve, n in (2^44,2^83).
// Node JS. No primality verification of survivors needed if none.
let primes=[];for(let p=3;p<=5000;p+=2){if(primes.every(q=>q*q>p||p%q))primes.push(p)}
function order(p){let a=2,j=1;while(a!=1){a=2*a%p;j++}return j}
let d=1n,result=[],start=Date.now(); for(let K=3;K<=82;K++){
if(primes.includes(K)&&order(K)==K-1)d*=BigInt(K);
if(K<44)continue;
let lo=Number(((1n<<BigInt(K))+d-1n)/(2n*d)),hi=Number(((1n<<BigInt(K+1))-1n-d)/(2n*d));
while(BigInt(2*lo+1)*d<=(1n<<BigInt(K)))lo++;while(lo>0&&BigInt(2*(lo-1)+1)*d>(1n<<BigInt(K)))lo--;
if(!Number.isSafeInteger(2*hi+1)||!Number.isSafeInteger(2*lo+1)||!(BigInt(2*hi+1)*d<(1n<<BigInt(K+1)))||BigInt(2*(hi+1)+1)*d<(1n<<BigInt(K+1)))throw Error('bounds');
let tests=[],wheelP=new Set([7,17,23,41,47]);for(let p of primes){let dm=Number(d%BigInt(p));if(!dm)continue;let forbid=new Uint8Array(p);let a=2;for(let j=1;j<K;j++){forbid[a]=1;a=2*a%p}let allow=new Uint8Array(p),cnt=0;for(let m=0;m<p;m++){let t=(2*m+1)*dm%p;allow[m]=1-forbid[t];cnt+=allow[m]}tests.push({p,allow,cnt});}
let W=1,R=[0];for(let t of tests.filter(t=>wheelP.has(t.p))){let out=[];for(let r of R)for(let j=0;j<t.p;j++){let v=r+W*j;if(t.allow[v%t.p])out.push(v)}R=out;W*=t.p}
let rem=tests.filter(t=>!wheelP.has(t.p)).sort((a,b)=>a.cnt*b.p-b.cnt*a.p);
let nc=0,surv=[];for(let r of R){let m=r+W*Math.max(0,Math.ceil((lo-r)/W));for(;m<=hi;m+=W){nc++;let ok=true;for(let t of rem)if(!t.allow[m%t.p]){ok=false;break}if(ok){surv.push(m);if(surv.length>=10)break}}if(surv.length>=10)break}
result.push({K,lo,hi,d:d.toString(),wheel:W,wheelres:R.length,nc,surv});if(surv.length)throw Error(JSON.stringify(result));
}
const total=result.reduce((s,r)=>s+r.nc,0);
console.log({counts:result.map(r=>r.nc),elapsed:Date.now()-start,total,allEmpty:result.every(r=>!r.surv.length)});
if(result.length!==39||total!==367105990||!result.every(r=>r.wheel===5274199&&r.wheelres===217728))throw Error("unexpected replay count");
