// R08 #57: exact adaptive necessary modular sieve, n in (2^83,2^95).
// Node JS. No primality verification of survivors needed if none.
let primes=[];for(let p=3;p<=5000;p+=2){if(primes.every(q=>q*q>p||p%q))primes.push(p)}
function order(p){let a=2,j=1;while(a!=1){a=2*a%p;j++}return j}
let d=1n,result=[],start=Date.now(); for(let K=3;K<=94;K++){
if(primes.includes(K)&&order(K)==K-1)d*=BigInt(K);
if(K<83)continue;
let lo=Number(((1n<<BigInt(K))+d-1n)/(2n*d)),hi=Number(((1n<<BigInt(K+1))-1n-d)/(2n*d));
while(BigInt(2*lo+1)*d<=(1n<<BigInt(K)))lo++;while(lo>0&&BigInt(2*(lo-1)+1)*d>(1n<<BigInt(K)))lo--;
if(!Number.isSafeInteger(2*hi+1)||!Number.isSafeInteger(2*lo+1)||!(BigInt(2*hi+1)*d<(1n<<BigInt(K+1)))||BigInt(2*(hi+1)+1)*d<(1n<<BigInt(K+1)))throw Error('bounds');
let tests=[],wheelP=new Set([101,107,131,139]);for(let p of primes){let dm=Number(d%BigInt(p));if(!dm)continue;let forbid=new Uint8Array(p);let a=2;for(let j=1;j<K;j++){forbid[a]=1;a=2*a%p}let allow=new Uint8Array(p),cnt=0;for(let m=0;m<p;m++){let t=(2*m+1)*dm%p;allow[m]=1-forbid[t];cnt+=allow[m]}tests.push({p,allow,cnt});}
let W=1,R=[0];for(let t of tests.filter(t=>wheelP.has(t.p))){let out=[];for(let r of R)for(let j=0;j<t.p;j++){let v=r+W*j;if(t.allow[v%t.p])out.push(v)}R=out;W*=t.p}
let rem=tests.filter(t=>!wheelP.has(t.p)).sort((a,b)=>a.cnt*b.p-b.cnt*a.p);
let nc=0,surv=[];for(let r of R){let m=r+W*Math.max(0,Math.ceil((lo-r)/W));for(;m<=hi;m+=W){nc++;let ok=true;for(let t of rem)if(!t.allow[m%t.p]){ok=false;break}if(ok){surv.push(m);if(surv.length>=10)break}}if(surv.length>=10)break}
result.push({K,lo,hi,d:d.toString(),wheel:W,wheelres:R.length,nc,surv});if(surv.length)throw Error(JSON.stringify(result));
}
const total=result.reduce((s,r)=>s+r.nc,0);
console.log({counts:result.map(r=>r.nc),elapsed:Date.now()-start,total,allEmpty:result.every(r=>!r.surv.length)});
const counts=[703051,1230351,2141670,3705587,6367853,10860389,18364986,30758134,50949381,83323649,134237296,212405963],residues=[1326675,1161216,1010735,874368,751275,640640,541671,453600,375683,307200,247455,195776];
if(result.length!==12||total!==555048310||!result.every((r,i)=>r.wheel===196784663&&r.wheelres===residues[i]&&r.nc===counts[i]&&r.d==="46386460035477705"))throw Error("unexpected replay count");
