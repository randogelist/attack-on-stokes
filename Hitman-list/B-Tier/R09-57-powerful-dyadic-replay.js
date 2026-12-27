'use strict';
// Exact forced Artin-prime square divisibility: K=95..1,000,000.
const N=1000000,spf=new Uint32Array(N+1),pr=[];
for(let i=2;i<=N;i++){if(!spf[i]){spf[i]=i;pr.push(i);}for(let p of pr){if(p>spf[i]||i*p>N)break;spf[i*p]=p;}}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2);}return r;}
function artin(p){if(p===2)return false;let n=p-1;while(n>1){let l=spf[n];if(pow(2,(p-1)/l,p)===1)return false;while(n%l===0)n/=l;}return true;}
let count=0,S=0,d=1n,art=new Set(),rough=[],exceptions=[],mins=[1000,10000,100000].map(lo=>({lo,k:0,v:0}));
for(let k=3;k<=N;k++){if(spf[k]===k&&artin(k)){count++;art.add(k);S+=(BigInt(k)**32n).toString(2).length-1;if(k<=500)d*=BigInt(k);}for(let m of mins){let v=2*S-32*(k+1);if(k>=m.lo&&(!m.k||v*m.k<m.v*k)){m.k=k;m.v=v;}}if(k<95)continue;if(2*S<=32*(k+1)){rough.push(k);if(k>500||d*d<(1n<<BigInt(k+1)))exceptions.push({k,d});}}
let tested=0,survivors=[],rows=[];
for(let {k,d} of exceptions){let a=d*d,L=(1n<<BigInt(k))/a+1n,U=((1n<<BigInt(k+1))-1n)/a,tests=0;let sieve=pr.filter(p=>p<=5000&&p>2&&!(p<=k&&art.has(p))).map(p=>{let bad=new Uint8Array(p),v=2%p;for(let j=1;j<k;j++){bad[v]=1;v=v*2%p;}return {p,bad};});for(let t=L%2n?L:L+1n;t<=U;t+=2n){tests++;tested++;let n=a*t;if(sieve.every(({p,bad})=>!bad[Number(n%BigInt(p))]))survivors.push({k,t:String(t)});}rows.push({k,L:String(L),U:String(U),tests});}
if(count!==29341||S!==17214096||tested!==1678||survivors.length!==0)throw Error('replay mismatch');
if(mins.map(m=>[m.k,m.v].join(':')).join()!=='1860:836,18730:27508,191452:419592')throw Error('minimum mismatch');
console.log(JSON.stringify({count,S,rough,exceptions:rows,tested,survivors,mins}));
