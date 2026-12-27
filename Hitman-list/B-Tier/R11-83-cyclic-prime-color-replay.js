// R11 normal cyclic odd case interval-coloring certificates, integer-only finite replay.
const M=10000000,S=new Uint8Array(M+1);for(let p=2;p*p<=M;p++)if(!S[p])for(let n=p*p;n<=M;n+=p)S[n]=1;
function pow(a,n,m){let r=1;while(n){if(n%2)r=r*a%m;a=a*a%m;n=Math.floor(n/2)}return r}
function run(d,m){let phi=S[m]?m-Math.round(Math.sqrt(m)):m-1,ds=[2,3,5].filter(p=>d%p===0),r=0;for(let a=2;a<m;a++){if(m%a===0)continue;let b=pow(a,phi/d,m);if(pow(b,d,m)===1&&ds.every(p=>pow(b,d/p,m)!==1)){r=b;break}}if(!r)throw Error('no root');let L=Math.ceil(m/(d-1))-1,H=[1];for(let j=1;j<d/2;j++)H.push(H.at(-1)*r%m);if(pow(r,d/2,m)!==m-1)throw Error('not half orbit');let attempts=0;for(let c=L+1;c<=Math.floor(m/2);c++){attempts++;if(H.every(h=>{let v=c*h%m;return v>L&&v<m-L}))return {c,r,attempts}}return {r,c:null,attempts}}
let results=[];for(let [d,T]of [[8,500000],[10,10000000],[12,400000]]){let count=0,max=null,fail=[];for(let p=d+1;p<T;p+=d){if(S[p]||p===d+1)continue;count++;let a=run(d,p);if(!a.c)fail.push({p,...a});else if(!max||a.attempts>max.attempts)max={p,...a}}let pp=[11,13].includes(d+1)?run(d,(d+1)**2):null;if(pp&&(!pp.c||pow(pp.r,d/2,d+1)!==d))throw Error('prime-square projection');results.push({d,T,count,max,fail,pp})}
const c=[0,1,3,4,2,5,1,2,1,0,1,2,0,1,3,4,2,5,3,4,5,0,4,2,5,0,1,3,2,5,0,4,2,5,0,4,3];
const steps=Array.from({length:12},(_,i)=>pow(8,i,37));if(new Set(steps).size!==12)throw Error('p37 order');
for(let i=0;i<37;i++)for(let h of steps)if(c[i]===c[(i+h)%37])throw Error('p37 color fail');
console.log(JSON.stringify({results,p37colors:Math.max(...c)+1,p37edgesChecked:37*12}));
