// R13 #22 exact CRT enumeration of necessary composite minimum hypotenuse square gates.
// All arithmetic integer products at B=10^6 < 2^53.
const B=1000000,spf=new Int32Array(B+1);for(let i=2;i<=B;i++)if(!spf[i]){for(let j=i;j<=B;j+=i)if(!spf[j])spf[j]=i;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
function mod(a,p){return ((a%p)+p)%p}
const roots=new Map();function sqrtMinus(p){if(!roots.has(p)){let u=2;while(pow(u,(p-1)/2,p)===1)u++;let i=pow(u,(p-1)/4,p);if(i*i%p!==p-1)throw Error('root');roots.set(p,i)}return roots.get(p)}
let cases=0,excluded=0,total=0,max=0,even=0,four=0,primeR=0,primePass=0,first=null,first4=null;
for(let x=5;x<=B;x+=2){let z=x,F=1,fac=[],ok=true;while(z>1){let p=spf[z];z/=p;if(p%4!==1||z%p===0){ok=false;break}F*=p-1;fac.push(p)}if(!ok||fac.length<2)continue;cases++;let g=gcd(x,F),R=x/g,f=F/g,a=R-f;if(f%16||gcd(f,R)!==1)throw Error('premise');let U=1,rs=[0];for(let p of fac){if(R%p)continue;let i=sqrtMinus(p),b=mod(i*(f/4),p),uInv=pow(U%p,p-2,p);rs=rs.flatMap(t=>[b,mod(-b,p)].map(v=>t+U*mod((v-t)*uInv,p)));U*=p;}if(U!==R)throw Error('CRT');let ks=rs.filter(k=>k>0&&16*k*k<a*f).map(k=>{let j=(a*f/16-k*k)/R;if(!Number.isInteger(j)||j<1||16*j>=a)throw Error('bad gate');return {k,j}});if(spf[R]===R){primeR++;if(ks.length)primePass++;}if(!ks.length){excluded++;continue;}total+=ks.length;max=Math.max(max,ks.length);if(ks.some(z=>z.k%2===0))even++;if(ks.some(z=>z.k%4===0)){four++;if(first4===null)first4={x,g,R,f,ks}}if(first===null)first={x,g,R,f,ks};}
console.log(JSON.stringify({cases,excluded,allowed:cases-excluded,total,max,even,four,primeR,primePass,first,first4}));