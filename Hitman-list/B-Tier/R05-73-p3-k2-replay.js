// Exact fixed p=3,k=2 target replay, all prime targets t≤1e6. Node.js.
// Compare R04-73-p3-replay.txt. This verifies finite arithmetic membership, not universal existence.
function replay(){
let n=3000000,spf=new Int32Array(n+1);for(let i=2;i<=n;i++)if(!spf[i]){spf[i]=i;if(i*i<=n)for(let j=i*i;j<=n;j+=i)spf[j]||=i;}
function admissible(x,mod){if(!Number.isInteger(x)||x<1||x%3===0)return false;while(x>1){let p=spf[x],q=1;while(x%p===0){x/=p;q=q*p}if(q%mod!==1)return false;}return true}
let c={targets:0,F:0,NF:0,NC:0,oldUnion:0,K2:0,K2new:0,union:0},ex=[];
function divisors(x){let d=[1];while(x>1){let p=spf[x],q=1,b=d.slice();while(x%p===0){x/=p;q*=p;for(let z of b)d.push(z*q)}}return d}
for(let t=5;t<=1000000;t++)if(spf[t]===t){c.targets++;let F=admissible(3*t-8,3),x=t-8;while(x>0&&x%3===0)x/=3;let NF=x>0&&admissible(x,3);let L=(3*t-56)/19,NC=Number.isInteger(L)&&L>1&&admissible(L,3);if(F)c.F++;if(NF)c.NF++;if(NC)c.NC++;let old=F||NF||NC;if(old)c.oldUnion++;
let K2=false;if(t>24&&t%3===2){for(let M1 of divisors(t-24)){let M2=((t-24)/M1-8)/3;if(admissible(M1,3)&&admissible(M2,9)){K2=true;if(!old&&ex.length<10)ex.push([t,M1,M2]);break}}}
if(K2)c.K2++;if(K2&&!old)c.K2new++;if(K2||old)c.union++;}
return {c,ex}}
console.log(JSON.stringify(replay(),null,2));
