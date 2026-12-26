// Standalone Node.js. Examples:
//   node replay.js 5
//   node replay.js 7
//   node replay.js 7 0 1000000 10000  (half-open high-code range)
// Codes are low-power-first base q. The normalized high part contains coefficients
// of degrees 9..16; degree 17 is zero and the monic term has coefficient 1.
// Exact deterministic positive witness search: no trial division by approximate arithmetic.
const emit=console.log;

function replay(q,start,end,progress){
const m=9,n=18,span=q**8;
const mod=x=>((x%q)+q)%q;
const fact=(k)=>{let a=1;for(let i=2;i<=k;i++)a*=i;return a;};
const inv=Array.from({length:q},(_,a)=>{for(let b=1;b<q;b++)if(a*b%q===1)return b;return 0;});
const scales=[];
for(let a=2;a<q;a++){let x=inv[a];let ws=[];for(let j=2;j<=9;j++){x=x*inv[a]%q;ws.unshift(x);}scales.push(ws);}
const f=new Int32Array(n+1);f[n]=1;
const aa=new Int32Array(n+q);
const columns=new Int32Array(n*n);
const s1=new Int32Array(n),s2=new Int32Array(n), g1=new Int32Array(n+1),g2=new Int32Array(n+1);
const dec=(z,count,out,off)=>{for(let i=0;i<count;i++){out[i+off]=z%q;z=Math.floor(z/q);}};
function degree(a){let d=a.length-1;while(d>=0&&a[d]===0)d--;return d;}
function coprime(S){
 for(let i=0;i<=n;i++){g1[i]=f[i];g2[i]=i<n?S[i]:0;}
 g2[1]=(g2[1]+q-1)%q;
 let A=g1,B=g2,dA=n,dB=degree(g2);
 while(dB>0){
   const b=inv[B[dB]];
   while(dA>=dB){
     const u=(A[dA]*b)%q, w=dA-dB;
     for(let j=0;j<dB;j++)A[w+j]=(A[w+j]+(q-u)*B[j])%q;
     A[dA]=0;while(dA>=0&&A[dA]===0)dA--;
   }
   [A,B]=[B,A];[dA,dB]=[dB,dA];
 }
 return dB===0;
}
function irreducible(){
 if(f[0]===0)return false;
 for(let a=1;a<q;a++){let z=1;for(let j=n-1;j>=0;j--)z=(z*a+f[j])%q;if(z===0)return false;}
 // columns[j] contains the coefficients of X^(q*j) mod f.
 columns.fill(0);columns[0]=1;
 for(let j=1;j<n;j++){
   aa.fill(0);for(let i=0;i<n;i++)aa[i+q]=columns[(j-1)*n+i];
   for(let h=n+q-1;h>=n;h--){
     const u=(q-aa[h]%q)%q;
     if(u!==0)for(let k=0;k<n;k++)aa[h-n+k]+=u*f[k];
   }
   for(let i=0;i<n;i++)columns[j*n+i]=aa[i]%q;
 }
 let S=s1,T=s2;
 for(let j=0;j<n;j++)S[j]=columns[n+j]; // Frobenius once
 for(let d=2;d<=9;d++){
   T.fill(0);for(let j=0;j<n;j++)if(S[j])for(let i=0;i<n;i++)T[i]+=S[j]*columns[j*n+i];
   for(let i=0;i<n;i++)T[i]%=q;
   if(!coprime(T))return false;
   [S,T]=[T,S];
 }
 return true;
}
let tries=0,reps=0,last=0,maxLow=0,checksum=0;
for(let hi=start;hi<Math.min(end,span);hi++){
 dec(hi,8,f,9);f[17]=0;
 let canon=true;
 for(const sc of scales){let z=0;for(let j=7;j>=0;j--)z=q*z+f[9+j]*sc[j]%q;if(z<hi){canon=false;break;}}
 if(!canon)continue;
 reps++;
 let ok=false;
 for(let lo=1;lo<q**9;lo++){
    if(lo%q===0)continue;dec(lo,9,f,0);tries++;
    if(irreducible()){ok=true;checksum+=lo;maxLow=Math.max(maxLow,lo);break;}
 }
 if(!ok)throw Error('missing witness hi='+hi);
 if(reps%progress===0)emit(JSON.stringify({q,start,end,hi,reps,tries,maxLow,checksum}));
}
return {q,start,end,reps,tries,maxLow,checksum};
}

const q=Number(process.argv[2]||5);
if(q!==5&&q!==7)throw Error('q must be 5 or 7');
const start=Number(process.argv[3]||0), end=Number(process.argv[4]||q**8), step=Number(process.argv[5]||10000);
if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||start>end||end>q**8||!Number.isInteger(step)||step<1)throw Error('invalid range');
console.log(JSON.stringify(replay(q,start,end,step)));
