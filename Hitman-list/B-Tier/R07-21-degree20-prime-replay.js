// Standalone degree20 verifier of normalized scaling-orbit candidates in F5/F7/F11/F13 (nontrivial affine stabilizers only for F5/F7).
// F5/F7 only nontrivial stabilizer subclass; F11/F13 complete via orbit bound K=81.
const emit=console.log;
{

function replay(q,start,end,progress){
const m=10,n=20,span=q**9;
const mod=x=>((x%q)+q)%q;
const fact=(k)=>{let a=1;for(let i=2;i<=k;i++)a*=i;return a;};
const inv=Array.from({length:q},(_,a)=>{for(let b=1;b<q;b++)if(a*b%q===1)return b;return 0;});
const scales=[];
for(let a=2;a<q;a++){let x=inv[a];let ws=[];for(let j=2;j<=10;j++){x=x*inv[a]%q;ws.unshift(x);}scales.push(ws);}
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
 for(let d=2;d<=10;d++){
   T.fill(0);for(let j=0;j<n;j++)if(S[j])for(let i=0;i<n;i++)T[i]+=S[j]*columns[j*n+i];
   for(let i=0;i<n;i++)T[i]%=q;
   if(!coprime(T))return false;
   [S,T]=[T,S];
 }
 return true;
}
let tries=0,reps=0,last=0,maxLow=0,checksum=0;
const eligible=new Set(); if(q===5){for(let code0=0;code0<q**5;code0++){let t=code0,code=0;for(let k=0;k<5;k++){code+=(t%q)*q**(2*k);t=Math.floor(t/q)}eligible.add(code)}for(let c=0;c<q;c++)for(let d=0;d<q;d++){let g=Array(11).fill(0);g[10]=1;g[6]=q-2;g[2]=1;g[5]=c;g[1]=(q-c)%q;g[0]=d;let f2=Array(21).fill(0);for(let a=0;a<11;a++)for(let b=0;b<11;b++)f2[a+b]=(f2[a+b]+g[a]*g[b])%q;let code=0;for(let k=18;k>=10;k--)code=q*code+f2[k];eligible.add(code)}}else for(let d=2;d<=q-1;d++)if((q-1)%d===0 && q*(q-1)/d<=81){let pos=[];for(let j=2;j<=10;j++)if(j%d===0)pos.push(10-j);for(let z=0;z<q**pos.length;z++){let n=z,hi=0;for(let i of pos){hi+=(n%q)*q**i;n=Math.floor(n/q)}eligible.add(hi)}} let all=[...eligible].sort((a,b)=>a-b);for(let zidx=start;zidx<Math.min(end,all.length);zidx++){let hi=all[zidx];
 dec(hi,9,f,10);f[19]=0;
 let canon=true;
 for(const sc of scales){let z=0;for(let j=8;j>=0;j--)z=q*z+f[10+j]*sc[j]%q;if(z<hi){canon=false;break;}}
 if(!canon)continue;
 reps++;
 let ok=false;
 for(let lo=1;lo<q**10;lo++){
    if(lo%q===0)continue;dec(lo,10,f,0);tries++;
    if(irreducible()){ok=true;checksum+=lo;maxLow=Math.max(maxLow,lo);break;}
 }
 if(!ok)throw Error('missing witness hi='+hi);
 if(reps%progress===0)emit(JSON.stringify({q,start,end,hi,reps,tries,maxLow,checksum}));
}
return {q,start,end,reps,tries,maxLow,checksum};
}

const params=(typeof process==="undefined"?[]:process.argv.slice(2)).map(Number);const q=params[0]||11;if(![5,7,11,13].includes(q))throw Error("field");emit(JSON.stringify(replay(q,params[1]||0,params[2]||1e9,20000)));
}
