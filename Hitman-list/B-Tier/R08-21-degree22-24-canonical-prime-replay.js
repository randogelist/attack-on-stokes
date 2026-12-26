// Exact canonical high-block prime-field verifier for R8 degree22/24. For p not dividing m and q odd.
const emit=console.log;
function replay(q,m,start,end,progress){
const n=2*m,span=q**(m-1);
const mod=x=>((x%q)+q)%q;
const fact=(k)=>{let a=1;for(let i=2;i<=k;i++)a*=i;return a;};
const inv=Array.from({length:q},(_,a)=>{for(let b=1;b<q;b++)if(a*b%q===1)return b;return 0;});
const scales=[];
for(let a=2;a<q;a++){let x=inv[a];let ws=[];for(let j=2;j<=m;j++){x=x*inv[a]%q;ws.unshift(x);}scales.push(ws);}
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
 for(let d=2;d<=m;d++){
   T.fill(0);for(let j=0;j<n;j++)if(S[j])for(let i=0;i<n;i++)T[i]+=S[j]*columns[j*n+i];
   for(let i=0;i<n;i++)T[i]%=q;
   if(!coprime(T))return false;
   [S,T]=[T,S];
 }
 return true;
}
let tries=0,reps=0,last=0,maxLow=0,checksum=0;
const K=(m-1)**2,eligible=new Set();for(let d=2;d<=q-1;d++)if((q-1)%d===0&&q*(q-1)/d<=K){let pos=[];for(let j=2;j<=m;j++)if(j%d===0)pos.push(m-j);for(let z=0;z<q**pos.length;z++){let k=z,hi=0;for(let i of pos){hi+=(k%q)*q**i;k=Math.floor(k/q)}eligible.add(hi)}}
let all=[...eligible].sort((a,b)=>a-b);for(let zidx=start;zidx<Math.min(end,all.length);zidx++){let hi=all[zidx];dec(hi,m-1,f,m);f[n-1]=0;let canon=true;for(const sc of scales){let z=0;for(let j=m-2;j>=0;j--)z=q*z+f[m+j]*sc[j]%q;if(z<hi){canon=false;break;}}if(!canon)continue;reps++;let ok=false;for(let lo=1;lo<100000;lo++){if(lo%q===0)continue;dec(lo,m,f,0);tries++;if(irreducible()){ok=true;checksum+=lo;maxLow=Math.max(maxLow,lo);break}}if(!ok)throw Error('missing witness '+hi);if(reps%progress===0)emit(JSON.stringify({q,m,start,end,hi,reps,tries,maxLow,checksum}))}return {q,m,start,end,eligible:all.length,reps,tries,maxLow,checksum};}
const args=process.argv.slice(2).map(Number);if(!args.length)throw Error('usage: node file.js q m [start] [end]');emit(JSON.stringify(replay(args[0],args[1],args[2]||0,args[3]||1e9,20000)));
