// Standalone Node verifier of degree-20 witnesses for F3 and F27.
// F3: 9963 scaling representatives, 125025 candidate tests, max low code 173,
// checksum 180118. F27: low code 36 gives T^20 + T + z^2.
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
for(let hi=start;hi<Math.min(end,span);hi++){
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

emit(JSON.stringify(replay(3,0,19683,2000)));
}
{
function replay(q){const m=10;
 const p=q===9||q===27?3:q===25?5:q===49?7:q,n=2*m, ext=(q!==p), B=22, K=Number(BigInt((m-1)**2)*BigInt(q)**BigInt(2*m)/(BigInt(q)**BigInt(m)-BigInt(B))**2n);
 const f27add=(a,b)=>{let r=0,base=1;for(let i=0;i<3;i++){r+=((a%3+b%3)%3)*base;a=Math.floor(a/3);b=Math.floor(b/3);base*=3}return r};const f27mul=(a,b)=>{let A=[],B=[];for(let i=0;i<3;i++){A.push(a%3);B.push(b%3);a=Math.floor(a/3);b=Math.floor(b/3)}let c=Array(5).fill(0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=A[i]*B[j];for(let i=4;i>=3;i--){c[i-2]+=c[i];c[i-3]+=c[i]}return c[0]%3+3*(c[1]%3)+9*(c[2]%3)};const add=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>q===27?f27add(a,b):ext?((a%p+b%p)%p)+p*((Math.floor(a/p)+Math.floor(b/p))%p):(a+b)%p));
 const mul=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>q===27?f27mul(a,b):ext?(((a%p)*(b%p)+(p===7?3:2)*Math.floor(a/p)*Math.floor(b/p))%p)+p*(((a%p)*Math.floor(b/p)+Math.floor(a/p)*(b%p))%p):(a*b)%p));
 const neg=Array.from({length:q},(_,a)=>add[a].indexOf(0));
 const inv=Array.from({length:q},(_,a)=>mul[a].indexOf(1));
 if(inv.slice(1).some(x=>x<1))throw Error("bad field");
 const decode=(z,k)=>Array.from({length:k},()=>{const v=z%q;z=Math.floor(z/q);return v});
 const encode=a=>a.reduceRight((s,v)=>q*s+v,0);
 const sub=(a,b)=>add[a][neg[b]];
 function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a}
 function rem(a,b){a=a.slice();while(a.length>=b.length&&a.length){const t=mul[a.at(-1)][inv[b.at(-1)]],shift=a.length-b.length;for(let j=0;j<b.length;j++)a[shift+j]=sub(a[shift+j],mul[t][b[j]]);trim(a)}return a}
 function gcd(a,b){a=trim(a.slice());b=trim(b.slice());while(b.length){let r=rem(a,b);a=b;b=r}return a}
 function prod(a,b,f){let c=Array(n*2-1).fill(0);for(let i=0;i<n;i++)if(a[i])for(let j=0;j<n;j++)if(b[j])c[i+j]=add[c[i+j]][mul[a[i]][b[j]]];for(let i=2*n-2;i>=n;i--)if(c[i])for(let j=0;j<n;j++)c[i-n+j]=sub(c[i-n+j],mul[c[i]][f[j]]);return c.slice(0,n)}
 function pow(a,e,f){let r=Array(n).fill(0);r[0]=1;while(e){if(e%2)r=prod(r,a,f);e=Math.floor(e/2);if(e)a=prod(a,a,f)}return r}
 const factors=[];for(let k=2;k<=n;k++)if(n%k===0&&!Array.from({length:k-2},(_,i)=>i+2).some(j=>j*j<=k&&k%j===0))factors.push(n/k);
 const X=Array(n).fill(0);X[1]=1;
 function irreducible(f){if(f[0]===0)return false;for(let x=1;x<q;x++){let val=1;for(let j=n-1;j>=0;j--)val=add[mul[val][x]][f[j]];if(!val)return false}let a=X;for(let i=1;i<=n;i++){a=pow(a,q,f);if(factors.includes(i)){const b=a.slice();b[1]=sub(b[1],1);if(gcd(f,b).length!==1)return false}}return a.every((v,j)=>v===X[j])}
for(let lo=1;lo<q**m;lo++){const f=decode(lo,m).concat(Array(m).fill(0),[1]);if(irreducible(f))return {q,m,K,lo,f};} throw Error('missing witness');}

emit(JSON.stringify(replay(27)));
}
