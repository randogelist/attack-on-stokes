// Degree20 F9 nontrivial scaling/Frobenius stabilizer witness replay.
// F9 = F3[z]/(z²−2); same exact Frobenius-gcd algorithm as prime fields.
// F3: 9963 scaling representatives, 125025 candidate tests, max low code 173,
// checksum 180118. F27: low code 36 gives T^20 + T + z^2.
const emit=console.log;
{

function replay(mode,start,end,progress){const q=9;
const m=10,n=20,span=q**9;
const A=new Int32Array(81),M=new Int32Array(81);for(let a=0;a<9;a++)for(let b=0;b<9;b++){let x=a%3,y=(a/3)|0,r=b%3,s=(b/3)|0;A[9*a+b]=(x+r)%3+3*((y+s)%3);M[9*a+b]=(x*r+2*y*s)%3+3*((x*s+y*r)%3);}const add=(a,b)=>A[9*a+b],mul=(a,b)=>M[9*a+b],N=Array.from({length:9},(_,a)=>{for(let b=0;b<9;b++)if(add(a,b)===0)return b}),F=Array.from({length:9},(_,a)=>mul(mul(a,a),a));
const fact=(k)=>{let a=1;for(let i=2;i<=k;i++)a*=i;return a;};
const inv=Array.from({length:q},(_,a)=>{for(let b=1;b<q;b++)if(mul(a,b)===1)return b;return 0;});
if(inv.slice(1).some(x=>x===0))throw Error('field');const scales=[];for(let a of (mode==='semi'?[1,2]:[1,2,3,4,5,6,7,8])){let x=inv[a];let ws=[];for(let j=2;j<=10;j++){x=mul(x,inv[a]);ws.unshift(x);}scales.push(ws);}
const f=new Int32Array(n+1);f[n]=1;
const aa=new Int32Array(n+q);
const columns=new Int32Array(n*n);
const s1=new Int32Array(n),s2=new Int32Array(n), g1=new Int32Array(n+1),g2=new Int32Array(n+1);
const dec=(z,count,out,off)=>{for(let i=0;i<count;i++){out[i+off]=z%q;z=Math.floor(z/q);}};
function degree(a){let d=a.length-1;while(d>=0&&a[d]===0)d--;return d;}
function coprime(S){
 for(let i=0;i<=n;i++){g1[i]=f[i];g2[i]=i<n?S[i]:0;}
 g2[1]=add(g2[1],N[1]);
 let A=g1,B=g2,dA=n,dB=degree(g2);
 while(dB>0){
   const b=inv[B[dB]];
   while(dA>=dB){
     const u=N[mul(A[dA],b)], w=dA-dB;
     for(let j=0;j<dB;j++)A[w+j]=add(A[w+j],mul(u,B[j]));
     A[dA]=0;while(dA>=0&&A[dA]===0)dA--;
   }
   [A,B]=[B,A];[dA,dB]=[dB,dA];
 }
 return dB===0;
}
function irreducible(){
 if(f[0]===0)return false;
 for(let a=1;a<q;a++){let z=1;for(let j=n-1;j>=0;j--)z=add(mul(z,a),f[j]);if(z===0)return false;}
 // columns[j] contains the coefficients of X^(q*j) mod f.
 columns.fill(0);columns[0]=1;
 for(let j=1;j<n;j++){
   aa.fill(0);for(let i=0;i<n;i++)aa[i+q]=columns[(j-1)*n+i];
   for(let h=n+q-1;h>=n;h--){
     const u=N[aa[h]];
     if(u!==0)for(let k=0;k<n;k++)aa[h-n+k]=add(aa[h-n+k],mul(u,f[k]));
   }
   for(let i=0;i<n;i++)columns[j*n+i]=aa[i];
 }
 let S=s1,T=s2;
 for(let j=0;j<n;j++)S[j]=columns[n+j]; // Frobenius once
 for(let d=2;d<=10;d++){
   T.fill(0);for(let j=0;j<n;j++)if(S[j])for(let i=0;i<n;i++)T[i]=add(T[i],mul(S[j],columns[j*n+i]));
   
   if(!coprime(T))return false;
   [S,T]=[T,S];
 }
 return true;
}
let tries=0,reps=0,last=0,maxLow=0,checksum=0;
const eligible=new Set();if(mode==='even'){for(let h=0;h<9**5;h++){let hi=0,z=h;for(let k=0;k<5;k++){hi+=(z%9)*9**(2*k);z=Math.floor(z/9)}eligible.add(hi)}}else{for(let h=0;h<3**9;h++){let hi=0,z=h,nonzero=false;for(let i=0;i<9;i++){let c=z%3;z=Math.floor(z/3);hi+=c*9**i;if(i%2&&c)nonzero=true}if(nonzero)eligible.add(hi)}}let all=[...eligible].sort((a,b)=>a-b);for(let zidx=start;zidx<Math.min(end,all.length);zidx++){let hi=all[zidx];
 dec(hi,9,f,10);f[19]=0;
 let canon=true;
 for(const sc of scales){for(let sig=0;sig<(mode==='semi'?1:2);sig++){let z=0;for(let j=8;j>=0;j--)z=q*z+mul(sig?F[f[10+j]]:f[10+j],sc[j]);if(z<hi){canon=false;break;}}if(!canon)break;}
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

const params=(typeof process==="undefined"?[]:process.argv.slice(2));const mode=params[0]||"even";if(!["even","semi"].includes(mode))throw Error("mode");emit(JSON.stringify(replay(mode,Number(params[1]||0),Number(params[2]||1e9),20000)));
}
