// R11 degree24 characteristic3 templates F27 and F81.
function replay(q){
 const p=3,m=12,n=24;
 let e=0,v=q;while(v>1){if(v%p)throw Error('not prime power');v/=p;e++}
 const digit=(z,k,base)=>Array.from({length:k},()=>{const v=z%base;z=Math.floor(z/base);return v}), enc=(a,base)=>a.reduceRight((s,v)=>base*s+v,0);
 const digits=Array.from({length:q},(_,a)=>digit(a,e,p));
 const A=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>enc(digits[a].map((x,i)=>(x+digits[b][i])%p),p)));
 let M,inv,modulus=null;
 function mt(a,b,f){let c=Array(2*e-1).fill(0);for(let i=0;i<e;i++)for(let j=0;j<e;j++)c[i+j]+=digits[a][i]*digits[b][j];for(let i=2*e-2;i>=e;i--){let d=c[i]%p;for(let j=0;j<e;j++)c[i-e+j]=(c[i-e+j]+p*p-d*f[j])%p;}return enc(c.slice(0,e).map(x=>x%p),p)}
 for(let z=1;z<q;z++){let f=digit(z,e,p);if(!f[0])continue;let mm=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>mt(a,b,f))), ii=mm.map(row=>row.indexOf(1));if(ii.slice(1).every(x=>x>0)){M=mm;inv=ii;modulus=f.concat(1);break}}
 if(!M)throw Error('bad field '+q);
 const neg=A.map(row=>row.indexOf(0)), sub=(a,b)=>A[a][neg[b]];
 function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a}
 function rem(a,b){a=a.slice();while(a.length>=b.length&&a.length){const t=M[a.at(-1)][inv[b.at(-1)]],shift=a.length-b.length;for(let j=0;j<b.length;j++)a[shift+j]=sub(a[shift+j],M[t][b[j]]);trim(a)}return a}
 function gcd(a,b){a=trim(a.slice());b=trim(b.slice());while(b.length){let r=rem(a,b);a=b;b=r}return a}
 function prod(a,b,f){let c=Array(n*2-1).fill(0);for(let i=0;i<n;i++)if(a[i])for(let j=0;j<n;j++)if(b[j])c[i+j]=A[c[i+j]][M[a[i]][b[j]]];for(let i=2*n-2;i>=n;i--)if(c[i])for(let j=0;j<n;j++)c[i-n+j]=sub(c[i-n+j],M[c[i]][f[j]]);return c.slice(0,n)}
 function pow(a,e,f){let r=Array(n).fill(0);r[0]=1;while(e){if(e%2)r=prod(r,a,f);e=Math.floor(e/2);if(e)a=prod(a,a,f)}return r}
 const X=Array(n).fill(0);X[1]=1;
 function irreducible(f){if(f[0]===0)return false;for(let x=1;x<q;x++){let val=1;for(let j=n-1;j>=0;j--)val=A[M[val][x]][f[j]];if(!val)return false}let a=X;for(let i=1;i<=n;i++){a=pow(a,q,f);if(i===8||i===12){const b=a.slice();b[1]=sub(b[1],1);if(gcd(f,b).length!==1)return false}}return a.every((v,j)=>v===X[j])}
 let eligible=new Map();const Q=BigInt(q), K=Number(121n*Q**24n/(Q**12n-1n-Q**4n)**2n);
 eligible.set('zero',Array(m-1).fill(0));
 if(q===27){for(let c=0;c<q;c++)for(let d=0;d<q;d++){let g=Array(m+1).fill(0);g[12]=1;g[10]=2;g[6]=A[2][c];g[4]=A[1][c];g[2]=c;g[0]=d;let h=Array(n+1).fill(0);for(let i=0;i<=m;i++)for(let j=0;j<=m;j++)h[i+j]=A[h[i+j]][M[g[i]][g[j]]];let H=h.slice(m,n-1);eligible.set(H.join(','),H);}}
 let reps=0,tries=0,checksum=0,maxLow=0;
 for(const H of eligible.values()){reps++;let yes=false;for(let lo=1;lo<100000;lo++){if(lo%q===0)continue;let f=digit(lo,m,q).concat(H,[0,1]);tries++;if(irreducible(f)){checksum+=lo;maxLow=Math.max(maxLow,lo);yes=true;break}}if(!yes)throw Error('missing '+q+' '+H)}
 return {q,K,modulus,reps,tries,maxLow,checksum};
}
const fields=[27,81];
for(const q of fields)console.log(JSON.stringify(replay(q)));
