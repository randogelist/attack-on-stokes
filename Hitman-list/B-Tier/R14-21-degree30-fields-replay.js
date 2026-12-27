// R14 degree30: scaling-support affine orbit reduction, odd fields >=31.
function replay(q){
 const p=q===27||q===81?3:q===25||q===125?5:q===49?7:q===121?11:q===169?13:q,m=15,n=30;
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
 function irreducible(f){if(f[0]===0)return false;for(let x=1;x<q;x++){let val=1;for(let j=n-1;j>=0;j--)val=A[M[val][x]][f[j]];if(!val)return false}let a=X;for(let i=1;i<=n;i++){a=pow(a,q,f);if(i===6||i===10||i===15){const b=a.slice();b[1]=sub(b[1],1);if(gcd(f,b).length!==1)return false}}return a.every((v,j)=>v===X[j])}
 let eligible=new Map();const Q=BigInt(q), K=Number(196n*Q**30n/(Q**15n-30n-30n*Q**5n)**2n);
for(let d=1;d<=q-1;d++)if((q-1)%d===0&&q*(q-1)/d<=K){let pos=[];for(let j=1;j<=m;j++)if(j%d===0)pos.push(m-j);for(let z=0;z<q**pos.length;z++){let k=z,H=Array(m).fill(0);for(let i of pos){H[i]=k%q;k=Math.floor(k/q)}eligible.set(H.join(','),H)}}
 let reps=0,tries=0,checksum=0,maxLow=0;
 for(const H of eligible.values()){if(q===31){let key=H.join(','),canonical=true;for(let u=1;u<q;u++){let powers=[1];for(let j=1;j<=m;j++)powers[j]=M[powers[j-1]][u];let T=H.map((v,i)=>M[v][powers[m-i]]);if(T.join(',')<key){canonical=false;break}}if(!canonical)continue;}reps++;let yes=false;let rng=123456789>>>0;for(let lo=1;lo<100000;lo++){let L;if(q===125){L=Array.from({length:m},()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%q});if(L[0]===0)L[0]=1;}else{if(lo%q===0)continue;L=digit(lo,m,q);}let f=L.concat(H,[1]);tries++;if(irreducible(f)){checksum+=lo;maxLow=Math.max(maxLow,lo);yes=true;break}}if(!yes)throw Error('missing '+q+' '+H)}
 return {q,K,modulus,reps,tries,maxLow,checksum};
}
const fields=[31,37,41,43,47,49,53,59,61,67,71,73,79,81,83,89,97,101,103,107,109,113,121,125,127,131,137,139,149,151,157,163,167,169,173,179,181,191,193];
for(const q of fields)console.log(JSON.stringify(replay(q)));
