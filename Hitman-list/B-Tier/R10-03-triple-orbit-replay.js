// R10 #03: exact exhaustive triple-orbit exclusion, n=10.
// Enumerate simultaneous permutation orbits of symmetric binary 7x7 cores.
function decode(x,n){let A=Array.from({length:n},()=>Array(n).fill(0)),k=0;for(let i=0;i<n;i++)for(let j=i;j<n;j++,k++)A[i][j]=A[j][i]=(x>>k)&1;return A}
function encode(A,p){let x=0,k=0;for(let i=0;i<p.length;i++)for(let j=i;j<p.length;j++,k++)x+=A[p[i]][p[j]]*2**k;return x}
function canon(A){let n=A.length,colors=A.map((r,i)=>r[i]);for(;;){let keys=A.map((r,i)=>colors[i]+":"+r.map((v,j)=>v?colors[j]:null).filter(x=>x!==null).sort((a,b)=>a-b).join(","));let uniq=[...new Set(keys)].sort();let next=keys.map(k=>uniq.indexOf(k)),stable=uniq.length===new Set(colors).size;colors=next;if(stable)break}
let cells=Array.from({length:Math.max(...colors)+1},()=>[]);for(let i=0;i<n;i++)cells[colors[i]].push(i);
let p=[],best=Infinity;function c(k){if(k===cells.length){best=Math.min(best,encode(A,p));return}
let row=cells[k];function perm(i){if(i===row.length){let z=p.length;p.push(...row);c(k+1);p.length=z;return}
for(let j=i;j<row.length;j++){[row[i],row[j]]=[row[j],row[i]];perm(i+1);[row[i],row[j]]=[row[j],row[i]]}}
perm(0)}c(0);return best}
let L=[0,1],counts=[2];
for(let n=2;n<=7;n++){let S=new Set;for(let x of L){let A=decode(x,n-1);for(let mask=0;mask<2**n;mask++){let B=A.map((r,i)=>[...r,(mask>>i)&1]);B.push(Array.from({length:n},(_,i)=>(mask>>i)&1));S.add(canon(B))}}L=[...S];counts.push(L.length);console.log("orbits",n,L.length)}
if(counts.join()!=="2,6,20,90,544,5096,79264")throw Error("orbit count");
function det(A){let B=A.map(r=>r.slice()),n=B.length,prev=1,sign=1;for(let k=0;k<n-1;k++){let i=k;while(i<n&&!B[i][k])i++;if(i===n)return 0;if(i!==k){[B[i],B[k]]=[B[k],B[i]];sign=-sign}
let p=B[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let v=p*B[i][j]-B[i][k]*B[k][j];if(v%prev)throw Error("Bareiss division");B[i][j]=v/prev}B[i][k]=0}prev=p}return sign*B[n-1][n-1]}
function adj(D){let n=D.length,C=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i;j<n;j++){let M=D.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i));C[i][j]=C[j][i]=((i+j)%2?-1:1)*det(M)}return C}
let countD=0,count=0,mx=-1,arg=null;
for(let code of L){let D=decode(code,7),d=det(D);if(d%3===0)continue;countD++;let C=adj(D),cc=0;for(let i=0;i<7;i++)for(let j=0;j<7;j++){cc+=C[i][j]**2;let test=0;for(let k=0;k<7;k++)test+=D[i][k]*C[k][j];if(test!==(i===j?d:0))throw Error("adjugate check")}
for(let mask=0;mask<128;mask++){let v=Array(7).fill(0);for(let j=0;j<7;j++)if(mask>>j&1)for(let i=0;i<7;i++)v[i]+=C[i][j];let q=0,vv=0;for(let i=0;i<7;i++){q+=(mask>>i&1)*v[i];vv+=v[i]**2}let ac=0;for(let i=0;i<7;i++)for(let j=0;j<7;j++)ac+=v[i]*C[i][j]*v[j];
for(let a of [1,2]){let delta=a*d-3*q;if(Math.abs(delta)!==1)continue;count++;let W=cc+6*delta*ac+9*vv**2;if(!Number.isSafeInteger(W)||W%(d*d))throw Error("score arithmetic");let score=2+d*d+6*vv+W/(d*d);if(score>mx){mx=score;arg={code,mask,a,d,delta}}}}}
console.log("filtered",countD,"candidates",count,"max",mx,arg);if(countD!==37990||count!==1377757||mx!==26503)throw Error("replay mismatch");
