// R10 #03: exact exhaustive two-pair-orbit exclusion, n=10.
// Enumerate simultaneous permutation orbits of symmetric binary 6x6 cores.
function decode(x,n){let A=Array.from({length:n},()=>Array(n).fill(0)),k=0;for(let i=0;i<n;i++)for(let j=i;j<n;j++,k++)A[i][j]=A[j][i]=(x>>k)&1;return A}
function encode(A,p){let x=0,k=0;for(let i=0;i<p.length;i++)for(let j=i;j<p.length;j++,k++)x+=A[p[i]][p[j]]*2**k;return x}
function canon(A){let n=A.length,colors=A.map((r,i)=>r[i]);for(;;){let keys=A.map((r,i)=>colors[i]+":"+r.map((v,j)=>v?colors[j]:null).filter(x=>x!==null).sort((a,b)=>a-b).join(","));let uniq=[...new Set(keys)].sort();let next=keys.map(k=>uniq.indexOf(k)),stable=uniq.length===new Set(colors).size;colors=next;if(stable)break}
let cells=Array.from({length:Math.max(...colors)+1},()=>[]);for(let i=0;i<n;i++)cells[colors[i]].push(i);
let p=[],best=Infinity;function c(k){if(k===cells.length){best=Math.min(best,encode(A,p));return}
let row=cells[k];function perm(i){if(i===row.length){let z=p.length;p.push(...row);c(k+1);p.length=z;return}
for(let j=i;j<row.length;j++){[row[i],row[j]]=[row[j],row[i]];perm(i+1);[row[i],row[j]]=[row[j],row[i]]}}
perm(0)}c(0);return best}
let L=[0,1],counts=[2];
for(let n=2;n<=6;n++){let S=new Set;for(let x of L){let A=decode(x,n-1);for(let mask=0;mask<2**n;mask++){let B=A.map((r,i)=>[...r,(mask>>i)&1]);B.push(Array.from({length:n},(_,i)=>(mask>>i)&1));S.add(canon(B))}}L=[...S];counts.push(L.length);console.log("orbits",n,L.length)}
if(counts.join()!=="2,6,20,90,544,5096")throw Error("orbit count");
function det(A){let B=A.map(r=>r.slice()),n=B.length,prev=1,sign=1;for(let k=0;k<n-1;k++){let i=k;while(i<n&&!B[i][k])i++;if(i===n)return 0;if(i!==k){[B[i],B[k]]=[B[k],B[i]];sign=-sign}
let p=B[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let v=p*B[i][j]-B[i][k]*B[k][j];if(v%prev)throw Error("Bareiss division");B[i][j]=v/prev}B[i][k]=0}prev=p}return sign*B[n-1][n-1]}
function adj(D){let n=D.length,C=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i;j<n;j++){let M=D.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i));C[i][j]=C[j][i]=((i+j)%2?-1:1)*det(M)}return C}

// Synchronized two pair swaps, including independent swaps.
const patterns=[[1,1,0,2],[1,1,2,2]];
for(let a=0;a<=2;a++)for(let b=0;b<=2;b++)if(a!==1||b!==1)patterns.push([a,b,1,2+(a===1?1:0)+(b===1?1:0)]);
let countD=0,count=0,mx=-1,arg=null;
for(let code of L){let D=decode(code,6),d=det(D);if(d%2===0)continue;countD++;let C=adj(D);
 for(let i=0;i<6;i++)for(let j=0;j<6;j++){let test=0;for(let k=0;k<6;k++)test+=D[i][k]*C[k][j];if(test!==(i===j?d:0))throw Error("adjugate check")}
 let V=[],q=[];for(let mask=0;mask<64;mask++){let v=Array(6).fill(0);for(let j=0;j<6;j++)if(mask>>j&1)for(let i=0;i<6;i++)v[i]+=C[i][j];let r=0;for(let i=0;i<6;i++)r+=(mask>>i&1)*v[i];V.push(v);q.push(r)}
 for(let m=0;m<64;m++)for(let k=m;k<64;k++){let v=V[m],w=V[k],r=0;for(let i=0;i<6;i++)r+=(m>>i&1)*w[i];
 for(let [a,b,c,comp] of patterns){let h11=a*d-2*q[m],h22=b*d-2*q[k],h12=c*d-2*r,dh=h11*h22-h12*h12;if(dh!==d&&dh!==-d)continue;let delta=dh/d;count++;
 let U11=delta*h22,U22=delta*h11,U12=-delta*h12,W1=Array(6),W2=Array(6);let score=comp+U11**2+U22**2+2*U12**2;
 for(let i=0;i<6;i++){let x=U11*v[i]+U12*w[i],y=U12*v[i]+U22*w[i];if(x%d||y%d)throw Error("W division");W1[i]=x/d;W2[i]=y/d;score+=4*(W1[i]**2+W2[i]**2)}
 for(let i=0;i<6;i++)for(let j=i;j<6;j++){let z=C[i][j]+2*(v[i]*W1[j]+w[i]*W2[j]);if(z%d)throw Error("Z division");score+=(i===j?1:2)*(z/d)**2}
 if(!Number.isSafeInteger(score))throw Error("integer score");if(score>mx){mx=score;arg={code,m,k,a,b,c,comp,d,delta}}}}
}
console.log("two-pair filtered",countD,"candidates",count,"max",mx,arg);if(countD!==1746||count!==8423680||mx!==43216)throw Error("replay mismatch");