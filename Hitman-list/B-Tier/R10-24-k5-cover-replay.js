// R10 determinantal conjecture: exact K5 fractional triangle cover vertices.
const E=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)E.push([i,j]);
const T=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)T.push(E.map(([a,b])=>[i,j,k].includes(a)&&[i,j,k].includes(b)?1:0));
function subsets(k){let out=[];for(let mask=1;mask<1024;mask++){let a=[];for(let i=0;i<10;i++)if(mask>>i&1)a.push(i);if(a.length===k)out.push(a)}return out}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
function solve(A){let n=A.length,prev=1;for(let k=0;k<n-1;k++){let i=k;while(i<n&&!A[i][k])i++;if(i===n)return null;if(i!==k)[A[i],A[k]]=[A[k],A[i]];let p=A[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<=n;j++){let v=A[i][j]*p-A[i][k]*A[k][j];if(!Number.isSafeInteger(v)||v%prev)throw Error('Bareiss');A[i][j]=v/prev}A[i][k]=0}prev=p}
 let D=A[n-1][n-1];if(!D)return null;let x=Array(n).fill(0);for(let i=n-1;i>=0;i--){let y=D*A[i][n]-x.reduce((s,v,j)=>s+(j>i?A[i][j]*v:0),0);if(!Number.isSafeInteger(y)||y%A[i][i])throw Error('backsolve');x[i]=y/A[i][i]}if(D<0){D=-D;x=x.map(v=>-v)}let g=x.reduce(gcd,D);return[D/g,x.map(v=>v/g)]}
let count=0,V=new Map();for(let k=1;k<=10;k++){let list=subsets(k);for(let S of list)for(let R of list){count++;let A=R.map(i=>[...S.map(j=>T[i][j]),1]),res=solve(A);if(!res)continue;let[D,x]=res;if(x.some(v=>v<=0||v>D))continue;let y=Array(10).fill(0);S.forEach((v,i)=>y[v]=x[i]);if(T.some(r=>r.reduce((s,v,j)=>s+v*y[j],0)<D))continue;V.set(D+':'+y.join(','),[D,y])}}
function perms(a){if(a.length===0)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[x,...p]))}
let PI=perms([0,1,2,3,4]).map(p=>E.map(([a,b])=>E.findIndex(([i,j])=>i===Math.min(p[a],p[b])&&j===Math.max(p[a],p[b])))),O=new Map();
for(let [D,y] of V.values()){let key=PI.map(p=>D+':'+p.map(i=>y[i]).join(',')).sort()[0];O.set(key,1+(O.get(key)||0))}
console.log({count,vertices:V.size,orbits:[...O].sort((a,b)=>a[0].localeCompare(b[0]))});if(count!==184755||V.size!==28||O.size!==4)throw Error('counts');
