// R12 #37: exact rational effective-resistance separator, no Lean runtime.
const rows='0110010011/1011001001/1101100100/0110110001/0011011010/1001101100/0100110110/0010011011/1000101101/1101000110'.split('/');
const n=rows.length,A=rows.map(s=>[...s].map(BigInt)),B=[0,1,3,4,5],C=[2,6,7,8,9];
function check(b,m){if(!b)throw Error(m)}
check(A.every((r,i)=>r.length===n&&r[i]===0n&&r.reduce((a,b)=>a+b,0n)===5n&&r.every((x,j)=>x===A[j][i])),'regular graph');
const M=A.map((r,i)=>r.map((v,j)=>BigInt(i===j?5:0)-v+1n));
function det(a){let b=a.map(r=>r.slice()),s=1n,d=1n;for(let k=0;k<b.length-1;k++){let j=k;while(j<b.length&&b[j][k]===0n)j++;if(j===b.length)return 0n;if(j!==k){[b[j],b[k]]=[b[k],b[j]];s=-s}let p=b[k][k];for(let i=k+1;i<b.length;i++){for(let j=k+1;j<b.length;j++){let v=b[i][j]*p-b[i][k]*b[k][j];check(v%d===0n,'nonexact Bareiss');b[i][j]=v/d}b[i][k]=0n}d=p}return s*b[b.length-1][b.length-1]}
const D=det(M),adj=M.map((_,i)=>M.map((_,j)=>BigInt((i+j)%2?-1:1)*det(M.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i)))));
check(D===35262500n,'determinant');
check(M.every((r,i)=>r.every((_,j)=>r.reduce((s,x,k)=>s+x*adj[k][j],0n)===(i===j?D:0n))),'adjugate');
const sum=(vs)=>vs.reduce((s,i)=>s+adj[i][i],0n);
check(sum(B)===sum(C),'diagonal sums');
const vals=(vs)=>vs.map(i=>vs.reduce((s,j)=>s+adj[i][i]+adj[j][j]-2n*adj[i][j],0n)).sort((a,b)=>a<b?-1:a>b?1:0).map(String);
const b=vals(B),c=vals(C);check(b.join()!=c.join(),'resistance separation');console.log(JSON.stringify({det:String(D),diagonalSum:String(sum(B)),B:b,C:c}));
