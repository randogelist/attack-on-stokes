// Exact GGH-style integer correction on the minimizing ternary switch.
// Restriction: only sites in A union B are variable. The two common
// sites are fixed to one and one old noncommon site is fixed to zero.
// All 31 rows are integer equations: mass and two residue differences
// for each of the 15 unordered frequency pairs.
const A=[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[2,2,2,2]];
const B=[[0,0,0,0],[1,0,0,0],[1,2,0,0],[1,0,2,0],[2,1,1,1],[1,0,0,2]];
const L=[[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const key=a=>a.join(",");
const known=A.filter(a=>B.some(b=>key(a)===key(b)));
const off=A.find(a=>!B.some(b=>key(a)===key(b)));
const free=[...new Map([...A,...B].map(a=>[key(a),a])).values()]
  .filter(a=>!known.some(b=>key(a)===key(b))&&key(a)!==key(off));
let rows=[a=>1n],targets=[6n];
const d=(a,v)=>a.reduce((s,t,i)=>s+t*v[i],0)%3;
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
  const v=L[i].map((x,k)=>(x+3-L[j][k])%3);
  for(let r=0;r<2;r++){
    rows.push(a=>BigInt(+(d(a,v)===r)-+(d(a,v)===2)));targets.push(0n);
  }
}
const abs=x=>x<0n?-x:x;
let M=rows.map((row,i)=>[...free.map(row),targets[i]-known.reduce((s,a)=>s+row(a),0n)]);
const original=M.map(r=>r.slice());let perm=free.map((_,i)=>i),pv=[];
// Nonzero fraction-free row operations preserve the exact equations.
for(let k=0;k<free.length;k++){
  let p;
  for(let i=k;i<M.length;i++)for(let j=k;j<free.length;j++)
    if(M[i][j]!==0n&&(!p||abs(M[i][j])<p[2]))p=[i,j,abs(M[i][j])];
  if(!p)break;
  const [i,j]=p;[M[k],M[i]]=[M[i],M[k]];
  for(let t of M)[t[k],t[j]]=[t[j],t[k]];
  [perm[k],perm[j]]=[perm[j],perm[k]];
  let u=M[k][k];pv.push(u);
  for(let r=k+1;r<M.length;r++){
    let q=M[r][k];if(q===0n)continue;
    for(let c=k;c<=free.length;c++)M[r][c]=u*M[r][c]-q*M[k][c];
  }
}
const n=free.length,rank=pv.length,good=[];
if(rank!==n)throw Error('rank deficiency');
const normalized=[];
for(let i=0;i<n;i++){
  const p=M[i][i];if(M[i].some(v=>v%p!==0n))throw Error('nonintegral row normalization');
  normalized.push(M[i].map(v=>v/p));
}
const x=Array(n).fill(0n);
for(let i=n-1;i>=0;i--){
  x[i]=normalized[i][n]-normalized[i].slice(i+1,n).reduce((s,c,k)=>s+c*x[i+1+k],0n);
  if(x[i]!==0n&&x[i]!==1n)throw Error('Boolean failure');
}
const orig=Array(n);perm.forEach((v,i)=>orig[v]=x[i]);
if(!original.every(row=>row.slice(0,n).reduce((s,a,i)=>s+a*orig[i],0n)===row[n]))
  throw Error('uneliminated row failure');
console.log(JSON.stringify({free,known,off,pivots:pv,rank,perm,solution:orig,normalized,
  actualCarrier:[...known,...free.filter((_,i)=>orig[i]===1n)]},
  (_,v)=>typeof v==="bigint"?String(v):v));
