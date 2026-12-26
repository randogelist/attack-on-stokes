// Run: node qpoly-statement-regression.js
// Exact pre-Lean fidelity fixture for Liu arXiv:2611.35480 Definition 2.2.
'use strict';
const n=18, values=[5,2,-1,-4];
const M=f=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const A=M((v,w)=>{const a=Math.floor(v/6),b=v%6,c=Math.floor(w/6),d=w%6;return +((a===c&&Math.floor(b/3)!==Math.floor(d/3))||(b===d&&a!==c));});
const B=M((v,w)=>{const a=Math.floor(v/6),b=v%6,c=Math.floor(w/6),d=w%6;return 3*(+(a===c))-1+(Math.floor(b/3)===Math.floor(d/3)?6*(+(b===d))-2:0);});
const I=M((i,j)=>+(i===j));
const minusI=(X,t)=>M((i,j)=>X[i][j]-t*I[i][j]);
const mul=(X,Y)=>M((i,j)=>X[i].reduce((s,v,k)=>s+v*Y[k][j],0));
const zero=X=>X.every(row=>row.every(x=>x===0));
const eq=(X,Y)=>zero(M((i,j)=>X[i][j]-Y[i][j]));
const scale=(X,t)=>M((i,j)=>t*X[i][j]);
const hp=j=>M((v,w)=>B[v][w]**j);
const assert=b=>{if(!b)throw Error('assertion failed');};
const poly=js=>js.reduce((R,t)=>mul(R,minusI(A,t)),I);
assert(zero(poly(values)));
assert(eq(poly([5,-1,-4]),scale(B,-3)));
assert(eq(mul(B,B),scale(B,18)));
assert(eq(mul(A,B),scale(B,2)));
function rank101(X){
 const p=101,Y=X.map(row=>row.map(x=>((x%p)+p)%p)); let r=0;
 for(let j=0;j<Y[0].length&&r<Y.length;j++){
  let t=r;while(t<Y.length&&Y[t][j]===0)t++;
  if(t===Y.length)continue;
  [Y[r],Y[t]]=[Y[t],Y[r]];
  let k=1;while(k*Y[r][j]%p!==1)k++;
  for(let i=r+1;i<Y.length;i++){
   let c=Y[i][j]*k%p;
   for(let h=j;h<Y[i].length;h++)Y[i][h]=(Y[i][h]-c*Y[r][h]+p*p)%p;
  }r++;
 }
 return r;
}
const increments=[1,7,16,18], parsed=[];
for(let i=0;i<4;i++){
 let R=poly(values.slice(0,i+1)), powers=Array.from({length:i+1},(_,j)=>hp(j));
 assert(powers.every(P=>zero(mul(R,P))));
 const lower=rank101(M((x,y)=>0).map((_,x)=>powers.flatMap(P=>P[x])));
 const upper=n-rank101(R);
 assert(lower===upper&&lower===increments[i]);
 parsed.push([i,lower,upper]);
}
const rows=[1,3,6,7],weights=[-1,-3,3,1];
const functional=X=>rows.reduce((s,j,k)=>s+weights[k]*X[0][j],0);
const A2=mul(A,A),A3=mul(A2,A);
assert([I,A,A2,A3].every(X=>functional(X)===0));
assert(functional(hp(2))===24);
// Same-fiber check for both coordinate maps.
for(const [size,f] of [[3,j=>Math.floor(j/6)],[6,j=>j%6]]){
 const rowCounts=i=>Array.from({length:size},(_,c)=>A[i].reduce((s,v,j)=>s+v*(+(f(j)===c)),0));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(f(i)===f(j))assert(JSON.stringify(rowCounts(i))===JSON.stringify(rowCounts(j)));
}
const result={prefixRankBounds:parsed, closureObstruction:functional(hp(2)),factorPartitions:[3,6]};

console.log(JSON.stringify(result,null,2));
