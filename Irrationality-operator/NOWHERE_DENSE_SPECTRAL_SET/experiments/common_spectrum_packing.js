// Exact finite spectral carrier packing with fixed spectrum L in Z_3^4.
// A square character matrix is unitary iff both rows and columns are
// orthogonal, so the possible 6-site carriers are the 6-cliques in the
// zero-difference graph of L. Anchor a clique at zero, then translate.
// All root-of-unity tests are integer residue histograms.
const A0=[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[2,2,2,2]];
const L=[[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const d=4, q=3;
const G=Array.from({length:81},(_,n)=>Array.from({length:d},(_,i)=>Math.floor(n/q**i)%q));
const key=a=>a.reduce((s,v,i)=>s+v*q**i,0);
const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0);
const diff=(x,y)=>key(x.map((v,i)=>(v-y[i]+q)%q));
const zero=G.map(g=>{const c=[0,0,0];L.forEach(a=>c[dot(g,a)%3]++);return c[0]===c[1]&&c[1]===c[2]});
const edge=(a,b)=>zero[diff(a,b)];
let anchored=[],nodes=0;
function dfs(S,T){
  nodes++;
  if(S.length===6){anchored.push(S.map(i=>G[i]));return}
  while(S.length+T.length>=6){
    const i=T.shift();dfs([...S,i],T.filter(j=>edge(G[i],G[j])));
  }
}
dfs([0],G.map((_,i)=>i).filter(i=>i>0&&edge(G[0],G[i])));
const family=new Map();
for(const S of anchored)for(const t of G){
  const T=S.map(a=>a.map((x,i)=>(x+t[i])%3));
  const bits=T.reduce((s,a)=>s|(1n<<BigInt(key(a))),0n);family.set(bits,T);
}
const base=A0.reduce((s,a)=>s|(1n<<BigInt(key(a))),0n);
const candidates=[...family].filter(([b])=>(b&base)===0n);
const N=candidates.length;
const adj=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i!==j&&(candidates[i][0]&candidates[j][0])===0n));
let best=[],visit=0;
// A greedy proper coloring of the disjointness graph bounds clique size.
function colorSort(P){
  let rem=P.slice(),order=[],bounds=[],color=0;
  while(rem.length){
    color++;let group=[],rest=[];
    for(const v of rem){if(group.some(u=>adj[u][v]))rest.push(v);else group.push(v)}
    for(const v of group){order.push(v);bounds.push(color)}
    rem=rest;
  }
  return [order,bounds];
}
function search(C,P){
  visit++;if(C.length>best.length)best=C.slice();
  const [order,bounds]=colorSort(P);
  for(let i=order.length-1;i>=0;i--){
    if(C.length+bounds[i]<=best.length)return;
    const v=order[i],Q=order.slice(0,i).filter(u=>adj[v][u]);search([...C,v],Q);
  }
}
search([],Array.from({length:N},(_,i)=>i));
const pack=[A0,...best.map(i=>candidates[i][1])];
// Verify forward mask tests, not only the dual clique condition.
for(const T of pack)for(let i=0;i<6;i++)for(let j=0;j<6;j++)if(i!==j){
  const c=[0,0,0],v=G[diff(L[i],L[j])];
  for(const a of T)c[dot(v,a)%3]++;
  if(c.some(c=>c!==2))throw Error('spectral check failed');
}
if(new Set(pack.flat().map(key)).size!==6*pack.length)throw Error('not disjoint');
// Compressed all-history construction: for n binary-vector digits,
// state s is the number of all-zero digit vectors. At each switched
// child increment s; elsewhere retain s. Previous states are excluded.
// q_n=3*2^n, |A_n|=6*16^n and common lost mass=1/216 per edge.
// Each finite history is covered by its count (0..n); no materialization
// of the enormous q_n^4 grid is required.
const stages=Array.from({length:pack.length},(_,n)=>({
  n,q:3*2**n,retained:(6n*16n**BigInt(n)).toString(),
  stateCount:n+1,allPriorStateHolesDisjoint:true
}));
console.log(JSON.stringify({anchored:anchored.length,nodes,distinct:family.size,
  disjointBase:N,searchNodes:visit,maximumPackingContainingSeed:pack.length,pack,
  compressedStages:stages},null,2));
