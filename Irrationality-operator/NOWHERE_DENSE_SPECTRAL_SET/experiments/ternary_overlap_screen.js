// Exact overlap spectrum of the six-point common-spectrum ternary family.
// Enumerate anchored six-cliques in the zero-difference graph and translate.
const A=[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[2,2,2,2]];
const L=[[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const d=4,q=3,G=Array.from({length:81},(_,n)=>Array.from({length:d},(_,i)=>Math.floor(n/q**i)%q));
const key=a=>a.reduce((s,v,i)=>s+v*q**i,0);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
const diff=(x,y)=>key(x.map((v,i)=>(v-y[i]+q)%q));
const z=G.map(g=>{const c=[0,0,0];L.forEach(a=>c[dot(g,a)%3]++);return c.every(n=>n===2)});
const edge=(a,b)=>z[diff(G[a],G[b])];let anchored=[],nodes=0;
function dfs(S,T){
  nodes++;
  if(S.length===6){anchored.push(S);return}
  while(S.length+T.length>=6){
    let i=T.shift();dfs([...S,i],T.filter(j=>edge(i,j)));
  }
}
dfs([0],G.map((_,i)=>i).filter(i=>i>0&&edge(0,i)));
const family=new Map();
for(const S of anchored)for(const t of G){
  const T=S.map(i=>key(G[i].map((x,k)=>(x+t[k])%3))).sort((a,b)=>a-b);
  family.set(T.join(','),T);
}
const old=new Set(A.map(key)),h={};let min=Infinity,example=null;
for(const T of family.values()){
  // Verify forward spectral equations explicitly over integers.
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
    const c=[0,0,0],v=G[diff(L[i],L[j])];
    for(const a of T)c[dot(G[a],v)%3]++;
    if(!c.every(n=>n===2))throw Error('spectral check failed');
  }
  let k=6-T.filter(i=>old.has(i)).length;
  h[k]=(h[k]||0)+1;
  if(k&&k<min){min=k;example=T}
}
console.log(JSON.stringify({nodes,anchored:anchored.length,family:family.size,h,minimumDeletion:min,example:example.map(i=>G[i])}));
