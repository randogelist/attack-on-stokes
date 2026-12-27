// R12 unique 35-vertex (3,9)-graph: maximal independent-set compatibility.
// Triangle-free candidate with degree4 requires four pairwise compatible sets.
const n=35,full=(1n<<35n)-1n,nb=Array.from({length:n},(_,i)=>[1,7,11,16,19,24,28,34].reduce((z,d)=>z|(1n<<BigInt((i+d)%n)),0n));
const count=Array(36).fill(0),mx=[],eight=[];function dfs(avail,mask,blocked,k){count[k]++;if(blocked===full)mx.push({mask,k});if(k===8)eight.push(mask);let a=avail;while(a){let b=a&-a;a-=b;let i=0,x=b;while(x>1n){x>>=1n;i++}dfs(a&~nb[i],mask|b,blocked|b|nb[i],k+1)}}
dfs(full,0n,0n,0);
const exp=[1,35,455,2905,10150,20265,22995,13760,3360];if(count.slice(0,9).join()!=exp.join()||count.slice(9).some(Boolean)||mx.length!==3365||eight.length!==3360)throw Error('independent enumeration');
const m=mx.length,W=Math.ceil(eight.length/32),D=new Uint32Array(m*W),G=new Uint32Array(m*Math.ceil(m/32)),V=Math.ceil(m/32);
for(let i=0;i<m;i++)for(let j=0;j<eight.length;j++)if((mx[i].mask&eight[j])===0n)D[i*W+(j>>5)]|=1<<(j&31);
let edge=0,overlap=0,loops=0;
for(let i=0;i<m;i++)for(let j=i;j<m;j++){let ok=true;for(let k=0;k<W;k++)if(D[i*W+k]&D[j*W+k]){ok=false;break}if(ok){if(i===j){loops++;continue}edge++;if(mx[i].mask&mx[j].mask)overlap++;G[i*V+(j>>5)]|=1<<(j&31);G[j*V+(i>>5)]|=1<<(i&31)}}
let tri=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(G[i*V+(j>>5)]&(1<<(j&31))){for(let k=0;k<V;k++){let x=G[i*V+k]&G[j*V+k];while(x){x&=x-1;tri++}}}
if(edge!==191100||loops!==0||overlap!==0||tri!==0)throw Error('unexpected compatibility');
console.log(JSON.stringify({counts:count.slice(0,9),max7:mx.filter(x=>x.k===7).length,max8:mx.filter(x=>x.k===8).length,edges:edge,overlap,loops,triangleIncidences:tri}));
