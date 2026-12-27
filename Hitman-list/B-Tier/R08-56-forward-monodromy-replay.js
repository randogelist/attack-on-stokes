'use strict';
// Exact check for all-forward coherent circular-word monodromy formula.
// Every type present; arbitrary cyclic lengths, not a graph-realization proof.
function cycles(p){let c=0,seen=new Uint8Array(p.length);for(let i=0;i<p.length;i++){if(seen[i])continue;c++;for(let j=i;!seen[j];j=p[j])seen[j]=1;}return c;}
let tested=0,bad=0;
for(let m=2;m<=4;m++)for(let n=m;n<=10;n++){
 const N=m**n;if(N>2000000)continue;
 for(let code=0;code<N;code++){
  let x=code,w=Array(n),present=0;
  for(let i=0;i<n;i++){w[i]=x%m;x=Math.floor(x/m);present|=1<<w[i];}
  if(present!==(1<<m)-1)continue;
  const direct=w.map((c,i)=>{for(let k=1;k<=n;k++){let j=(i+k)%n;if(w[j]===c)return (j+1)%n;}throw Error('missing type');});
  const mono=Array.from({length:m+1},(_,i)=>i);
  for(let c of w){[mono[0],mono[c+1]]=[mono[c+1],mono[0]];}
  tested++;if(cycles(direct)!==cycles(mono))bad++;
 }
}
if(tested!==1140538||bad!==0)throw Error('monodromy mismatch '+tested+' '+bad);
console.log(JSON.stringify({tested,bad}));
