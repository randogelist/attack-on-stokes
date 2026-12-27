'use strict';
// Exact check for all-reverse coherent circular-word monodromy formula.
function cycles(p){let c=0,seen=new Uint8Array(p.length);for(let i=0;i<p.length;i++){if(seen[i])continue;c++;for(let j=i;!seen[j];j=p[j])seen[j]=1;}return c;}
let tested=0,bad=0;
for(let m=2;m<=4;m++)for(let n=m;n<=10;n++){
 const N=m**n;if(N>2000000)continue;
 for(let code=0;code<N;code++){
  let x=code,w=Array(n),present=0;
  for(let i=0;i<n;i++){w[i]=x%m;x=Math.floor(x/m);present|=1<<w[i];}
  if(present!==(1<<m)-1)continue;
  const direct=w.map((c,i)=>{for(let k=1;k<=n;k++){let j=(i-k+n)%n;if(w[j]===c)return (j+1)%n;}throw Error('missing type');});
  const mono=Array.from({length:m},(_,i)=>i);
  let L=0;
  for(let i=0;i<n;i++){let p=w[(i+n-1)%n],q=w[i];if(p===q)L++;else [mono[p],mono[q]]=[mono[q],mono[p]];}
  tested++;if(cycles(direct)!==L+cycles(mono)-1)bad++;
 }
}
if(tested!==1140538||bad!==0)throw Error('monodromy mismatch '+tested+' '+bad);
console.log(JSON.stringify({tested,bad}));
