// R06 #54 exact matching-boundary signature replay; Node.js, no dependencies.
function sig(n,edges,boundary){
 let ms=[]; for(let mask=0;mask<1<<boundary.length;mask++){let used=0,ok=true;for(let i=0;i<boundary.length;i++)if(mask>>i&1){let bit=1<<boundary[i];if(used&bit){ok=false;break}used|=bit;}if(!ok)continue;const go=(u,e)=>{if(u===(1<<n)-1){ms.push({mask,e});return;}let v=0;while(u>>v&1)v++;for(let j=0;j<edges.length;j++){let [a,b]=edges[j];if(a!==v&&b!==v)continue;let w=a===v?b:a;if(!(u>>w&1))go(u|(1<<v)|(1<<w),e|(1<<j))}};go(used,0)}
 let counts=new Int8Array(edges.length+boundary.length),out=new Set(),sel=[];function dfs(start){if(sel.length===6){if(counts.every(x=>x===2))out.add(sel.map(i=>ms[i].mask).sort((a,b)=>a-b).join(","));return}for(let i=start;i<ms.length;i++){let {mask,e}=ms[i],v=e|(mask<<edges.length);let ok=true;for(let j=0;j<counts.length;j++)if(v>>j&1&&counts[j]>=2){ok=false;break}if(!ok)continue;for(let j=0;j<counts.length;j++)if(v>>j&1)counts[j]++;sel.push(i);dfs(i);sel.pop();for(let j=0;j<counts.length;j++)if(v>>j&1)counts[j]--}}
 dfs(0);return {individual:ms.length,sigs:[...out].sort()}
}
const target=sig(7,[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0],[6,0],[6,3]],[1,2,4,5,6]);
const path=sig(3,[[0,1],[1,2]],[0,0,1,2,2]);
const cycle=sig(5,[[0,1],[1,2],[2,3],[3,4],[4,0]],[0,1,2,3,4]);
function permSig(s,p){return s.split(",").map(x=>{let y=0;for(let i=0;i<5;i++)if(+x>>i&1)y|=1<<p[i];return y}).sort((a,b)=>a-b).join(",")}
const st=new Set(target.sigs);let test=(s,p)=>s.sigs.map(x=>permSig(x,p)).filter(x=>!st.has(x));let all=[];
function perms(a){if(a.length===5){all.push(a);return}for(let i=0;i<5;i++)if(!a.includes(i))perms([...a,i])}perms([]);
const result={target:target.individual,ts:target.sigs.length,path:path.individual,ps:path.sigs.length,cycle:cycle.individual,cs:cycle.sigs.length,pathbad:test(path,[0,3,1,2,4]),cyclebad:test(cycle,[0,1,3,4,2]),minPath:Math.min(...all.map(p=>test(path,p).length)),minCycle:Math.min(...all.map(p=>test(cycle,p).length))};
console.log(JSON.stringify(result,null,2));
