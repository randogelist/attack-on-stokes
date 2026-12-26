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

// All six-mask signatures, then universal alternating-path closure on exterior.
const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
const masks=Array.from({length:31},(_,i)=>i+1).filter(x=>pop(x)%2===1);
const possible=[],cnt=new Int8Array(5);
function collect(a,start){if(a.length===6){if(cnt.every(v=>v===2))possible.push(a);return}for(let i=start;i<masks.length;i++){let x=masks[i];if(cnt.some((v,j)=>!!(x>>j&1)&&v===2))continue;for(let j=0;j<5;j++)if(x>>j&1)cnt[j]++;collect([...a,x],i);for(let j=0;j<5;j++)if(x>>j&1)cnt[j]--}}
collect([],0);
const good=new Set(target.sigs), rounds=[];
for(;;){let add=[];for(const a of possible){if(good.has(a.join(",")))continue;let safe=false;
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){let xor=a[i]^a[j];if(pop(xor)!==4)continue;let bit=xor&(-xor),other=xor^bit,oks=true;for(let b=1;b<32;b*=2){if(!(other&b))continue;let nxt=a.slice();nxt[i]^=bit|b;nxt[j]^=bit|b;nxt.sort((u,v)=>u-v);if(!good.has(nxt.join(","))){oks=false;break}}if(oks)safe=true}
 if(safe)add.push(a.join(","))}
 if(!add.length)break;rounds.push(add.length);for(let s of add)good.add(s)}
const final={possible:possible.length,rounds,good:good.size,pathBad:path.sigs.filter(s=>!good.has(s))};
console.log(JSON.stringify(final,null,2));
// Joint exterior obstruction calculus across all smaller cap assignments.
const bad=possible.filter(a=>!good.has(a.join(","))).map(a=>a.join(","));
const index=new Map(bad.map((s,i)=>[s,i]));
const hit=new Set();
for(const cap of [path,cycle]) for(const p of all){let bits=0;for(let s of cap.sigs){let i=index.get(permSig(s,p));if(i!==undefined)bits|=1<<i}hit.add(bits)}
const req=bad.map(s=>{let a=s.split(",").map(Number),lists=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){let xor=a[i]^a[j];if(pop(xor)!==4)continue;let bit=xor&(-xor),other=xor^bit,bits=0;for(let b=1;b<32;b*=2){if(!(other&b))continue;let nxt=a.slice();nxt[i]^=bit|b;nxt[j]^=bit|b;nxt.sort((u,v)=>u-v);let idx=index.get(nxt.join(","));if(idx!==undefined)bits|=1<<idx}lists.push(bits)}return lists});
let survivors=[];for(let z=0;z<1<<bad.length;z++){if([...hit].some(h=>!(h&z)))continue;let ok=true;for(let i=0;i<bad.length;i++)if(z>>i&1&&req[i].some(h=>!(h&z))){ok=false;break}if(ok)survivors.push(z)}
let min=Math.min(...survivors.map(pop));
console.log(JSON.stringify({remaining:bad.length,hitLists:hit.size,survivors:survivors.length,min,minCount:survivors.filter(z=>pop(z)===min).length},null,2));
