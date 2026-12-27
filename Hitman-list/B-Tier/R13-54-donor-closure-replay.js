// R12 #54 zero-coincidence C6: extend donor constraints to 6-vertex triangle/square unicyclic donors.
function sig(n,E,B){
 let ms=[];
 for(let m=0;m<1<<B.length;m++){
  let u=0,ok=true;for(let j=0;j<B.length;j++)if(m>>j&1){let bit=1<<B[j];if(u&bit){ok=false;break}u|=bit}
  if(!ok)continue;function go(u,e){if(u===(1<<n)-1){ms.push({m,e});return}
   let v=0;while(u>>v&1)v++;E.forEach(([a,b],j)=>{if(v!==a&&v!==b)return;let w=v===a?b:a;if(!(u>>w&1))go(u|(1<<v)|(1<<w),e|(1<<j))})
  }go(u,0)
 }
 let c=new Uint8Array(E.length+B.length),out=new Set(),sel=[];
 function dfs(start){if(sel.length===6){if(c.every(x=>x===2))out.add(sel.map(i=>ms[i].m).sort((a,b)=>a-b).join(","));return}
  for(let i=start;i<ms.length;i++){let b=ms[i].e|(ms[i].m<<E.length);if(c.some((v,j)=>v===2&&!!(b>>j&1)))continue;
   for(let j=0;j<c.length;j++)if(b>>j&1)c[j]++;sel.push(i);dfs(i);sel.pop();for(let j=0;j<c.length;j++)if(b>>j&1)c[j]--
  }
 }dfs(0);return {individual:ms.length,sigs:[...out]}
}
function pop(x){let n=0;for(;x;x&=x-1)n++;return n}
function pairs(m){if(!m)return [[]];let b=m&-m,r=m^b,out=[];for(let c=1;c<64;c<<=1)if(r&c)for(let t of pairs(r^c))out.push([b|c,...t]);return out}
const target=sig(6,[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0]],[0,1,2,3,4,5]);
const masks=Array.from({length:64},(_,i)=>i).filter(x=>pop(x)%2===0);
let possible=[],cnt=new Uint8Array(6);
function collect(a,start){if(a.length===6){if(cnt.every(v=>v===2))possible.push(a);return}
 for(let i=start;i<masks.length;i++){let x=masks[i];if(cnt.some((v,j)=>!!(x>>j&1)&&v===2))continue;for(let j=0;j<6;j++)if(x>>j&1)cnt[j]++;collect([...a,x],i);for(let j=0;j<6;j++)if(x>>j&1)cnt[j]--}}
collect([],0);
const good=new Set(target.sigs), rounds=[];
let changes;
do{changes=[];for(let a of possible){if(good.has(a.join(",")))continue;let safe=false;
 for(let i=0;i<6&&!safe;i++)for(let j=i+1;j<6&&!safe;j++){let m=a[i]^a[j];if(pop(m)<4)continue;safe=pairs(m).every(ps=>ps.some(v=>{let b=a.slice();b[i]^=v;b[j]^=v;return good.has(b.sort((x,y)=>x-y).join(","))}))}
 if(safe)changes.push(a.join(","))
}if(changes.length){rounds.push(changes.length);for(let s of changes)good.add(s)}}while(changes.length);
let bad=possible.filter(a=>!good.has(a.join(","))),pc=pairs(63),tc=Array.from({length:64},(_,i)=>i).filter(x=>(x&1)&&pop(x)===3);
let cover=[];
for(let a of bad){let mask=0;pc.forEach((p,j)=>{if(a.every(v=>p.every(c=>(v&c)===0||(v&c)===c)))mask|=1<<j});
 tc.forEach((p,j)=>{if(a.every(v=>pop(v&p)===1&&pop(v&(63^p))===1))mask|=1<<(15+j)});if(mask)cover.push(mask)}
let uniq=[...new Set(cover)],und=uniq.filter(x=>!uniq.some(y=>y!==x&&(x&y)===x));
const full=(1<<25)-1,opts=Array.from({length:25},(_,j)=>und.filter(x=>x&(1<<j)));
let fail=new Set;
function solve(rem,k){if(!rem)return true;if(k===0)return false;const key=rem+","+k;if(fail.has(key))return false;
 let best=0;for(let x of und)best=Math.max(best,pop(x&rem));if(best*k<pop(rem)){fail.add(key);return false}
 let cand=null;for(let j=0;j<25;j++)if(rem&(1<<j)){if(cand===null||opts[j].length<cand.length)cand=opts[j]}
 for(let x of cand.sort((a,b)=>pop(b&rem)-pop(a&rem)))if(solve(rem&~x,k-1))return true;
 fail.add(key);return false
}
let minimum=0;while(!solve(full,minimum))minimum++;
console.log({possible:possible.length,target:target.individual,targetSig:target.sigs.length,rounds,good:good.size,bad:bad.length,pairCaps:pc.length,tripleCaps:tc.length,distinctCoverage:uniq.length,undominated:und.length,minimum});
if(possible.length!==701||target.individual!==18||target.sigs.length!==92||good.size!==140||uniq.length!==87||und.length!==20||minimum!==10)throw Error("unexpected result");

function permutations(a){if(a.length===6)return [a];let out=[];for(let i=0;i<6;i++)if(!a.includes(i))out.push(...permutations([...a,i]));return out}
const perms=permutations([]),badIndex=new Map(bad.map((a,i)=>[a.join(","),i])),hitMap=new Map;
function addList(is){is=[...new Set(is)].sort((a,b)=>a-b);if(!is.length)throw Error("all-good donor");hitMap.set(is.join(","),is)}
for(let p of pc)addList(bad.flatMap((a,i)=>a.every(v=>p.every(c=>(v&c)===0||(v&c)===c))?[i]:[]));
for(let p of tc)addList(bad.flatMap((a,i)=>a.every(v=>pop(v&p)===1&&pop(v&(63^p))===1)?[i]:[]));
// Mixed cap: fixed co-occurring pair plus 2 vertices each 2 dangling legs.
for(let pair=1;pair<64;pair++)if(pop(pair)===2){let r=63^pair;for(let x=1;x<64;x++)if((x&r)===x&&pop(x)===2&&(x&(r&-r))){let y=r^x;
 addList(bad.flatMap((a,i)=>a.every(v=>((v&pair)===0||(v&pair)===pair)&&pop(v&x)===pop(v&y)&&pop(v&x)<=1)?[i]:[]))
}}
const path=sig(4,[[0,1],[1,2],[2,3]],[0,0,1,2,3,3]),star=sig(4,[[0,1],[0,2],[0,3]],[1,1,2,2,3,3]);
for(let donor of [path,star])for(let p of perms){let is=[];for(let t of donor.sigs){let s=t.split(",").map(Number).map(m=>p.reduce((v,j,i)=>v|((m>>i&1)<<j),0)).sort((a,b)=>a-b).join(","),idx=badIndex.get(s);if(idx!==undefined)is.push(idx)}addList(is)}
const allEdges=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)allEdges.push([i,j]);let edgeId=Array.from({length:6},()=>Array(6).fill(-1));allEdges.forEach(([i,j],k)=>edgeId[i][j]=edgeId[j][i]=k);
function classify(E){let adj=Array.from({length:6},()=>[]);for(let [u,v] of E){adj[u].push(v);adj[v].push(u)}if(adj.some(a=>a.length>3||!a.length))return;let seen=new Set([0]),stack=[0];while(stack.length){let u=stack.pop();for(let v of adj[u])if(!seen.has(v)){seen.add(v);stack.push(v)}}if(seen.size!==6)return;
let d=adj.map(a=>a.length),q=[];for(let i=0;i<6;i++)if(d[i]===1)q.push(i);let removed=0;while(q.length){let u=q.pop();if(!d[u])continue;d[u]=0;removed++;for(let v of adj[u])if(d[v]&&--d[v]===1)q.push(v)}let cyc=6-removed;if(cyc!==3&&cyc!==4)return;
let code=1<<15;for(let p of perms){let m=0;for(let [u,v] of E)m|=1<<edgeId[p[u]][p[v]];code=Math.min(code,m)}return code}
let donors=new Map();function enumerate(i,E){if(E.length===6){let c=classify(E);if(c!==undefined&&!donors.has(c))donors.set(c,E.slice());return}if(allEdges.length-i<6-E.length)return;for(let j=i;j<allEdges.length;j++)enumerate(j+1,[...E,allEdges[j]])}
enumerate(0,[]);if(donors.size!==7)throw Error('donor count '+donors.size);
let result=[];for(let [code,E] of donors){let d=Array(6).fill(3);for(let [u,v] of E){d[u]--;d[v]--}let B=[];d.forEach((v,i)=>{for(let j=0;j<v;j++)B.push(i)});if(B.length!==6)throw Error('stubs');let donor=sig(6,E,B),minBad=1e9;
for(let p of perms){let is=[];for(let t of donor.sigs){let s=t.split(",").map(Number).map(m=>p.reduce((v,j,i)=>v|((m>>i&1)<<j),0)).sort((a,b)=>a-b).join(","),idx=badIndex.get(s);if(idx!==undefined)is.push(idx)}minBad=Math.min(minBad,new Set(is).size);addList(is)}result.push({code,individual:donor.individual,sigs:donor.sigs.length,minBad})}

// R12 enumerate loopless 6-vertex/6-edge multigraphs with all components
// attached via >=2 stubs and every internal bridge having stubs on both sides.
// A short cycle or parallel edges ensures same-order donor is not minimal.
const multi=new Map(),p3=Array.from({length:15},(_,j)=>3**j);
const maps=perms.map(p=>allEdges.map(([u,v])=>p3[edgeId[p[u]][p[v]]]));
function multiClass(E){
 const d=Array(6).fill(0),ad=Array.from({length:6},()=>[]),mu=Array(15).fill(0);
 E.forEach(([u,v],i)=>{d[u]++;d[v]++;ad[u].push([v,i]);ad[v].push([u,i]);mu[edgeId[u][v]]++});
 if(d.some(x=>x>3)||mu.some(x=>x>2))return;
 let short=mu.some(x=>x===2);
 if(!short)for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)if(mu[edgeId[a][b]]&&mu[edgeId[b][c]]&&mu[edgeId[c][a]])short=true;
 if(!short)for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)for(let e=0;e<6;e++)if(new Set([a,b,c,e]).size===4&&mu[edgeId[a][b]]&&mu[edgeId[b][c]]&&mu[edgeId[c][e]]&&mu[edgeId[e][a]])short=true;
 if(!short)return;
 function reach(v,skip){let seen=new Set([v]),s=[v];while(s.length){let i=s.pop();for(let [j,k] of ad[i])if(k!==skip&&!seen.has(j)){seen.add(j);s.push(j)}}return seen}
 const stubs=S=>[...S].reduce((u,v)=>u+3-d[v],0);
 let seen=new Set();for(let v=0;v<6;v++)if(!seen.has(v)){let C=reach(v,-1);if(stubs(C)<2)return;for(let i of C)seen.add(i)}
 for(let i=0;i<6;i++){let [u,v]=E[i],C=reach(u,i);if(!C.has(v)&&(stubs(C)===0||stubs(reach(v,i))===0))return}
 let code=Infinity;for(let map of maps){let val=0;for(let [u,v] of E)val+=map[edgeId[u][v]];if(val<code)code=val}
 return code
}
function enumMulti(i,E,d){if(E.length===6){let code=multiClass(E);if(code!==undefined&&!multi.has(code))multi.set(code,E.slice());return}
 for(let k=i;k<15;k++){let [u,v]=allEdges[k];if(d[u]===3||d[v]===3)continue;d[u]++;d[v]++;enumMulti(k,[...E,allEdges[k]],d);d[u]--;d[v]--}
}
enumMulti(0,[],Array(6).fill(0));
let additional=[];let before=hitMap.size,simple=0;
for(let [code,E] of multi){if(new Set(E.map(x=>x.join(','))).size===6)simple++;
 let d=Array(6).fill(3);for(let [u,v] of E){d[u]--;d[v]--}let B=[];d.forEach((v,i)=>{for(let j=0;j<v;j++)B.push(i)});if(B.length!==6)throw Error('stubs');
 let donor=sig(6,E,B),minBad=1e9,old=hitMap.size;
 for(let p of perms){let is=[];for(let t of donor.sigs){let s=t.split(',').map(Number).map(m=>p.reduce((v,j,i)=>v|((m>>i&1)<<j),0)).sort((a,b)=>a-b).join(','),idx=badIndex.get(s);if(idx!==undefined)is.push(idx)}minBad=Math.min(minBad,new Set(is).size);addList(is)}
 if(hitMap.size!==old)additional.push({E,B,individual:donor.individual,sigs:donor.sigs.length,minBad,newLists:hitMap.size-old})
}
console.log({classes:multi.size,simple,added:hitMap.size-before,additional});
if(multi.size!==32||simple!==12||hitMap.size-before!==45)throw Error('unexpected multigraph donor counts');

const lists=[...hitMap.values()],weights=bad.map(()=>0n);
lists.forEach((xs,j)=>xs.forEach(i=>weights[i]|=1n<<BigInt(j)));
let wuniq=[...new Set(weights.filter(x=>x))],wund=wuniq.filter(x=>!wuniq.some(y=>y!==x&&(x&y)===x));
function bpop(x){let n=0;while(x){x&=x-1n;n++}return n}
let wopts=lists.map((_,j)=>wund.filter(x=>x&(1n<<BigInt(j)))),wfull=(1n<<BigInt(lists.length))-1n,wfail=new Set;
function wsolve(rem,k){if(!rem)return true;if(k===0)return false;const key=rem+","+k;if(wfail.has(key))return false;
 let best=0;for(let x of wund)best=Math.max(best,bpop(x&rem));if(best*k<bpop(rem)){wfail.add(key);return false}
 let cand=null;for(let j=0;j<lists.length;j++)if(rem&(1n<<BigInt(j))){if(cand===null||wopts[j].length<cand.length)cand=wopts[j]}
 for(let x of cand.sort((a,b)=>bpop(b&rem)-bpop(a&rem)))if(wsolve(rem&~x,k-1))return true;
 wfail.add(key);return false
}
let wmin=0;while(!wsolve(wfull,wmin))wmin++;
console.log({path: path.sigs.length,star:star.sigs.length,hitLists:lists.length,coverageMasks:wuniq.length,undominatedMasks:wund.length,minimum:wmin});
if(lists.length!==535||wuniq.length!==528||wund.length!==42||wmin!==11)throw Error("unexpected extended cover result");

// R13: enforce entire exterior two-color swap pairing closure and donor hit constraints.
{const req=bad.map(()=>[]),forced=bad.map((a,i)=>new Set([i]));for(let i=0;i<bad.length;i++){let a=bad[i];for(let j=0;j<6;j++)for(let k=j+1;k<6;k++){let x=a[j]^a[k];if(pop(x)<4)continue;let opts=[];for(let ps of pairs(x)){let ss=new Set([i]),ok=true;for(let v of ps){let b=a.slice();b[j]^=v;b[k]^=v;let z=badIndex.get(b.sort((x,y)=>x-y).join(','));if(z===undefined){ok=false;break;}ss.add(z)}if(ok)opts.push(ss)}if(!opts.length)throw Error('none');req[i].push(opts);for(let z of opts[0])if(opts.every(o=>o.has(z)))forced[i].add(z)}}let more=true;while(more){more=false;for(let i=0;i<bad.length;i++)for(let x of [...forced[i]])for(let y of forced[x])if(!forced[i].has(y)){forced[i].add(y);more=true}}let n=bad.length,m=lists.length,B=Array.from({length:n},(_,i)=>1n<<BigInt(i));let ix=new Map(B.map((b,i)=>[b,i]));let fm=forced.map(a=>[...a].reduce((x,i)=>x|B[i],0n)),opc=req.map(rr=>rr.map(o=>[...new Set(o.map(a=>[...a].reduce((x,i)=>x|fm[i],0n)))]));let listMasks=lists.map(l=>[...new Set(l.map(i=>fm[i]))]);let cov=B.map(()=>0n);lists.forEach((ls,j)=>ls.forEach(i=>cov[i]|=1n<<BigInt(j)));let full=(1n<<BigInt(m))-1n;function bp(x){let c=0;while(x){x&=x-1n;c++}return c}let nodes=0,fail,cap,answer;function dfs(S,C,size){nodes++;if(size>cap)return false;if(fail.has(S))return false;let cand=null,rem=full^C,room=cap-size;for(let j=0;j<m;j++)if(rem>>BigInt(j)&1n){let opts=listMasks[j].map(x=>x&~S).filter(x=>bp(x)<=room);if(!opts.length){fail.add(S);return false}if(cand===null||opts.length<cand.length)cand=opts;if(cand.length===1)break}if(cand===null||cand.length>1){for(let x=S;x;){let b=x&-x;x^=b;let i=ix.get(b);for(let opts of opc[i]){if(opts.some(y=>(y&~S)===0n))continue;let oo=opts.map(y=>y&~S).filter(y=>bp(y)<=room);if(!oo.length){fail.add(S);return false}if(cand===null||oo.length<cand.length)cand=oo;if(cand.length===1)break}if(cand?.length===1)break}}if(cand===null){answer=S;return true}let v=[...new Set(cand)].map(x=>{let cc=0n;for(let y=x;y;){let b=y&-y;y^=b;cc|=cov[ix.get(b)]}return {x,cc,c:bp(x),g:bp(cc&rem)}});v.sort((a,b)=>a.c-b.c||b.g-a.g);for(let {x,cc,c} of v)if(dfs(S|x,C|cc,size+c))return true;fail.add(S);return false}for(cap=35;cap<=35;cap++){nodes=0;fail=new Set;let ok=dfs(0n,0n,0);console.log({cap,ok,nodes,fail:fail.size,ans:ok?bad.filter((a,i)=>answer&B[i]):undefined});if(ok)throw Error("unexpected <=35");}}
