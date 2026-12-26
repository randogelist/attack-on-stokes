// Node replay. Initial generic signature enumerator adapted from randogelist/attack-on-stokes R07-54-six-pole-joint-replay.js.
// Output includes the unbalanced cases for comparison; only 3+3 is closed by this switch game.
// R07 #54 zero-coincidence C6 pole signature game; exact enumeration.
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

function acquire(side){
 const diff=(2*pop(side)-6)/3;
 const bal=x=>pop(x&side)-pop(x&(63^side))===diff;
 const bp=possible.filter(a=>a.every(bal)), domain=new Set(bp.map(a=>a.join(","))), good=new Set(target.sigs.filter(s=>domain.has(s))), direct=good.size, ranks=new Map([...good].map(s=>[s,0])), rules=new Map();
 let changes,rounds=[];
 do{changes=[];for(let a of bp){
  const key=a.join(",");if(good.has(key))continue;
  let safe=false;
  for(let i=0;i<6&&!safe;i++)for(let j=i+1;j<6&&!safe;j++){
   const m=a[i]^a[j];if(pop(m)<4)continue;
   const ps=pairs(m).filter(p=>p.every(b=>bal(a[i]^b)&&bal(a[j]^b)));
   if(ps.length===0)throw Error('no pairing');
   let replies=[];
   safe=ps.every(p=>p.some(b=>{
    let c=a.slice();c[i]^=b;c[j]^=b;c.sort((x,y)=>x-y);
    if(!good.has(c.join(",")))return false;
    replies.push([p,b,c]);return true;
   }));
   if(safe)rules.set(key,[i,j,replies]);
  }
  if(safe)changes.push(key);
 }if(changes.length){rounds.push(changes.length);for(let s of changes){good.add(s);ranks.set(s,rounds.length);}}}while(changes.length);
 for(const [key,[i,j,replies]] of rules){
  const a=key.split(",").map(Number),m=a[i]^a[j],ps=pairs(m).filter(p=>p.every(b=>bal(a[i]^b)&&bal(a[j]^b)));
  if(replies.length!==ps.length)throw Error('reply count');
  for(const p of ps){
   const rec=replies.find(([q])=>q.join(",")===p.join(","));
   if(!rec||!p.includes(rec[1]))throw Error('invalid path');
   const b=rec[1],c=a.slice();c[i]^=b;c[j]^=b;c.sort((x,y)=>x-y);
   if(rec[2].join(",")!==c.join(",")||!(ranks.get(c.join(","))<ranks.get(key)))throw Error('rank check failed');
  }
 }
 return {side,partSize:pop(side),domain:bp.length,direct,rounds,remaining:bp.length-good.size};
}
const result=[...Array(64).keys()].filter(s=>[0,3,6].includes(pop(s))).map(acquire);

function assertIndependentCycleSeed(){
 const E=Array.from({length:6},(_,i)=>(1<<i)|(1<<((i+1)%6))), part=[];
 for(let mask=0;mask<64;mask++){
  let used=0,ok=true;
  for(let i=0;i<6;i++)if(mask>>i&1){if(used&E[i]){ok=false;break;}used|=E[i];}
  if(ok)part.push([mask,63^used]);
 }
 const S=new Set, freqs=Array(6).fill(0);
 function sweep(from,chosen){
  if(chosen.length===6){if(freqs.every(x=>x===2))S.add(chosen.slice().sort((x,y)=>x-y).join(','));return;}
  for(let j=from;j<part.length;j++){
   const [mask,bd]=part[j];
   if(freqs.some((x,k)=>x===2&&(mask>>k&1)))continue;
   for(let k=0;k<6;k++)freqs[k]+=mask>>k&1;
   sweep(j,[...chosen,bd]);
   for(let k=0;k<6;k++)freqs[k]-=mask>>k&1;
  }
 }
 sweep(0,[]);
 if(part.length!==18||S.size!==92||S.size!==target.sigs.length||target.sigs.some(s=>!S.has(s)))throw Error('direct cycle seeds differ');
}
assertIndependentCycleSeed();
const expected={16:"20,44,53,34,2",25:"59,54,25,6",92:"71,6"};
for(const r of result)if(r.partSize===3&&(r.domain!==169||r.remaining!==0||r.rounds.join(',')!==expected[r.direct]))throw Error('balanced case not certified');

console.log(JSON.stringify(result,null,2));
