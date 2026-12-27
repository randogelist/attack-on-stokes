// Exact one-anomalous-edge exterior replay; the actual graph follows a winning cap.
// Node replay. Initial generic signature enumerator adapted from randogelist/attack-on-stokes R07-54-six-pole-joint-replay.js.
// Every placement of 2 or 5 sockets has a certified winning pair cap.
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


function caseRun(side){
 const diff=(2*pop(side)-4)/3, bal=(s,f)=>pop(s&side)-pop(s&(63^side))+2*f===diff;
 const bp=[];
 for(const a of possible)for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
   const x=a.map((m,k)=>m+64*Number(k===i||k===j)).sort((x,y)=>x-y);
   if(x.every(t=>bal(t&63,t>>6)))bp.push(x.join(','));
 }
 const domain=[...new Set(bp)], good=new Set(domain.filter(s=>target.sigs.includes(s.split(',').map(Number).map(x=>x&63).sort((x,y)=>x-y).join(',')))), direct=good.size, ranks=new Map([...good].map(s=>[s,0])), rules=new Map();
 function moves(u,v){
  const m=(u^v)&63,e=(u^v)>>6, f=u>>6,g=v>>6;
  const opts=[];
  for(const p of pairs(m))for(const ePath of e?p:[-2]){
   if(!p.every(b=>bal((u&63)^b,f^Number(b===ePath))&&bal((v&63)^b,g^Number(b===ePath))))continue;
   const opts1=p.map(b=>b|(b===ePath?64:0));
   opts.push(opts1);
  }
  return opts;
 }
 let changes,rounds=[];
 do{changes=[];for(const key of domain){
  if(good.has(key))continue; const a=key.split(',').map(Number);let safe=false;
  for(let i=0;i<6&&!safe;i++)for(let j=i+1;j<6&&!safe;j++){
   const ps=moves(a[i],a[j]);if(!ps.length)throw Error('no pairing');let replies=[];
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
  const a=key.split(",").map(Number),ps=moves(a[i],a[j]);
  if(replies.length!==ps.length)throw Error('reply count');
  for(const p of ps){
   const rec=replies.find(([q])=>q.join(",")===p.join(","));
   if(!rec||!p.includes(rec[1]))throw Error('invalid path');
   const b=rec[1],c=a.slice();c[i]^=b;c[j]^=b;c.sort((x,y)=>x-y);
   if(rec[2].join(",")!==c.join(",")||!(ranks.get(c.join(","))<ranks.get(key)))throw Error('rank check failed');
  }
 }
 const bad=domain.filter(s=>!good.has(s));
 const pc=pairs(63),tc=Array.from({length:64},(_,i)=>i).filter(x=>(x&1)&&pop(x)===3);
 const cap=(p,a)=>a.every(v=>p.every(c=>(v&c)===0||(v&c)===c));
 const triple=(p,a)=>a.every(v=>pop(v&p)===1&&pop(v&(63^p))===1);
 const arr=bad.map(s=>s.split(',').map(Number));
 return {side,partSize:pop(side),domain:domain.length,direct,rounds,remaining:arr.length,goodCap:pc.filter(p=>!arr.some(a=>cap(p,a))),goodTriple:tc.filter(p=>!arr.some(a=>triple(p,a))),bad:arr};
}
const result=[...Array(64).keys()].filter(s=>[2,5].includes(pop(s))).map(caseRun);

const cal=(i,j)=>Math.min((6+i-j)%6,(6+j-i)%6);
function verifyExpected(z){
 const B=[];for(let i=0;i<6;i++)if(z.side>>i&1)B.push(i);
 const good=(p)=>z.goodCap.some(q=>q.some(x=>x===p));
 const bit=(a,b)=>(1<<a)|(1<<b);
 if(z.partSize===5){
  const u=[0,1,2,3,4,5].find(i=>!(z.side>>i&1));
  if(z.domain!==425||z.direct!==48||z.rounds.join()!=[72,49,17,7].join()||z.remaining!==232||!good(bit(u,(u+3)%6)))throw Error('wrong 5-socket case');
  return;
 }
 const [a,b]=B,d=cal(a,b),ans=[[57,[55,12,5,2],391],[92,[92,176,116,44,2],0],[63,[98,44,45,24],248]][d-1];
 if(z.domain!==522||z.direct!==ans[0]||z.rounds.join()!=ans[1].join()||z.remaining!==ans[2]||(d!==2&&!good(bit(a,b))))throw Error('wrong 2-socket case');
}
result.forEach(verifyExpected);
// Each non-distance-two placement has the unique winning cap.
// Check each cap has three disjoint pairs covering all six sockets.
for(const z of result){
 const side=[];for(let i=0;i<6;i++)if(z.side>>i&1)side.push(i);
 const full=z.partSize===2&&cal(side[0],side[1])===2;
 if(z.goodCap.length!==(full?15:1))throw Error('wrong cap multiplicity');
 for(const cap of z.goodCap){if(cap.length!==3||cap.some(c=>pop(c)!==2)||(cap[0]|cap[1]|cap[2])!==63)throw Error('cap not partition');}
}

console.log(JSON.stringify(result.map(({bad,...r})=>r),null,2));
