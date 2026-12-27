'use strict';
// R9 #54 all additional two-defect boundary types; exact rank replay.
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
// Two anomalous edges: typ=2 both in A; typ=1 one in each side.
// Each defect flag used twice; a path/cycle may carry a subset
// of xor flags. Any cycle carries an even number of anomalous edges.
function caseRun2(side,typ){
 const diff=(2*pop(side)+4*typ-10)/3;
 const bal=(s,f)=>pop(s&side)-pop(s&(63^side))+2*Number(f&1)-2*(typ===1?1:-1)*Number((f>>1)&1)===diff;
 const bp=[];
 for(const a of possible)for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=0;k<6;k++)for(let l=k+1;l<6;l++){
  const x=a.map((m,t)=>m+64*Number(t===i||t===j)+128*Number(t===k||t===l)).sort((a,b)=>a-b);
  if(x.every(t=>bal(t&63,t>>6)))bp.push(x.join(','));
 }
 const domain=[...new Set(bp)],good=new Set(domain.filter(s=>target.sigs.includes(s.split(',').map(Number).map(x=>x&63).sort((a,b)=>a-b).join(',')))),direct=good.size,ranks=new Map([...good].map(s=>[s,0]));
 const cache=new Map();
 function moves(u,v){
  let key=u*256+v;if(cache.has(key))return cache.get(key);
  const m=(u^v)&63,e=(u^v)>>6,f=u>>6,g=v>>6;const opts=[];
  for(const p of pairs(m)){
   let N=p.length;
   function rec(i,remain,row){
    if(i===N){
     if(remain===0)opts.push(row);
     else if(remain===3&&bal(u&63,f^3)&&bal(v&63,g^3))opts.push([...row,192]);
     return;
    }
    for(let b=remain;;b=(b-1)&remain){
     if(bal((u&63)^p[i],f^b)&&bal((v&63)^p[i],g^b))rec(i+1,remain^b,[...row,p[i]|(b<<6)]);
     if(!b)break;
    }
   }rec(0,e,[]);
  }
  cache.set(key,opts);return opts;
 }
 let changes,rounds=[],rules=new Map();
 do{
  changes=[];
  for(const key of domain){
   if(good.has(key))continue;const a=key.split(',').map(Number);let safe=false;
   for(let i=0;i<6&&!safe;i++)for(let j=i+1;j<6&&!safe;j++){
    const ps=moves(a[i],a[j]);if(!ps.length)throw Error('no pairing '+key);
    safe=ps.every(p=>p.some(b=>{
     let c=a.slice();c[i]^=b;c[j]^=b;c.sort((x,y)=>x-y);return good.has(c.join(','));
    }));
    if(safe)rules.set(key,[i,j]);
   }
   if(safe)changes.push(key);
  }
  if(changes.length){rounds.push(changes.length);for(let s of changes){good.add(s);ranks.set(s,rounds.length);}}
 }while(changes.length);
 // Independently verify every recorded move rank, all possible pairings.
 for(let [key,[i,j]] of rules){
  const a=key.split(',').map(Number);
  if(!moves(a[i],a[j]).every(p=>p.some(b=>{
   const c=a.slice();c[i]^=b;c[j]^=b;c.sort((x,y)=>x-y);
   return ranks.has(c.join(','))&&ranks.get(c.join(','))<ranks.get(key);
  })))throw Error('rank replay failed');
 }
 const bad=domain.filter(s=>!good.has(s));
 const pc=pairs(63),tc=Array.from({length:64},(_,i)=>i).filter(x=>(x&1)&&pop(x)===3);
 const cap=(p,a)=>a.every(v=>p.every(c=>(v&c)===0||(v&c)===c));
 const triple=(p,a)=>a.every(v=>pop(v&p)===1&&pop(v&(63^p))===1);
 const arr=bad.map(s=>s.split(',').map(Number));
 return {side,typ,domain:domain.length,direct,rounds,remaining:arr.length,
 goodCap:pc.filter(p=>!arr.some(a=>cap(p,a))),goodTriple:tc.filter(p=>!arr.some(a=>triple(p,a)))};
}
const output=[[0,1],[63,1],[7,1],[11,1],[1,2],[60,2],[58,2],[54,2]].map(([s,t])=>caseRun2(s,t));
const expected=[[3060,285,2340],[3060,285,2340],[3465,340,2099],[3465,425,1428],[2886,334,2075],[2744,275,2161],[2744,413,692],[2744,310,1362]];
for(let i=0;i<output.length;i++){let o=output[i];if([o.domain,o.direct,o.remaining].join()!=expected[i].join())throw Error('replay mismatch '+i);if(i!==7&&(o.goodCap.length||o.goodTriple.length))throw Error('unexpected win '+i);}
if(output[7].goodCap.length!==1||output[7].goodCap[0].join()!=[9,6,48].join()||output[7].rounds.join()!=[533,201,210,120,8].join())throw Error('winning cap mismatch');
console.log(JSON.stringify(output,null,2));
