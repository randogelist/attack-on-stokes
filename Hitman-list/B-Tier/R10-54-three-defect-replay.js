'use strict';
// R10 #54 all three-defect boundary types; exact rank replay.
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
// Three anomalous edges: typ in A, remaining 3-typ in B.
// Each defect flag used twice; a path/cycle may carry a subset
// of xor flags. Any cycle carries an even number of anomalous edges.
function caseRun3(side,typ){
 const diff=(2*pop(side)+4*typ-12)/3;
 const bal=(s,f)=>pop(s&side)-pop(s&(63^side))+2*pop(f&((1<<typ)-1))-2*pop(f&(7^((1<<typ)-1)))===diff;
 const bp=[];
 for(const a of possible){const cnt=[0,0,0],row=[];function rec(i){if(i===6){if(cnt.every(x=>x===2))bp.push(row.slice().sort((x,y)=>x-y).join(','));return}for(let f=0;f<8;f++){if(!bal(a[i],f)||cnt.some((v,j)=>v===2&&(f>>j&1)))continue;for(let j=0;j<3;j++)cnt[j]+=f>>j&1;row.push(a[i]+64*f);rec(i+1);row.pop();for(let j=0;j<3;j++)cnt[j]-=f>>j&1;}}rec(0);}
 const domain=[...new Set(bp)],good=new Set(domain.filter(s=>target.sigs.includes(s.split(',').map(Number).map(x=>x&63).sort((a,b)=>a-b).join(',')))),direct=good.size,ranks=new Map([...good].map(s=>[s,0]));
 const cache=new Map();
 function moves(u,v){
  let key=u*512+v;if(cache.has(key))return cache.get(key);
  const m=(u^v)&63,e=(u^v)>>6,f=u>>6,g=v>>6;const opts=[];
  for(const p of pairs(m)){
   let N=p.length;
   function rec(i,remain,row){
    if(i===N){
     if(remain===0)opts.push(row);
     else if(pop(remain)===2&&bal(u&63,f^remain)&&bal(v&63,g^remain))opts.push([...row,remain<<6]);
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
const cases=[[0,3],[63,3],[7,3],[11,3],[21,3],[3,2],[5,2],[9,2],[31,2]];
const expected=[[22951,2275,18600],[21570,2066,17374],[23214,2292,18543],[23214,2682,16188],[23214,5574,2514],[23931,2414,19051],[23931,3469,13659],[23931,2628,17243],[22046,2399,16289]];
for(let i=0;i<cases.length;i++){const o=caseRun3(...cases[i]);if([o.domain,o.direct,o.remaining].join()!==expected[i].join())throw Error('replay mismatch '+i);if(o.goodCap.length||o.goodTriple.length)throw Error('unexpected win '+i);if(i===4&&o.rounds.join()!=='4692,5826,2409,1578,549,72')throw Error('alternating rounds mismatch');console.log(JSON.stringify(o));}
