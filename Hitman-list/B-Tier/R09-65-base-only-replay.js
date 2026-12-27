// R09 old-only exclusion; pinned base pool blob fc6c51a9191f62de2e7197e7b03f7b13f18cdbd0.
function allSlope(A,pools,slopes){
const N0=4324320,qs0=[3,5,7,11,13],gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a},mod=(a,b)=>((a%b)+b)%b;
function inv(a,m){if(m===1)return 0;let u=0,v=1,r=m,s=mod(a,m);while(s){let q=Math.floor(r/s);[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}if(r!==1)throw Error('inv');return mod(u,m)}
let output=[],cache=new Map();
for(let q of Object.keys(pools).map(Number)){
 let dirs=Array(q+1).fill(0);for(let x of pools[q])dirs[x.dir]+=q/x.e;
 let dir=dirs.map((v,i)=>[i,v]).sort((a,b)=>b[1]-a[1])[0][0];
 let rare=dirs.map((v,i)=>[i,v]).filter(x=>x[0]!==dir).sort((a,b)=>a[1]-b[1])[0][0],s=Math.max(q,3*(q+1)/2-2-slopes[q][dir]),boost=s-q;
 if(Math.max(...slopes[q])>=q-1)throw Error('slope premise');
 let pool=[...A.map(x=>({...x,orig:x.e,new:false})),...pools[q].filter(x=>x.dir!==dir).map(x=>({...x,orig:x.e,e:x.e/q,new:true,w:x.dir===rare?1+boost:1}))],N=BigInt(N0*s),qs=[...qs0,q],results=[];
 for(let mask=0;mask<64;mask++)for(let v4=0;v4<2;v4++){
  let S=qs.filter((q,i)=>mask>>i&1),Q=S.filter(l=>l>3&&l!==q),E=S.reduce((a,b)=>a*b,v4?4:1),d=12*Q.reduce((a,b)=>a*b,1),mult=Q.reduce((a,q)=>a*(q*q-1),1),v3=Number(S.includes(3));
  let getElig=o=>{let x=(o.p-1)/gcd(E,o.p-1);if(x%2&&o.orig%2)return null;return{x,T:x%2?o.orig/2:0}};
  let chosen=pool.filter(o=>[5,7,13].includes(o.p)),rest=pool.filter(o=>![5,7,13].includes(o.p));
  let opts=chosen.map(o=>{let el=getElig(o);return !el?[-1]:Array.from({length:o.e},(_,c)=>c).filter(c=>mod(el.x*c-el.T,o.e)===0)}).map(a=>a.length?a:[-1]);
  let prepared=rest.map(o=>{let el=getElig(o);if(!el)return null;let g=gcd(o.e,d),g0=gcd(g,12),hh=gcd(el.x*g,o.orig);let p0=gcd(hh,el.x);if(el.T%p0)return null;let H=hh/p0,j0=mod((el.T/p0)*inv(el.x/p0,H),H);let factor=1;for(let q of Q){if(g%q!==0)factor*=q*q-1;else if(H%q===0&&j0%q===0)factor*=q-1;else factor*=q}let H0=gcd(H,12),eligible=[];for(let j=0;j<g0;j++)if(mod(j-j0,H0)===0)eligible.push(j);return{o,g,g0,eligible,factor}}).filter(Boolean);
  let bestN=-1n,bestD=1n,bestOpts=null,seen=new Set(),step=gcd(E,12);
  for(let c0 of opts[0])for(let c1 of opts[1])for(let c2 of opts[2]){
   let cs=[c0,c1,c2],key=cs.join(',');if(seen.has(key))continue;
   for(let k=0;k<12;k+=step)for(let l=0;l<12;l+=step)seen.add(cs.map((c,i)=>c<0?c:mod(c+chosen[i].a*k+chosen[i].b*l,chosen[i].e)).join(','));
   let id=[v3,v4,key].join(':'),entry=cache.get(id);
   if(!entry){let U=[];for(let k=0;k<12;k++)for(let l=0;l<12;l++){if(v3&&k%3===0&&l%3===0)continue;if(v4&&k%4===2&&l%4===0)continue;if(chosen.some((o,i)=>cs[i]>=0&&mod(o.a*k+o.b*l,o.e)===cs[i]))continue;U.push([k,l]);}entry={U,counts:new Map()};cache.set(id,entry)}
   let U=entry.U;if(!U.length){bestN=1n;bestD=1n;bestOpts=cs;continue}
   let hasAnchor=prepared.some(p=>p.o.p===23),anum=hasAnchor?1n:0n,aden=hasAnchor?(S.includes(11)?12n:11n):1n;let num=0n;
   for(let p of prepared){let ck=[p.g0,mod(p.o.a,p.g0),mod(p.o.b,p.g0)].join(','),counts=entry.counts.get(ck);if(!counts){counts=Array(p.g0).fill(0);for(let[k,l]of U)counts[mod(p.o.a*k+p.o.b*l,p.g0)]++;entry.counts.set(ck,counts)}let max=Math.max(...p.eligible.map(j=>counts[j]));num+=(BigInt(N0/p.o.e))*BigInt(p.o.new?p.o.w:s)*BigInt(p.g)*BigInt(max)*BigInt(p.factor)*(p.o.p===23||p.o.e%11===0?aden:aden-anum)}
   let den=N*BigInt(U.length)*BigInt(mult)*aden;
   if(num*bestD>bestN*den){bestN=num;bestD=den;bestOpts=cs}
  }
  results.push({E,S,v4,n:bestN.toString(),d:bestD.toString(),opts:bestOpts,excluded:bestN<bestD});
 }
 output.push({q,dir,rare,s,boost,results})
}
if(output.length!==1||output[0].results.length!==128||output[0].results.some(y=>!y.excluded))throw Error('base-only failure');
for(let o of output){o.max=o.results.reduce((a,b)=>BigInt(a.n)*BigInt(b.d)>BigInt(b.n)*BigInt(a.d)?a:b);if(BigInt(o.max.n)*98702604000n!==BigInt(o.max.d)*90654448500n)throw Error('maximum mismatch');}
return output;
}
if(typeof module!=='undefined'){module.exports=raw=>allSlope(typeof raw==='string'?JSON.parse(raw):raw,{17:[]},{17:Array(18).fill(0)});if(require.main===module)console.log(JSON.stringify(module.exports(require('fs').readFileSync(process.argv[2],'utf8')),null,2));}
