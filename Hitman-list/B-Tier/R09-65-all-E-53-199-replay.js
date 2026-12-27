// R09 31 enlarged periods, all reduced E masks: anchored CRT/slope bound; Node + pinned JSON.
// Usage: node R08-65-all-E-anchored-replay.js primes_full_N4324320.json
// Input: https://github.com/veljjanoski/erdos203/blob/master/primes_full_N4324320.json
// Pinned blob fc6c51a9191f62de2e7197e7b03f7b13f18cdbd0
// Floating arithmetic is used ONLY to choose discarded/rare directions, not verify any coverage ratio.
function replay(raw){
const A=typeof raw==='string'?JSON.parse(raw):raw,N=4324320,P=10000000,L=[53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199];
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
function pop(b){let n=0;while(b){b&=b-1n;n++}return n}
const base=new Set(A.map(x=>Number(x.p))),mark=new Uint8Array(P+1);
for(let i=2;i*i<=P;i++)if(!mark[i])for(let j=i*i;j<=P;j+=i)mark[j]=1;
let found=Object.fromEntries(L.map(q=>[q,[]])),old=[];
for(let p=5;p<=P;p+=2)if(!mark[p]){
 let g=gcd(p-1,N),z=pow(2,g,p);
 if(z===1&&pow(3,g,p)===1){old.push(p);continue}
 for(let q of L)if((p-1)%(g*q)===0&&pow(z,q,p)===1&&pow(3,g*q,p)===1)found[q].push(p)
}
if(old.length!==A.length||old.some(p=>!base.has(p)))throw Error('old pool mismatch');
let pools={},slopes={};
for(let q of L){let arr=[],ss=Array(q+1).fill(0);for(let p of found[q]){
 let e=gcd(p-1,N*q);for(let l of [2,3,5,7,11,13,q])while(e%l===0&&pow(2,e/l,p)===1&&pow(3,e/l,p)===1)e/=l;
 let qa=pow(2,e/q,p),qb=pow(3,e/q,p);let dir=q; if(qa!==1){dir=Array.from({length:q},(_,k)=>pow(qa,k,p)).indexOf(qb);if(dir<0)throw Error('q slope')}ss[dir]++;let g=gcd(e,12),aa=pow(2,e/g,p),bb=pow(3,e/g,p),h=1;
 for(let i=0;i<g;i++){for(let j=0;j<g;j++){let v=pow(aa,i,p)*pow(bb,j,p)%p;if(Array.from({length:g},(_,k)=>pow(v,k,p)).filter(x=>x===1).length===1)h=v}if(h!==1||g===1)break}
 let hp=2; const facs=[2,3,5,7,11,13,q].filter(l=>e%l===0);let isgen=v=>facs.every(l=>pow(v,e/l,p)!==1); for(let j=0;!isgen(hp);j++){if(j>=e)throw Error('generator');hp=hp*3%p;}let m=Math.ceil(Math.sqrt(e)), tab=new Map(),vv=1;for(let i=0;i<m;i++){if(!tab.has(vv))tab.set(vv,i);vv=vv*hp%p;}let giant=pow(hp,(e-m%e)%e,p),log=x=>{for(let j=0;j<=m;j++){if(tab.has(x)){let k=(j*m+tab.get(x))%e;return k;}x=x*giant%p;}throw Error('log');};let a=log(2),b=log(3);if(pow(hp,a,p)!==2||pow(hp,b,p)!==3||gcd(gcd(a,b),e)!==1)throw Error('full log');
 if(a<0||b<0||gcd(gcd(a,b),g)!==1)throw Error('projection');arr.push({p,e,a,b,dir})
}pools[q]=arr;slopes[q]=ss}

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
if(output.length!==31||output.some(x=>x.results.length!==128||x.results.some(y=>!y.excluded)))throw Error('finite exclusion failed');
const expected=[[53,"281615148804","304004020320"],[59,"307103924952","331640749440"],[61,"328760412024","355329374400"],[67,"357576631368","386914207680"],[71,"372881443836","402706624320"],[73,"377495788296","406654728480"],[79,"415960915656","450083874240"],[83,"444094866864","477720603360"],[89,"474305679276","513253540800"],[97,"525015716148","568526999040"],[101,"538749126036","584319415680"],[103,"558531241224","604059936480"],[107,"575245941732","623800457280"],[109,"589726161024","639592873920"],[113,"611636007708","663281498880"],[127,"687977458740","746191686240"],[131,"710631508092","769880311200"],[137,"735716087304","797517040320"],[139,"748886030904","813309456960"],[149,"800131025628","868582915200"],[151,"818937839412","888323436000"],[157,"850331658660","923856373440"],[163,"876375177612","951493102560"],[167,"897221202372","975181727520"],[173,"932537752608","1010714664960"],[179,"972575467380","1054143810720"],[181,"982223278212","1065988123200"],[191,"1035303293640","1125209685600"],[193,"1047559142388","1137053998080"],[197,"1068107512296","1160742623040"],[199,"1078707070188","1172586935520"]];
for(let i=0;i<output.length;i++){const max=output[i].results.reduce((a,b)=>BigInt(a.n)*BigInt(b.d)>BigInt(b.n)*BigInt(a.d)?a:b);if(output[i].q!==expected[i][0]||BigInt(max.n)*BigInt(expected[i][2])!==BigInt(max.d)*BigInt(expected[i][1]))throw Error('maximum mismatch q='+output[i].q);output[i].max=max;}return output;
}
return allSlope(A,pools,slopes);
}
if (typeof module !== 'undefined') {module.exports=replay;if(require.main===module){const fs=require('fs');console.log(JSON.stringify(replay(fs.readFileSync(process.argv[2],'utf8')),null,2))}}
