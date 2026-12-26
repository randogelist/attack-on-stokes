// R07 q17/q23 E=1 anchored blocking + disjoint triple replay; requires Node.js and pinned JSON input.
// Usage: node R07-65-anchor-replay.js primes_full_N4324320.json
// Input: https://github.com/veljjanoski/erdos203/blob/master/primes_full_N4324320.json
// Pinned blob fc6c51a9191f62de2e7197e7b03f7b13f18cdbd0
// Floating arithmetic is used ONLY to choose disjoint pairs, not verify their maxima or final bounds.
function replay(raw){
const A=typeof raw==='string'?JSON.parse(raw):raw,N=4324320,P=10000000,L=[17,19,23,29,31,37,41,43,47];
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

let output=[]; const indep=(a,b)=>gcd(Math.abs(a.a*b.b-a.b*b.a),gcd(a.e/a.g,b.e/b.g))===1;
for(let q of [17,23]){
 if(Math.max(...slopes[q])>=q-1)throw Error('slope discard premise fails');
 let dirs=Array(q+1).fill(0);for(let x of pools[q])dirs[x.dir]+=q/x.e;
 let choices=dirs.map((v,i)=>[i,v]).sort((a,b)=>b[1]-a[1]).slice(0,1).map(x=>x[0]);
 for(let dir of choices){
 let rare=dirs.map((v,i)=>[i,v]).filter(x=>x[0]!==dir).sort((a,b)=>a[1]-b[1])[0][0];let s=Math.max(q,3*(q+1)/2-1-slopes[q][dir]),boost=s-q;let C=[...A.map(x=>({...x,new:false})),...pools[q].filter(x=>x.dir!==dir).map(x=>({...x,e:x.e/q,new:true,w:x.dir===rare?1+boost:1}))].filter(x=>![5,7,13].includes(x.p));let n=N*s,bn=BigInt(n);
 let masks=C.map(x=>{let g=gcd(x.e,12),z=Array(g).fill(0n);for(let k=0;k<12;k++)for(let l=0;l<12;l++)z[((x.a*k+x.b*l)%g+g)%g]|=1n<<BigInt(12*k+l);return {p:x.p,e:x.e,a:x.a,b:x.b,g,m:z,f:g/x.e*(x.new?x.w/s:1),isNew:x.new,w:x.w}});
 let rows=[];
 for(let c=0;c<12;c++){
  let U=0n;for(let k=0;k<12;k++)for(let l=0;l<12;l++)if((k+3*l)%4!==0&&(2*k+l)%6!==0&&(k+4*l)%12!==c)U|=1n<<BigInt(12*k+l);
  let u=pop(U),M=masks.map(x=>({...x,m:x.m.map(y=>y&U),count:x.m.map(y=>pop(y&U))}));
  for(let x of M)x.max=Math.max(...x.count)*x.f;
  let edges=[];for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++){
   let a=M[i],b=M[j];if(a.isNew&&b.isNew||!indep(a,b))continue;
   let mx=0;for(let x=0;x<a.g;x++)for(let y=0;y<b.g;y++){let v=a.count[x]*a.f+b.count[y]*b.f-pop(a.m[x]&b.m[y])*a.f*b.f;if(v>mx)mx=v}let w=a.max+b.max-mx;if(w>1e-12)edges.push({i,j,w})
  }
  edges.sort((a,b)=>b.w-a.w);let used=new Set(),pairs=[];
  for(let {i,j,w} of edges)if(!used.has(i)&&!used.has(j)){used.add(i);used.add(j);pairs.push([M[i].p,M[j].p])}
  let triples=[],candidates=[];
  let index=new Map(M.map((v,i)=>[v.p,i]));
  for(let k=0;k<pairs.length;k++){
    let [a,b]=pairs[k].map(p=>M[index.get(p)]);
    let pm=0;for(let i=0;i<a.g;i++)for(let j=0;j<b.g;j++)pm=Math.max(pm,a.count[i]*a.f+b.count[j]*b.f-pop(a.m[i]&b.m[j])*a.f*b.f);
    for(let l=0;l<M.length;l++)if(!used.has(l)){
      let d=M[l];const nn=Number(a.isNew)+Number(b.isNew)+Number(d.isNew);if(nn===3||(!(a.isNew&&d.isNew)&&!indep(a,d))||(!(b.isNew&&d.isNew)&&!indep(b,d))||(nn<2&&gcd(gcd(a.e/a.g,b.e/b.g),d.e/d.g)!==1))continue;
      let mx=0;for(let i=0;i<a.g;i++)for(let j=0;j<b.g;j++)for(let h=0;h<d.g;h++){
        let v=a.count[i]*a.f+b.count[j]*b.f+d.count[h]*d.f-pop(a.m[i]&b.m[j])*a.f*b.f-(a.isNew&&d.isNew?0:pop(a.m[i]&d.m[h])*a.f*d.f)-(b.isNew&&d.isNew?0:pop(b.m[j]&d.m[h])*b.f*d.f)+(nn>=2?0:pop(a.m[i]&b.m[j]&d.m[h])*a.f*b.f*d.f);
        if(v>mx)mx=v
      }
      let gain=pm+d.max-mx;if(gain>1e-12)candidates.push({k,l,gain});
    }
  }
  candidates.sort((a,b)=>b.gain-a.gain);let usedPairs=new Set();
  for(let {k,l} of candidates)if(!usedPairs.has(k)&&!used.has(l)){usedPairs.add(k);used.add(l);triples.push([...pairs[k],M[l].p]);}
  pairs=pairs.filter((_,k)=>!usedPairs.has(k));

  let fac=x=>BigInt(N/x.e*x.g*(x.isNew?x.w:s));
  let grouped=[...pairs,...triples],all=new Set(grouped.flat());for(let x of M)if(!all.has(x.p))grouped.push([x.p]);
  const groupind=(xs)=>{for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){if(!indep(xs[i],xs[j]))return false;for(let k=j+1;k<xs.length;k++)if(gcd(gcd(xs[i].e/xs[i].g,xs[j].e/xs[j].g),xs[k].e/xs[k].g)!==1)return false;}return true};
  let best=null,anchorbest=null;
  for(let ap of [23]){
    let z=M[index.get(ap)];if(!z||z.isNew)continue;let fz=fac(z),aWorst=0n;
    let gs=grouped.map(gr=>gr.filter(p=>p!==ap).map(p=>M[index.get(p)])).filter(gr=>gr.length);
    for(let zp=0;zp<z.g;zp++){
      let total=BigInt(z.count[zp])*fz*bn*bn*bn;
      for(let gr of gs){
        const f=gr.map(fac), n=gr.length, terms=[];
        for(let mask=1;mask<(1<<n);mask++){let inds=Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);if(inds.filter(i=>gr[i].isNew).length>1)continue;let ff=inds.reduce((v,i)=>v*f[i],1n)*bn**BigInt(4-inds.length);let cross=groupind([z,...inds.map(i=>gr[i])]);terms.push({inds,ff,cross,sgn:inds.length%2===1?1n:-1n});}
        let mx=0n;function rec(k,cs){if(k<n){for(let h=0;h<gr[k].g;h++)rec(k+1,[...cs,h]);return;}
          let v=0n;for(let {inds,ff,cross,sgn} of terms){let B=inds.reduce((v,i)=>v&gr[i].m[cs[i]],U),a=BigInt(pop(B));let val=a*ff;let hit=BigInt(pop(B&z.m[zp]));if(cross)val-=hit*ff*fz/bn;else if(sgn<0n){let loss=hit*fz*bn*bn*bn;val-=loss<hit*ff?loss:hit*ff;}v+=sgn*val;}if(v>mx)mx=v;}
        rec(0,[]);total+=mx;
      }if(total>aWorst)aWorst=total;
    }
    if(best===null||aWorst<best){best=aWorst;anchorbest=ap;}
  }
  let total=best;

  rows.push({c,num:total.toString(),den:(BigInt(u)*bn*bn*bn*bn).toString(),anchorbest,triples:triples.length})
 }
 let max=rows.reduce((x,y)=>BigInt(x.num)*BigInt(y.den)>BigInt(y.num)*BigInt(x.den)?x:y);
 output.push({q,dir,rare,s,boost,exclude:rows.every(x=>BigInt(x.num)<BigInt(x.den)),max,rows})
 }
}
if(output.length!==2||!output.every(x=>x.exclude))throw Error('finite exclusion failed');
return {slopes,output};
}
if (typeof module !== 'undefined') {module.exports=replay;if(require.main===module){const fs=require('fs');console.log(JSON.stringify(replay(fs.readFileSync(process.argv[2],'utf8')),null,2))}}
