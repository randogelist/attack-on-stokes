// R06 exact E=1 slope-discard fiber replay; requires Node.js and pinned JSON input.
// Usage: node R06-65-slope-discard-replay.js primes_full_N4324320.json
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
 let a=Array.from({length:g},(_,k)=>pow(h,k,p)).indexOf(aa),b=Array.from({length:g},(_,k)=>pow(h,k,p)).indexOf(bb);
 if(a<0||b<0||gcd(gcd(a,b),g)!==1)throw Error('projection');arr.push({p,e,a,b,dir})
}pools[q]=arr;slopes[q]=ss}

let output=[];
for(let q of [17,19,23,29,43]){
 if(Math.max(...slopes[q])>=q-1)throw Error('slope discard premise fails');
 let dirs=Array(q+1).fill(0);for(let x of pools[q])dirs[x.dir]+=q/x.e;
 let choices=dirs.map((v,i)=>[i,v]).sort((a,b)=>b[1]-a[1]).slice(0,2).map(x=>x[0]);
 for(let dir of choices){
 let s=q;let C=[...A.map(x=>({...x,new:false})),...pools[q].filter(x=>x.dir!==dir).map(x=>({...x,e:x.e/q,new:true}))].filter(x=>![5,7,13].includes(x.p));let n=N*s,bn=BigInt(n);
 let masks=C.map(x=>{let g=gcd(x.e,12),z=Array(g).fill(0n);for(let k=0;k<12;k++)for(let l=0;l<12;l++)z[((x.a*k+x.b*l)%g+g)%g]|=1n<<BigInt(12*k+l);return {p:x.p,e:x.e,g,m:z,f:g/x.e/(x.new?s:1),isNew:x.new}});
 let rows=[];
 for(let c=0;c<12;c++){
  let U=0n;for(let k=0;k<12;k++)for(let l=0;l<12;l++)if((k+3*l)%4!==0&&(2*k+l)%6!==0&&(k+4*l)%12!==c)U|=1n<<BigInt(12*k+l);
  let u=pop(U),M=masks.map(x=>({...x,m:x.m.map(y=>y&U),count:x.m.map(y=>pop(y&U))}));
  for(let x of M)x.max=Math.max(...x.count)*x.f;
  let edges=[];for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++){
   let a=M[i],b=M[j];if(a.isNew&&b.isNew||gcd(a.e/a.g,b.e/b.g)!==1)continue;
   let mx=0;for(let x=0;x<a.g;x++)for(let y=0;y<b.g;y++){let v=a.count[x]*a.f+b.count[y]*b.f-pop(a.m[x]&b.m[y])*a.f*b.f;if(v>mx)mx=v}let w=a.max+b.max-mx;if(w>1e-12)edges.push({i,j,w})
  }
  edges.sort((a,b)=>b.w-a.w);let used=new Set(),pairs=[];
  for(let {i,j,w} of edges)if(!used.has(i)&&!used.has(j)){used.add(i);used.add(j);pairs.push([M[i].p,M[j].p])}
  let fac=x=>BigInt(N/x.e*x.g*(x.isNew?1:s));let total=0n;for(let x of M)total+=BigInt(Math.max(...x.count))*fac(x)*bn;
  for(let [p1,p2] of pairs){let a=M.find(x=>x.p===p1),b=M.find(x=>x.p===p2),fa=fac(a),fb=fac(b),mx=0n;
    for(let x=0;x<a.g;x++)for(let y=0;y<b.g;y++){let v=(BigInt(a.count[x])*fa+BigInt(b.count[y])*fb)*bn-BigInt(pop(a.m[x]&b.m[y]))*fa*fb;if(v>mx)mx=v}
    total-=((BigInt(Math.max(...a.count))*fa+BigInt(Math.max(...b.count))*fb)*bn-mx)
  }
  rows.push({c,num:total.toString(),den:(BigInt(u)*bn*bn).toString()})
 }
 let max=rows.reduce((x,y)=>BigInt(x.num)*BigInt(y.den)>BigInt(y.num)*BigInt(x.den)?x:y);
 output.push({q,dir,exclude:rows.every(x=>BigInt(x.num)<BigInt(x.den)),max,rows})
 }
}
return {slopes,output};
}
if (typeof module !== 'undefined') {module.exports=replay;if(require.main===module){const fs=require('fs');console.log(JSON.stringify(replay(fs.readFileSync(process.argv[2],'utf8')),null,2))}}
