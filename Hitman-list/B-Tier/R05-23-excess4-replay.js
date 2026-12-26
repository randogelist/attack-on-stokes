// Brenti #23: standalone Node.js, run with node FILENAME.js.
// Exhaustive compressed templates with exactly four outsiders.
// Totals [templates, independent direct samples, entries at k=1,2,3]:
// [126168,1304,1980857,9818358,28007739]. All negative counts must be 0.
// Integer exactness: <=285456 placements per template, product multiplier <=4096,
// each signed coefficient (or intermediate sum) bounded by 2*285456^2*4096 < 2^53.
// Base-9 exponent packing is exact because product exponents do not exceed 8.
// The legal relation masks use the six edges in lexicographic order, and explicitly
// enforce transitive closure for each of the four triples.
const emit = console.log;

const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function perms(xs){if(!xs.length)return [[]];return xs.flatMap(x=>perms(xs.filter(y=>y!==x)).map(p=>[x,...p]));}
const partitions=perms([0,1,2,3]).map(p=>{
 let broken=0;edges.forEach(([i,j],k)=>{if(p.indexOf(i)>p.indexOf(j))broken|=1<<k;});
 return {broken,runs:Array.from({length:8},(_,mask)=>{
  const groups=[[p[0]]];for(let j=1;j<4;j++)((mask>>(j-1))&1)?groups.push([p[j]]):groups.at(-1).push(p[j]);
  return groups.map(g=>({g,inner:g.slice(1).filter((x,j)=>g[j]>x).length}));
 })};
});
const choose=(n,k)=>{if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a;};
const pow=Array.from({length:10},(_,i)=>9**i);
const prod=Array.from({length:5},(_,a)=>Array.from({length:5},(_,b)=>Array.from({length:Math.min(a,b)+1},(_,i)=>{const c=a+b-i;return [i,choose(c,a)*choose(a,i)];})));
const summaries=[];
for(let h=1;h<=9;h++){
 const st={h,tested:0,negative:[0,0,0],entries:[0,0,0],sampleChecked:0};summaries.push(st);
 const cache=new Map();
 function product(a,b){
  if(a>b)[a,b]=[b,a];
  let row=cache.get(a);if(!row)cache.set(a,row=new Map());
  if(row.has(b))return row.get(b);
  let t=a,u=b,i=0; const overlap=[];
  while(t&&u){const x=t%9,y=u%9;if(x&&y)overlap.push([pow[i],prod[x][y]]);t=(t-x)/9;u=(u-y)/9;i++;}
  let terms=[a+b,1];
  for(const [p,ps] of overlap){const newTerms=[];for(let j=0;j<terms.length;j+=2)for(const [d,c] of ps)newTerms.push(terms[j]-p*d,terms[j+1]*c);terms=newTerms;}
  row.set(b,terms);return terms;
 }
 function add(out,A,C,sign,square){
  const aa=[...A],cc=square?aa:[...C];for(let i=0;i<aa.length;i++)for(let j=square?i:0;j<cc.length;j++){
   const [a,v]=aa[i],[b,w]=cc[j];const value=v*w*sign*(square&&i!==j?2:1);const p=product(a,b);
   for(let z=0;z<p.length;z+=2)out.set(p[z],(out.get(p[z])||0)+value*p[z+1]);
  }
 }
 const l=[],u=[]; const full=(1<<(h+1))-1;
 function lc(){
  if((l.reduce((m,x)=>m|1<<x,1|(1<<h))|u.reduce((m,x)=>m|1<<x,0))!==full)return;
  let must=0,cant=0;
  edges.forEach(([i,j],k)=>{if(u[i]<l[j])must|=1<<k;if(u[i]>u[j])cant|=1<<k;});
  for(let mask=0;mask<64;mask++){
   if((mask&must)!==must||(mask&cant)!==0)continue;
   if(((mask&9)===9&&!(mask&2))||((mask&17)===17&&!(mask&4))||((mask&34)===34&&!(mask&4))||((mask&40)===40&&!(mask&16)))continue;
   st.tested++;
   const A=Array.from({length:5},()=>new Map());
   for(const {broken,runs} of partitions){if(mask&broken)continue;
    for(const groups of runs){
     const R=groups.map(({g,inner})=>[2*Math.max(...g.map(x=>l[x])),2*Math.min(...g.map(x=>u[x])),inner,2*l[g[0]]]);
     function rec(i,prev,ds,key){
      if(i===R.length){A[ds].set(key,(A[ds].get(key)||0)+1);return;}
      const [min,max,inner,start]=R[i];
      for(let v=Math.max(min,prev);v<=max;v++)if(v!==prev||(v&1))rec(i+1,v,ds+inner+(v>start),key+((v&1)?pow[v>>1]:0));
     }
     rec(0,-1,0,0);
    }
   }
   if(A[0].size!==1||A[0].get(0)!==1)throw Error('natural label');
   if(st.tested%97===1){
    const gaps=Array.from({length:h},(_,j)=>(j+st.tested)%2),marks=[0];
    for(let j=0;j<h;j++)marks.push(marks[j]+1+gaps[j]);
    const H=marks[h],ll=l.map(j=>marks[j]),uu=u.map(j=>marks[j]),cc=[],oo=[];
    let n=0;for(let j=0;j<=H;j++){if(j>0)cc[j-1]=n++;for(let i=0;i<4;i++)if(ll[i]===j)oo[i]=n++;}
    const pred=Array(n).fill(0);
    for(let j=1;j<H;j++)pred[cc[j]]|=1<<cc[j-1];
    for(let i=0;i<4;i++){for(let j=0;j<ll[i];j++)pred[oo[i]]|=1<<cc[j];for(let j=uu[i];j<H;j++)pred[cc[j]]|=1<<oo[i];for(let j=i+1;j<4;j++)if(mask&(1<<edges.findIndex(([a,b])=>a===i&&b===j)))pred[oo[j]]|=1<<oo[i];}
    const coeff=Array(5).fill(0);
    function walk(used,last,ds){if(used===(1<<n)-1){coeff[ds]++;return;}for(let i=0;i<n;i++)if(!(used&(1<<i))&&(used&pred[i])===pred[i])walk(used|1<<i,i,ds+(last>i));}
    walk(0,-1,0);
    const evalA=A.map(poly=>[...poly].reduce((s,[key,v])=>{for(let j=0;j<h&&v;j++){const e=key%9;key=(key-e)/9;v*=choose(gaps[j],e);}return s+v;},0));
    if(evalA.some((x,i)=>x!==coeff[i]))throw Error('independent mismatch '+JSON.stringify([h,l,u,mask,evalA,coeff]));
    st.sampleChecked++;
   }
   for(let k=1;k<=3;k++){
    const out=new Map(); add(out,A[k],A[k],1,true);add(out,A[k-1],A[k+1],-1,false);
    st.entries[k-1]+=out.size;
    for(const [a,v] of out)if(v<0){st.negative[k-1]++;if(!st.firstNeg)st.firstNeg={k,h,l:[...l],u:[...u],mask,a,v};}
   }
  }
 }
 function upper(i){if(i===4){lc();return;}for(let x=l[i];x<=h;x++){u[i]=x;upper(i+1);}}
 function lower(i){if(i===4){upper(0);return;}for(let x=i?l[i-1]:0;x<=h;x++){l[i]=x;lower(i+1);}}
 lower(0); emit(JSON.stringify(st));
}
emit('totals '+JSON.stringify(summaries.reduce((a,s)=>[a[0]+s.tested,a[1]+s.sampleChecked,...a.slice(2).map((v,j)=>v+s.entries[j])],[0,0,0,0,0])));
