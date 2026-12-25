// Two-slice P-functional screen on the ternary coarse seed, with a
// binary parity split on a full extra q=6 coordinate after refinement.
// All Fourier calculations use exact integer coefficients of 1,zeta_3.
// The GF(2) code enumerates all possible distinct coarse slice pairs
// with combined size 12 for each specified pair of six-frequency sets.
const d=4, G=Array.from({length:81},(_,n)=>Array.from({length:d},(_,i)=>Math.floor(n/3**i)%3));
const L=[[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const key=a=>a.reduce((s,v,i)=>s+v*3**i,0);
const diff=(a,b)=>key(a.map((x,i)=>(x-b[i]+3)%3));
const plus=(a,b)=>a.map((x,i)=>(x+b[i])%3);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0)%3;
const table=G.map(v=>G.map(a=>dot(v,a)));
const chi=[[1,0],[0,1],[-1,-1]];
const vecFor=V=>G.map((_,a)=>V.flatMap(v=>chi[table[v][a]]));
const sumVec=(xs,vec,n)=>Array.from({length:n},(_,k)=>xs.reduce((s,i)=>s+vec[i][k],0));
function kernel(rows){
  const B=Array(81).fill(0n);
  for(let r of rows)for(let i=80;i>=0;i--)if((r>>BigInt(i))&1n){
    if(B[i])r^=B[i];else{B[i]=r;break}
  }
  const basis=[];
  for(let i=0;i<81;i++)if(!B[i]){
    let v=1n<<BigInt(i);
    for(let j=i+1;j<81;j++)if(B[j]){
      let z=B[j]&v,p=0;while(z){p^=1;z&=z-1n}
      if(p)v|=1n<<BigInt(j)
    }
    basis.push(v)
  }
  return basis;
}
function words(B){
  let ws=[0n];for(const b of B)ws=ws.concat(ws.map(x=>x^b));
  return ws.map(x=>[Number(x&0xffffffffn),Number(x>>32n&0xffffffffn),Number(x>>64n&0xffffffffn)]);
}
function pop(x){
  x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);
  return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;
}
function screen(L1){
  const same=[...new Set([...L.flatMap(l=>L.map(m=>diff(l,m))),...L1.flatMap(l=>L1.map(m=>diff(l,m)))])].filter(v=>v!==0);
  const cross=[...new Set(L.flatMap(l=>L1.map(m=>diff(l,m))))],V=[...new Set([...same,...cross])];
  // Even cardinality of symmetric difference plus zero ternary mask mod 2.
  let rows=[(1n<<81n)-1n];
  for(const v of V)for(const r of [0,1])rows.push(G.reduce((s,a,i)=>
    s|((table[v][i]===r||table[v][i]===2)?1n<<BigInt(i):0n),0n));
  const B=kernel(rows),cut=Math.floor(B.length/2),left=words(B.slice(0,cut)),right=words(B.slice(cut));
  const low=[],weightCounts={};
  for(const a of left)for(const b of right){
    const x=a[0]^b[0],y=a[1]^b[1],z=a[2]^b[2],w=pop(x)+pop(y)+pop(z);
    if(w>0&&w<=12){weightCounts[w]=(weightCounts[w]||0)+1;low.push([x>>>0,y>>>0,z>>>0])}
  }
  const sameV=vecFor(same),crossV=vecFor(cross),Ns=same.length*2,Nc=cross.length*2;
  let signPass=0,weightPass=0,pairs=0,nonSpectral=0,firstWitness=null;
  for(const w of low){
    const S=G.map((_,i)=>i).filter(i=>(w[Math.floor(i/32)]>>>(i%32))&1);
    const chooseT=(12-S.length)/2,target=sumVec(S,sameV,Ns).map(x=>-x/2);
    const outside=G.map((_,i)=>i).filter(i=>!S.includes(i));
    const half=sumVec(S,crossV,Nc).map(x=>x/2),signs=[];
    const h=Math.floor(S.length/2),H=new Map();
    function subs(a,b,x){
      const ids=[];for(let j=a;j<b;j++)if(x>>(j-a)&1)ids.push(S[j]);
      return sumVec(ids,crossV,Nc);
    }
    for(let x=0;x<2**h;x++){
      const k=subs(0,h,x).join(",");if(!H.has(k))H.set(k,[]);H.get(k).push(x);
    }
    for(let y=0;y<2**(S.length-h);y++){
      const sig=subs(h,S.length,y),k=half.map((v,i)=>v-sig[i]).join(",");
      for(const x of H.get(k)||[])signs.push(x+(y<<h));
    }
    if(!signs.length)continue;signPass++;
    function checkT(T){
      if(!sumVec(T,sameV,Ns).every((v,k)=>v===target[k]))return;weightPass++;
      for(const sel of signs){
        const A=T.concat(S.filter((_,k)=>sel>>k&1)),B=T.concat(S.filter((_,k)=>!(sel>>k&1)));
        pairs++;
        const ok=A.length===6&&B.length===6&&
          sumVec(A,sameV,Ns).every(x=>x===0)&&sumVec(B,sameV,Ns).every(x=>x===0);
        if(!ok)nonSpectral++;
        if(!firstWitness)firstWitness={A:A.map(i=>G[i]),B:B.map(i=>G[i]),nonSpectral:!ok};
      }
    }
    function choose(T,start){
      if(T.length===chooseT){checkT(T);return}
      for(let j=start;j<=outside.length-(chooseT-T.length);j++)choose([...T,outside[j]],j+1);
    }
    choose([],0);
  }
  return {L1,dimension:B.length,weightCounts,signPass,weightPass,pairs,nonSpectral,firstWitness};
}
const translated=L.map(l=>plus(l,[1,0,0,0]));
const nontranslated=[[0,1,1,0],[1,0,0,0],[0,0,2,1],[2,2,0,1],[1,2,1,2],[2,1,2,2]];
console.log(JSON.stringify({translated:screen(translated),nontranslated:screen(nontranslated)},null,2));
