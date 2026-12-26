// Run with Node.js. These exact finite checks are supplementary: the proof is not bounded in order.
// Section 1 scans quotient half-cuts for 289662 triangle-bearing ordinary dihedral representatives,
// cyclic base orders 8..24. Zero failures. It relies on no particular constructive cut choice.
// Section 2 checks every output of the paper's constructive cyclic generator branch,
// with the reflection pair (0,1) and base orders 8..37. Expected:
// {"verified":376986,"cluster":286824,"balanced":90162}.
const emit = console.log;
{

const mod=(a,n)=>((a%n)+n)%n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const phase=(a,d)=>{let b=mod(a,d);return b>d/2?b-d:b;};
let cases=0,passed=0,failed=0,first=[],counts={};
// Exact direct interpretation on the quotient: same-side degrees in both layers.
function witness(m,R,S){
 for(let f=1;f<=Math.floor(m/2);f++){
  const g=gcd(m,f),d=m/g,L=Math.floor(d/2),q=f/g;
  const r=R.map(x=>mod(q*x,d)), s=S.map(x=>mod(q*x,d));
  const inside=x=>mod(x,d)<L;
  const need=Array.from({length:d},(_,x)=>4-r.filter(a=>inside(x)===inside(x+a)).length);
  for(let t=0;t<d;t++){
   let ok=true; for(let x=0;x<d;x++){
    let up=0,down=0; const c=inside(x);
    for(const a of s){up+=+(inside(x+a-t)===c);down+=+(inside(x-a+t)===c);}
    if(Math.min(up,down)<need[x]){ok=false;break;}
   }
   if(ok)return true;
  }
 }
 return false;
}
function subsets(m,k,seed,hit){
 const list=[...seed];
 function go(i,j){if(j===0){hit(list);return;}for(let a=i;a<m;a++)if(!seed.includes(a)){list.push(a);go(a+1,j-1);list.pop();}}
 go(0,k-seed.length);
}
function visit(m,R,S,k){
 cases++;const key=m+':'+k;counts[key]??=[0,0];counts[key][0]++;
 if(witness(m,R,S)){passed++;return;}
 failed++;counts[key][1]++;
 if(first.length<15)first.push([m,R,[...S]]);
}
for(let m=8;m<=24;m++){
 const progress=cases;
 // Units act transitively on step residues with gcd(x,m) fixed.
 const reps=Array.from({length:Math.floor((m-1)/2)},(_,i)=>i+1).filter(x=>m%x===0);
 for(const x of reps){
  const pair=[x,m-x];
  // k=6, the mixed triangle has reflection differences x; translate to [0,x].
  if(m/gcd(m,x)!==3)subsets(m,6,[0,x],S=>visit(m,pair,S,6));
  else subsets(m,6,[0],S=>visit(m,pair,S,6)); // order-3 rotating triangle
  if(m%2===0){
   const inv=m/2;
   // k=5: anchor a zero reflection. Skip triangle-free cases by exact adjacency test.
   subsets(m,5,[0],S=>{
    const R=[...pair,inv];
    const triangle=R.some(a=>R.some(b=>R.includes(mod(a+b,m))))||S.some(a=>S.some(b=>R.includes(mod(a-b,m))));
    if(triangle)visit(m,R,S,5);
   });
  }
 }
 if(m%2===0)subsets(m,7,[0,m/2],S=>visit(m,[m/2],S,7));
 emit(JSON.stringify({m,newCases:cases-progress,cases,failed}));
}
emit(JSON.stringify({cases,passed,failed,first,counts}));

}
{

const mod=(a,n)=>((a%n)+n)%n;
const inArc=(a,t,L,m)=>mod(a-t,m)<L;
let verified=0,cluster=0,balanced=0;
// Check the cyclic generator proof, exhaustively for small m.
// Translation symmetry lets us fix the mixed triangle pair 0,1;
// this is the only non-triangle-free case with generator x=1 at m>=8.
for(let m=8;m<=37;m++){
 const L=Math.floor(m/2), S=[0,1];
 function certificate(){
  const F=Array.from({length:m},(_,t)=>S.filter(a=>inArc(a,t,L,m)).length);
  let paired=[];
  for(let t=0;t<m;t++){
    if(F[t]>=5){paired=S.filter(a=>inArc(a,t,L,m)).map(a=>mod(a-t,m)).sort((a,b)=>a-b);break;}
    if(F[t]<=1){paired=S.filter(a=>inArc(a,t+L,m-L,m)).map(a=>mod(a-t-L,m)).sort((a,b)=>a-b);break;}
  }
  let t=-1;
  if(paired.length){
    for(let b=0;b<m;b++){
      if (S.filter(a=>inArc(a,b,L,m)).length>=5){const r=S.filter(a=>inArc(a,b,L,m)).sort((u,v)=>mod(u-b,m)-mod(v-b,m));t=r[2];break;}
      if (S.filter(a=>inArc(a,b+L,m-L,m)).length>=5){const r=S.filter(a=>inArc(a,b+L,m-L,m)).sort((u,v)=>mod(u-b-L,m)-mod(v-b-L,m));t=r[2];break;}
    }
    cluster++;
  }else{
    t=F.findIndex((v,b)=>v>=3&&F[mod(b-L+1,m)]>=3);
    balanced++;
  }
  if(t<0)throw Error('missing cut '+JSON.stringify([m,S,F]));
  for(let x=0;x<m;x++)for(const sign of [-1,1]){
    const c=inArc(x,0,L,m);
    let same=+(inArc(x+1,0,L,m)===c)+ +(inArc(x-1,0,L,m)===c);
    for(const a of S)same+=+(inArc(x+sign*(a-t),0,L,m)===c);
    if(same<4)throw Error('degree failure '+JSON.stringify([m,S,x,sign,same,t,paired,F]));
  }
  verified++;
 }
 function go(i,j){if(j===0){certificate();return;}for(let a=i;a<=m-j;a++){S.push(a);go(a+1,j-1);S.pop();}}
 go(2,4);
}
emit(JSON.stringify({verified,cluster,balanced}));

}
