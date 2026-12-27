// Exact basis-normalized enumeration of spanning cubelike degree-8 step lists.
// Arc-transitive exceptions consist of K8 square K2, not arc-transitive.
// This is a finite B-Tier replay, not an unrestricted Brooks-minus-one proof.
let pc=x=>{let n=0;while(x){n++;x&=x-1}return n};
let out=[];
for(let r=4;r<=8;r++){
 let base=Array.from({length:r},(_,i)=>1<<i),opts=[];
 for(let i=1;i<1<<r;i++)if(pc(i)>1)opts.push(i);
 let tested=0,fail=[];
 function check(S){
  tested++;
  for(let f=1;f<1<<r;f++){
   let z=S.filter(s=>pc(f&s)%2===0);
   if(z.length<=2)return;
   if(z.length===3&&(z[0]^z[1]^z[2])!==0)return;
  }
  fail.push(S)
 }
 function go(i,rem,S){if(!rem){check(S);return}for(let j=i;j<=opts.length-rem;j++)go(j+1,rem-1,[...S,opts[j]])}
 go(0,8-r,base);out.push({r,tested,fail})
}
console.log(JSON.stringify(out));
if(out.map(x=>x.tested).join(",")!=="330,2600,1596,120,1"||out.map(x=>x.fail.length).join(",")!=="4,0,0,0,0")throw Error("unexpected replay");
// Verify each exceptional list consists of all seven nonzero vectors in a
// 3-dimensional subspace plus one outside vector, producing K8 square K2.
for(const S of out[0].fail){
 let has=false;
 for(const v of S){let B=S.filter(w=>w!==v),sub=new Set([0,...B]);if(B.every(x=>B.every(y=>sub.has(x^y)))&&!sub.has(v))has=true;}
 if(!has)throw Error("unclassified exception");
}
