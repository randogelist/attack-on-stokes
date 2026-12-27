// Exact finite replay of the stricter CYCLIC KERNEL carrier in Kourovka R2.H1.
// All prime t in [5,1000000]. No inference to unbounded t.
// Products <= 250000000001 < 2^53; loop over all divisors through sqrt(N).
const L=1000000;let a=new Uint8Array(L+1);a.fill(1,2);
for(let i=2;i*i<=L;i++)if(a[i])for(let j=i*i;j<=L;j+=i)a[j]=0;
let ps=[];for(let i=2;i<=L;i++)if(a[i])ps.push(i);
let max=0,miss=[],hist={},maxT=0,tries=0,composite=0,maxN=0,records=[];
for(const t of ps){
 if(t<=3)continue;
 let ok=false;
 for(let d=3;d<t;d+=2){
  tries++;let N=1+d*(t-d),v=N,b=true;
  for(let p of ps){if(p*p>v)break;if(v%p!==0)continue;
    if(p%d!==1){b=false;break;}do{v/=p}while(v%p===0);}
  if(b&&(v===1||v%d===1)){
    ok=true;hist[d]=(hist[d]||0)+1;maxN=Math.max(maxN,N);
    if(!a[d])composite++;
    if(d>max){max=d;maxT=t;records.push([t,d]);}
    break;
  }
 }
 if(!ok)miss.push(t);
}
const result={L,targets:ps.length-2,miss,max,maxT,tries,composite,maxN,records,hist};
console.log(JSON.stringify(result));
if(result.targets!==78496||miss.length||max!==109||maxT!==588061||tries!==231583||composite!==11450||maxN!==89474159)throw Error("unexpected replay");
// Parent and independent researcher matched all main counts. CRT proof in R08-69-78.txt.
