// Exact k5 abelian two-layer half-cut verification. Each raw pair covered by automorphism/translation/inversion representatives. No general graph census.
// Exact character screen: no full partition enumeration, no dependencies.
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function groups(n,min=2,r=2){if(n===1)return [[]];if(!r)return [];let out=[];for(let d=min;d<=n;d++)if(n%d===0&&(n/d===1||(n/d)%d===0))for(let v of groups(n/d,d,r-1))out.push([d,...v]);return out}
function evalG(D){let N=D.reduce((a,b)=>a*b,1),L=D.at(-1),v=Array.from({length:N},(_,i)=>{let r=[];for(let d of D){r.push(i%d);i=Math.floor(i/d)}return r});let idx=x=>{let i=0,m=1;for(let j=0;j<D.length;j++){i+=x[j]*m;m*=D[j]}return i};let inv=[],pair=[];for(let i=1;i<N;i++){let j=idx(v[i].map((x,k)=>(D[k]-x)%D[k]));if(i===j)inv.push(i);else if(i<j)pair.push([i,j]);}
let lists=[];for(let a of pair)for(let b of inv)lists.push([...a,b]);for(let a=0;a<inv.length;a++)for(let b=a+1;b<inv.length;b++)for(let c=b+1;c<inv.length;c++)lists.push([inv[a],inv[b],inv[c]]);
let mask=lists.map(()=>0n),bin=lists.map(()=>0n);
for(let z=1;z<N;z++){let E=v.map(w=>w.reduce((a,b,i)=>a+b*v[z][i]*(L/D[i]),0)%L),h=E.reduce(gcd,L),d=L/h,M=Math.floor(d/2);for(let i=0;i<lists.length;i++){let es=lists[i].map(x=>E[x]/h);if(d===2&&es.some(y=>y===0))bin[i]|=1n<<BigInt(z);let min=Infinity;for(let len of [M,d-M])for(let x=0;x<len;x++){let ct=es.filter(y=>(x+y)%d<len).length;min=Math.min(min,ct);}if(min>=2)mask[i]|=1n<<BigInt(z)}}
let badPairs=[];for(let i=0;i<lists.length;i++)for(let j=i;j<lists.length;j++)if((mask[i]&mask[j])===0n&&(bin[i]&bin[j])===0n)badPairs.push([lists[i],lists[j]]);return {D,n:lists.length,bad:badPairs.length,badPairs,v,idx,L}}

function pop(a){a>>>=0;let x=0;while(a){a=(a&(a-1))>>>0;x++}return x}
function solveGroup(D){
 let G=evalG(D);if(!G.bad)return null;
 let {v,idx,L,badPairs}=G,N=v.length,all=(1n<<BigInt(N))-1n,base=all+1n,loAll=N>=32?(-1):(1<<N)-1,hiAll=N>32?(1<<(N-32))-1:0;
 let add=Array.from({length:N},(_,i)=>v.map(w=>idx(w.map((x,j)=>(x+v[i][j])%D[j]))));let neg=v.map(w=>idx(w.map((x,j)=>(D[j]-x)%D[j])));
 let aut=[];if(D.length===1){for(let a=1;a<N;a++)if(gcd(a,N)===1)aut.push(v.map(w=>w[0]*a%N))}else{
 for(let a=0;a<N;a++)if(v[a].every((x,j)=>D[0]*x%D[j]===0))for(let b=0;b<N;b++)if(v[b].every((x,j)=>D[1]*x%D[j]===0)){let m=v.map(w=>idx(D.map((d,j)=>(w[0]*v[a][j]+w[1]*v[b][j])%d)));if(new Set(m).size===N)aut.push(m)}}
 const pc=R=>R.reduce((a,x)=>a+(1n<<BigInt(x)),0n);
 const rk=(a,b)=>a<b?a*base+b:b*base+a;
 let repr=[];for(let R of badPairs){let k=rk(pc(R[0]),pc(R[1]));if(aut.every(m=>rk(pc(R[0].map(i=>m[i])),pc(R[1].map(i=>m[i])))>=k))repr.push(R)}
 let ts=[];function comb(T,start){if(T.length===5){let key=pc(T),can=true;for(let a of T){let T1=T.map(x=>add[x][neg[a]]);if(pc(T1)<key||pc(T1.map(x=>neg[x]))<key){can=false;break}}if(can)ts.push(T);return}for(let i=start;i<N;i++)comb([...T,i],i+1)}comb([0],1);
 let cuts=[];for(let z=1;z<N;z++){let E=v.map(w=>w.reduce((a,b,i)=>a+b*v[z][i]*(L/D[i]),0)%L),h=E.reduce(gcd,L),d=L/h,len=Math.floor(d/2);for(let b=0;b<d;b++){let c0=[0,0],c1=[0,0];for(let i=0;i<N;i++){if(E[i]/h<len)c0[i>>5]|=1<<(i%32);if((E[i]/h+d-b)%d<len)c1[i>>5]|=1<<(i%32)}cuts.push([c0,c1])}}
 cuts=[...new Map(cuts.map(x=>[x.flat().join(","),x])).values()];
 let total=0,bad=0,badEx=[];
 const neighbor=(i,R)=>{let a=[0,0];for(let r of R){let j=add[i][r];a[j>>5]|=1<<(j%32)}return a};
 const same=(neigh,c,bit)=>pop(neigh[0]&(bit?c[0]:loAll^c[0]))+pop(neigh[1]&(bit?c[1]:hiAll^c[1]));
 for(let [R0,R1] of repr){
   let a0=v.map((_,i)=>neighbor(i,R0)),a1=v.map((_,i)=>neighbor(i,R1));
   let data=cuts.map(([c0,c1])=>({c0,c1,need0:v.map((_,i)=>4-same(a0[i],c0,(c0[i>>5]>>>(i%32))&1)),need1:v.map((_,i)=>4-same(a1[i],c1,(c1[i>>5]>>>(i%32))&1))}));
   for(let T of ts){total++;let t0=v.map((_,i)=>neighbor(i,T)),t1=v.map((_,i)=>neighbor(i,T.map(x=>neg[x])));let found=false;
    for(let {c0,c1,need0,need1} of data){let ok=true;for(let i=0;i<N;i++){if(same(t0[i],c1,(c0[i>>5]>>>(i%32))&1)<need0[i] ||same(t1[i],c0,(c1[i>>5]>>>(i%32))&1)<need1[i]){ok=false;break}}if(ok){found=true;break}}
    if(!found){bad++;if(badEx.length<20)badEx.push({R0,R1,T})}
   }
 }
 return {D,N,rawPairs:G.bad,aut:aut.length,representatives:repr.length,Torbits:ts.length,total,bad,badEx}
}
let results=[];for(let n=8;n<=64;n+=2)for(let D of groups(n)){let x=solveGroup(D);if(x){results.push(x);console.log(JSON.stringify(x));}}
console.log(JSON.stringify({total:results.reduce((a,b)=>a+b.total,0),bad:results.reduce((a,b)=>a+b.bad,0)}));
