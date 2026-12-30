// Exact rank screen of six- and nine-site defect-bucket trades.
const A=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739], L=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831];
const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return(0x6996>>>(x&15))&1};
const W=Array.from({length:2048},(_,v)=>L.reduce((s,l)=>s+(parity(l&v)?-1:1),0));
const buckets=[new Map(),new Map()];
for(let x=0;x<2048;x++)if(!A.includes(x)){
 let mask=0;A.forEach((a,i)=>{if(W[x^a]!==0)mask|=1<<i});
 const n=mask.toString(2).replace(/0/g,'').length;
 if(n!==6&&n!==9)throw Error("unexpected defect size");
 const b=buckets[n===6?0:1];if(!b.has(mask))b.set(mask,[]);b.get(mask).push(x);
}
function rank(arr){let b=Array(11).fill(0),r=0;for(let x of arr)for(let j=10;j>=0;j--)if(x&(1<<j)){if(b[j])x^=b[j];else{b[j]=x;r++;break;}}return r}
const ranks=[{},{}];
for(let [m,xs] of buckets[0]){
 const C=A.filter((a,i)=>!(m&(1<<i))).concat(xs);
 if(C.some((a,i)=>C.slice(i+1).some(b=>W[a^b])))continue;
 const r=rank(C.map(a=>a^C[0]));ranks[0][r]=(ranks[0][r]??0)+1;
}
const six=[...buckets[0]].flatMap(([m,x])=>x.map(a=>[m,a]));
for(let [m,xs] of buckets[1]){
 const pool=xs.concat(six.filter(([mm])=>(mm&m)===mm).map(x=>x[1]));
 const core=A.filter((a,i)=>!(m&(1<<i)));
 function search(chosen,pool){
  if(chosen.length===9){const C=core.concat(chosen),r=rank(C.map(a=>a^C[0]));ranks[1][r]=(ranks[1][r]??0)+1;return;}
  for(let i=0;i<pool.length;i++){if(pool.length-i<9-chosen.length)break;search(chosen.concat(pool[i]),pool.slice(i+1).filter(x=>W[x^pool[i]]===0));}
 }
 search([],pool);
}
console.log(JSON.stringify({buckets:buckets.map(b=>b.size),ranks}));
