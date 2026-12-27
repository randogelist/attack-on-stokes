// R11 Brenti asymmetric-height coefficient certificate, exact Z[T,X,Y].
const K=(x,y,z)=>[x,y,z].join(','), poly=(n)=>new Map([[K(0,0,0),BigInt(n)]]), mon=(i)=>new Map([[K(...Array.from({length:3},(_,j)=>j===i?1:0)),1n]]);
function add(a,b){let r=new Map(a);for(let [k,v] of b)r.set(k,(r.get(k)||0n)+v);return r}
function mul(a,b){let r=new Map;for(let [k,v] of a)for(let [l,w] of b){let x=k.split(',').map(Number),y=l.split(',').map(Number),s=K(...x.map((u,i)=>u+y[i]));r.set(s,(r.get(s)||0n)+v*w)}return r}
const scale=(a,n)=>mul(a,poly(n)),sub=(a,b)=>add(a,scale(b,-1)),sq=a=>mul(a,a);
function test(m,bmode){let A=add(poly(5),mon(0)),x=add(A,mon(1)),y=add(scale(A,m),mon(2)),B=bmode===0?poly(0):bmode===1?sub(scale(sq(A),2),poly(4)):sq(A);
 const p=(x,y)=>[add(scale(sq(x),2),B),sub(sub(scale(mul(x,y),4),scale(add(x,y),4)),scale(B,2)),add(scale(sq(y),2),B)];
 let P=p(x,y),N=p(sub(x,poly(2)),add(y,poly(2))),S=p(add(x,poly(2)),sub(y,poly(2)));
 return [sub(sq(P[1]),mul(N[0],S[2])),sub(scale(mul(P[1],P[2]),2),mul(N[1],S[2])),sub(sq(P[2]),mul(N[2],S[2]))].map(f=>{let terms=[...f.values()].filter(x=>x);if(terms.some(x=>x<=0n))throw Error('negative');return {terms:terms.length,min:terms.reduce((x,y)=>x<y?x:y).toString(),constant:f.get(K(0,0,0)).toString()}})}
let results=[{m:5,bmode:1,stats:test(5,1)},{m:5,bmode:0,stats:test(5,0)},{m:2,bmode:2,stats:test(2,2)},{m:2,bmode:0,stats:test(2,0)}];console.log(JSON.stringify(results));
