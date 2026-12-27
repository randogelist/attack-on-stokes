// Exact congruence representation consistency test, local conductor 16, central plus.
const mod=x=>(x%16+16)%16, mat=(a,b)=>[mod(a[0]*b[0]+a[1]*b[2]),mod(a[0]*b[1]+a[1]*b[3]),mod(a[2]*b[0]+a[3]*b[2]),mod(a[2]*b[1]+a[3]*b[3])];
const comp=(a,b)=>[b[0].map(i=>a[0][i]),b[1].map((x,i)=>mod(x+a[1][b[0][i]]))]; 
for(let r of [1,3,5,7])for(let e of [0,1]){const gens=[[[0,15,1,0],[[1,0,2],[0,0,8*e]]],[[1,1,0,1],[[0,2,1],[2*r,mod(-r-4*e),mod(-r-4*e)]]]];
const id=[1,0,0,1],rep=[[0,1,2],[0,0,0]], seen=new Map([[id.join(','),JSON.stringify(rep)]]), queue=[[id,rep]];
for(let k=0;k<queue.length;k++){let [m,R]=queue[k];for(let [g,G] of gens){let n=mat(g,m),N=comp(G,R),key=n.join(','),val=JSON.stringify(N);if(seen.has(key)){if(seen.get(key)!==val)throw Error('inconsistent rep')}else{seen.set(key,val);queue.push([n,N])}}}if(queue.length!==3072)throw Error('wrong group size');console.log({r,e,states:queue.length,edges:2*queue.length,consistent:true})}
