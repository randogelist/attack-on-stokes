'use strict';
// Exact proper colorings of two remaining quotient carrier classes.
function mod(x,p){return ((x%p)+p)%p}
function dsatur(p,reps){let signed=reps.flatMap(([a,b])=>[[a,b],[-a,-b]]);let n=p*p,adj=Array.from({length:n},(_,i)=>signed.map(([a,b])=>mod(Math.floor(i/p)+a,p)*p+mod(i%p+b,p)));let c=Array(n).fill(-1);for(let z=0;z<n;z++){let best=-1,bs=-1,bu=-1;for(let i=0;i<n;i++)if(c[i]<0){let s=new Set(adj[i].map(j=>c[j]).filter(k=>k>=0)).size,u=adj[i].filter(j=>c[j]<0).length;if(s>bs||s===bs&&u>bu){best=i;bs=s;bu=u;}}let used=new Set(adj[best].map(j=>c[j]));let k=0;while(used.has(k))k++;c[best]=k;}for(let i=0;i<n;i++)for(let j of adj[i])if(c[i]===c[j])throw Error('invalid coloring');return Math.max(...c)+1;}
let a={},b={};for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let u=0;u<3;u++)for(let v=0;v<3;v++){let k=dsatur(9,[[1,0],[0,1],[1+3*x,1+3*y],[1+3*u,2+3*v]]);a[k]=(a[k]||0)+1;}
for(let mask=0;mask<64;mask++){let reps=[[0,1],[1,0],[1,1],[1,2],[1,3],[1,4]].map(([x,y],i)=>{let t=1+(mask>>i&1);return[mod(t*x,5),mod(t*y,5)]});let k=dsatur(5,reps);b[k]=(b[k]||0)+1;}
if(JSON.stringify(a)!=='{"3":13,"4":32,"5":23,"6":7,"7":6}'||JSON.stringify(b)!=='{"7":40,"9":24}')throw Error('histogram mismatch');
console.log(JSON.stringify({mod9:a,mod5:b}));
