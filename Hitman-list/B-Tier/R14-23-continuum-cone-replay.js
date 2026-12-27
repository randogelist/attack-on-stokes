// R14 Brenti continuous sharp-leading-slope quadratic formal LC cones; exact integer coefficients.
const key=a=>a.join(','),P=n=>new Map([[key([0,0,0,0]),BigInt(n)]]),V=i=>new Map([[key(Array.from({length:4},(_,j)=>j===i?1:0)),1n]]);
function add(a,b){let r=new Map(a);for(let[k,v]of b)r.set(k,(r.get(k)||0n)+v);return r}
function mul(a,b){let r=new Map();for(let[k,v]of a)for(let[l,w]of b){let x=k.split(',').map(Number),y=l.split(',').map(Number),s=key(x.map((u,i)=>u+y[i]));r.set(s,(r.get(s)||0n)+v*w)}return r}
const scale=(a,n)=>mul(a,P(n)),sub=(a,b)=>add(a,scale(b,-1)),sq=a=>mul(a,a);
function test(mode){let Z=V(0),T=V(1),X=V(2),Y=V(3),L=add(P(4),scale(Z,4)),n=add(P(4),scale(Z,7)),C=sub(scale(L,3),n),D=mul(L,C),s=scale(D,6),H=add(P(5),T),x=add(scale(mul(D,H),3),X),y=add(add(scale(mul(mul(n,add(n,L)),add(H,P(1))),3),s),Y),B=mode?scale(mul(mul(sq(C),sq(n)),sq(H)),3):P(0);const p=(x,y)=>[add(sq(x),B),sub(sub(scale(mul(x,y),2),mul(add(x,y),s)),scale(B,2)),add(sq(y),B)];let p0=p(x,y),N=p(sub(x,s),add(y,s)),S=p(add(x,s),sub(y,s));return [p0[1],N[1],S[1],sub(sq(p0[1]),mul(N[0],S[2])),sub(scale(mul(p0[1],p0[2]),2),mul(N[1],S[2])),sub(sq(p0[2]),mul(N[2],S[2]))].map(f=>{let terms=[...f.values()].filter(x=>x);if(terms.some(x=>x<=0n))throw Error('negative');return {terms:terms.length,constant:f.get(key([0,0,0,0])).toString()}})}
for(let mode of [0,1])console.log({mode,stats:test(mode)});
