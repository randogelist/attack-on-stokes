// R12 Brenti sharp asymptotic cone: exact coefficients in Z[sqrt(3)][T,X,Y].
const K=(x,y,z)=>[x,y,z].join(','), coeff=(a,b=0)=>[BigInt(a),BigInt(b)],poly=(a,b=0)=>new Map([[K(0,0,0),coeff(a,b)]]),mon=i=>new Map([[K(...Array.from({length:3},(_,j)=>j===i?1:0)),coeff(1)]]);
const ac=(a,b)=>[a[0]+b[0],a[1]+b[1]],mc=(a,b)=>[a[0]*b[0]+3n*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
function add(a,b){let r=new Map(a);for(let[k,v]of b)r.set(k,ac(r.get(k)||coeff(0),v));return r}
function mul(a,b){let r=new Map;for(let[k,v]of a)for(let[l,w]of b){let x=k.split(',').map(Number),y=l.split(',').map(Number),s=K(...x.map((u,i)=>u+y[i]));r.set(s,ac(r.get(s)||coeff(0),mc(v,w)))}return r}
const scale=(a,n,b=0)=>mul(a,poly(n,b)),sub=(a,b)=>add(a,scale(b,-1)),sq=a=>mul(a,a);
function positive([a,b]){if(a>=0n&&b>=0n)return a>0n||b>0n;if(a<=0n&&b<=0n)return false;return a>0n?a*a>3n*b*b:a*a<3n*b*b}
function test(bmode){let A=add(poly(5),mon(0)),x=add(A,mon(1)),y=add(add(scale(A,2,1),poly(2)),mon(2)),B=bmode===0?poly(0):sub(scale(sq(A),2),poly(4));
 const p=(x,y)=>[add(scale(sq(x),2),B),sub(sub(scale(mul(x,y),4),scale(add(x,y),4)),scale(B,2)),add(scale(sq(y),2),B)];
 let P=p(x,y),N=p(sub(x,poly(2)),add(y,poly(2))),S=p(add(x,poly(2)),sub(y,poly(2)));
 return [sub(sq(P[1]),mul(N[0],S[2])),sub(scale(mul(P[1],P[2]),2),mul(N[1],S[2])),sub(sq(P[2]),mul(N[2],S[2]))].map(f=>{let terms=[...f.values()].filter(x=>x[0]||x[1]);if(terms.some(x=>!positive(x)))throw Error('negative');return {terms:terms.length,constant:f.get(K(0,0,0)).map(String)}})}
console.log(JSON.stringify([{bmode:1,stats:test(1)},{bmode:0,stats:test(0)}]));
