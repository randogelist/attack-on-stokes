// R10 Brenti coefficient replay at x=A+X,y=A+Y and B variable.
const key=a=>a.join(","),P=(n)=>new Map([["0,0,0,0",BigInt(n)]]),V=(i)=>{let a=[0,0,0,0];a[i]=1;return new Map([[key(a),1n]])};
const [A,B,X,Y]=[0,1,2,3].map(V);
function add(...ps){let r=new Map;for(let p of ps)for(let [k,v] of p)r.set(k,(r.get(k)||0n)+v);return new Map([...r].filter(x=>x[1]!==0n))}
function mul(...ps){let r=P(1);for(let p of ps){let t=new Map;for(let [k,v] of r)for(let [l,w] of p){let q=key(k.split(",").map((x,i)=>+x+ +l.split(",")[i]));t.set(q,(t.get(q)||0n)+v*w)}r=new Map([...t].filter(x=>x[1]!==0n))}return r}
const neg=p=>mul(P(-1),p),sub=(a,b)=>add(a,neg(b)),sq=a=>mul(a,a);
function pp(x,y){return[add(sq(x),B),sub(sub(sub(mul(P(2),x,y),x),y),mul(P(2),B)),add(sq(y),B)]}
let x=add(A,X),y=add(A,Y),p=pp(x,y),pm=pp(add(x,P(-1)),add(y,P(1))),pp1=pp(add(x,P(1)),add(y,P(-1)));
let fs=[sub(sq(p[1]),mul(pm[0],pp1[2])),sub(mul(P(2),p[1],p[2]),mul(pm[1],pp1[2])),sub(sq(p[2]),mul(pm[2],pp1[2]))];
function groups(f){let o={};for(let[k,v]of f){let [a,b,x,y]=k.split(",").map(Number),j=x+","+y;if(!o[j])o[j]=[];o[j].push([a,b,String(v)])}return o}
let g=fs.map(groups);console.log(JSON.stringify(g));
