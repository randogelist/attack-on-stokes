// R09 #23 exact polynomial coefficient verification; X,Y,T/C indeterminates.
const cn=x=>new Map([["0,0,0",BigInt(x)]]),v=i=>new Map([[Array.from({length:3},(_,j)=>j===i?1:0).join(","),1n]]);
function add(a,b){let r=new Map(a);for(const [k,c] of b){let z=(r.get(k)||0n)+c;if(z)r.set(k,z);else r.delete(k)}return r}
function mul(a,b){let r=new Map;for(const [i,x] of a)for(const [j,y] of b){let k=i.split(",").map((n,t)=>+n+(+j.split(",")[t])).join(",");let z=(r.get(k)||0n)+x*y;if(z)r.set(k,z);else r.delete(k)}return r}
const times=(k,a)=>mul(cn(k),a),sub=(a,b)=>add(a,times(-1,b));const X=v(0),Y=v(1),Z=v(2);
function p(d,ladder){let x=add(X,cn(5+2*d)),y=add(Y,cn(5-2*d)),C=Z;if(ladder){x=add(x,Z);y=add(y,Z);C=add(Z,cn(3))}return [add(mul(x,x),C),sub(sub(sub(times(2,mul(x,y)),times(2,x)),times(2,y)),times(2,C)),add(mul(y,y),C)]}
function defects(l){let [a,b,c]=p(0,l),[am,bm,cm]=p(-1,l),[ap,bp,cp]=p(1,l);return [sub(mul(b,b),mul(am,cp)),sub(times(2,mul(b,c)),mul(bm,cp)),sub(mul(c,c),mul(cm,cp))]}
let D=defects(true);for(let f of D){if([...f.values()].some(x=>x<0n))throw Error("negative ladder coefficient");console.log([...f].map(([k,v])=>[k,v.toString()]).sort())}
let F=defects(false);for(let f of F){let groups=new Map;for(let [k,c] of f){let [i,j,z]=k.split(",").map(Number),s=i+","+j;if(!groups.has(s))groups.set(s,[0n,0n,0n]);groups.get(s)[z]+=c}for(let [k,[a,b,c]] of groups){if(c>0n&&b<0n&&b+14n*c>0n)throw Error("unexpected interior minimum");let mn=a<a+7n*b+49n*c?a:a+7n*b+49n*c;if(mn<0n)throw Error("negative C-group");console.log(k,[a,b,c].map(String),mn.toString())}}

// Exact descent count for non-ladder examples, plus coefficient checks.
for(const pred of [[0,0,3,7,3],[0,1,0,7,15,7]]){let n=pred.length,w=Array(n).fill(0);function rec(mask,last,d){if(mask===(1<<n)-1){w[d]++;return}for(let j=0;j<n;j++)if(!(mask&(1<<j))&&(pred[j]&mask)===pred[j])rec(mask|1<<j,j,d+(last>j?1:0))}rec(0,-1,0);console.log(pred,w)}