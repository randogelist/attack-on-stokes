// R12 #56: cyclic-support all-reverse type word, plus all 120 edge orders.
function check(b,m){if(!b)throw Error(m)}
function orbit(p,i=0){const out=[];while(!out.includes(i)){out.push(i);i=p[i]}return out}
const w='habhachadhbchbd'.split(''),m=w.length,p=w.map((x,i)=>{for(let k=1;k<=m;k++){let j=(i-k+m)%m;if(w[j]===x)return (j+1)%m}throw Error('type')});
check(orbit(p).length===m,'word not one cycle');
const E=[[0,1],[0,2],[0,3],[1,2],[1,3]];let total=0,good=0;
function rec(a,left){if(!left.length){let s=[0,1,2,3];for(const [u,v] of a)[s[u],s[v]]=[s[v],s[u]];total++;if(orbit(s).length===4)good++;return}for(let i=0;i<left.length;i++)rec([...a,left[i]],left.filter((_,j)=>j!==i))}
rec([],E);check(total===120&&good===60,'unexpected order count');console.log(JSON.stringify({word:w.join(''),permutation:p,orbit:orbit(p),total,good}));
