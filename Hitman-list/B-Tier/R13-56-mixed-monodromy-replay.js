// R13 #56 directed switch tangle. L/R boundary namespaces; lag = -1.
// Every internal component is a path or loop; endpoints pair via concatenation.
function ports(pr,dir){let p=[];for(let i=0;i<dir.length;i++)if(dir[i]||i!==pr)p.push(i);if(dir[pr])p.push(-1);return p}
function local(pr,cu,dir){let edges=[],add=(a,b)=>edges.push([a,b]),L=i=>"L"+i,R=i=>"R"+i;for(let f of ports(pr,dir))if(f!==-1&&f!==cu)add(L(f),R(f));if(dir[pr]&&dir[cu]){add(L(-1),R(cu));add(L(cu),R(-1))}
else if(!dir[pr]&&dir[cu]){add(L(cu),R(-1));add(R(pr),R(cu))}
else if(dir[pr]&&!dir[cu])add(L(-1),L(cu));
else if(pr!==cu)add(R(pr),L(cu));
return {edges,loops:(!dir[pr]&&!dir[cu]&&pr===cu)?1:0}}
function components(edges){let g=new Map;for(let [x,y] of edges){if(!g.has(x))g.set(x,[]);if(!g.has(y))g.set(y,[]);g.get(x).push(y);g.get(y).push(x)}let seen=new Set,out=[];for(let x of g.keys())if(!seen.has(x)){let st=[x],C=[];seen.add(x);while(st.length){let y=st.pop();C.push(y);for(let z of g.get(y))if(!seen.has(z)){seen.add(z);st.push(z)}}out.push(C)}return out}
function compose(A,B){let g=[...A.edges.map(e=>e.map(x=>x[0]==="R"?"M"+x.slice(1):x)),...B.edges.map(e=>e.map(x=>x[0]==="L"?"M"+x.slice(1):x))];let edges=[],loops=A.loops+B.loops;for(let C of components(g)){let end=C.filter(x=>x[0]!=="M");if(!end.length)loops++;else if(end.length===2)edges.push(end);else throw Error("not pairing");}return {edges,loops}}
function block(w,dir){let A=local(w.at(-1),w[0],dir);for(let i=1;i<w.length;i++)A=compose(A,local(w[i-1],w[i],dir));return A}
function close(A,p){return A.loops+components([...A.edges,...p.map(x=>["L"+x,"R"+x])]).length}
function direct(w,dir){let n=w.length,pi=w.map((a,i)=>{let k=i;do{k=(k+(dir[a]?1:-1)+n)%n}while(w[k]!==a);return(k+1)%n});let seen=new Set,c=0;for(let i=0;i<n;i++)if(!seen.has(i)){c++;let k=i;do{seen.add(k);k=pi[k]}while(!seen.has(k))}return c}
let count=0;for(let m=2;m<=4;m++)for(let n=m;n<=8&&m**n<=20000;n++)for(let z=0;z<m**n;z++){let k=z,w=[];for(let i=0;i<n;i++){w.push(k%m);k=Math.floor(k/m)}if(new Set(w).size!==m)continue;for(let d=0;d<2**m;d++){let dir=Array.from({length:m},(_,i)=>(d>>i)&1);let a=close(block(w,dir),ports(w.at(-1),dir)),b=direct(w,dir);if(a!==b)throw Error(JSON.stringify({w,dir,a,b}));count++}}
let w=[3,2,3,2,1,0,1,0],dir=[1,1,0,0],A=block(w,dir),AA=compose(A,A),AAA=compose(AA,A);console.log({count,A,AA,AAA,cycleA:close(A,ports(w.at(-1),dir)),cycleAA:close(AA,ports(w.at(-1),dir))});
