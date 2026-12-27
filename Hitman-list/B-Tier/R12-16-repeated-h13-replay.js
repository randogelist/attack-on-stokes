// R12 Grimm exact repeated-factor antichain classification s9..12, all kernel dimensions.
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
function inc(u){return u.every((v,i)=>!i||v>u[i-1])}
function neg(u){return u.map(x=>-x)}
function rat(a,b){if(b<0n){a=-a;b=-b}return[a,b]}
function lt(a,b){return a[0]*b[1]<b[0]*a[1]}
function feasible(u,v){if(inc(u)||inc(neg(u)))return true;for(let t of [1n,-1n]){let lo=null,hi=null,ok=true;for(let i=1;i<u.length;i++){let a=u[i]-u[i-1],b=t*(v[i]-v[i-1]);if(a===0n){if(b<=0n){ok=false;break}}else{let r=rat(-b,a);if(a>0n){if(lo===null||lt(lo,r))lo=r}else{if(hi===null||lt(r,hi))hi=r}}}if(ok&&(lo===null||hi===null||lt(lo,hi)))return true}return false}
function kernel(rows,s){let B=rows.map(t=>Array.from({length:s},(_,i)=>BigInt(t.filter(v=>v===i).length))),pivs=[],r=0;
for(let c=0;c<s&&r<B.length;c++){let i=r;while(i<B.length&&B[i][c]===0n)i++;if(i===B.length)continue;[B[r],B[i]]=[B[i],B[r]];let p=B[r][c];for(let j=0;j<B.length;j++)if(j!==r&&B[j][c]!==0n){const t=B[j][c];B[j]=B[j].map((x,k)=>p*x-t*B[r][k]);let g=B[j].reduce(gcd,0n);if(g)B[j]=B[j].map(x=>x/g)}pivs.push(c);r++}
let basis=[];for(let j=0;j<s;j++)if(!pivs.includes(j)){let D=1n;for(let i=0;i<r;i++){let p=B[i][pivs[i]];if(p<0n)p=-p;D=D*p/gcd(D,p)}let u=Array(s).fill(0n);u[j]=D;for(let i=0;i<r;i++)u[pivs[i]]=-B[i][j]*D/B[i][pivs[i]];let g=u.reduce(gcd,0n);u=u.map(x=>x/g);if(rows.some(t=>t.reduce((a,i)=>a+u[i],0n)!==0n))throw Error("kernel");basis.push(u)}return[r,basis]}
function feasN(bs){let D=bs.length,ineq=Array.from({length:bs[0].length-1},(_,i)=>[...bs.map(u=>u[i+1]-u[i]),1n]);for(let k=D-1;k>=0;k--){let pos=ineq.filter(a=>a[k]>0n),neg=ineq.filter(a=>a[k]<0n),zero=ineq.filter(a=>a[k]===0n).map(a=>a.filter((_,i)=>i!==k));for(let a of pos)for(let b of neg){let c=a.map((v,i)=>-b[k]*v+a[k]*b[i]).filter((_,i)=>i!==k),g=c.reduce(gcd,0n);if(g)c=c.map(x=>x/g);zero.push(c)}ineq=[...new Map(zero.map(a=>[a.join(','),a])).values()]}return ineq.every(a=>a[0]<=0n)}
function hallMin(rows,s){for(let drop=0;drop<rows.length;drop++){let owner=Array(s).fill(-1);function dfs(i,seen){for(let p of rows[i])if(!seen[p]){seen[p]=true;if(owner[p]<0||dfs(owner[p],seen)){owner[p]=i;return true}}return false}for(let i=0;i<rows.length;i++)if(i!==drop&&!dfs(i,Array(s).fill(false)))return false}return true}
function scan(s){let T=[];for(let i=0;i<s;i++)for(let j=i;j<s;j++)for(let k=j;k<s;k++)T.push([i,j,k]);let bits=T.map((_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((b,i)=>[b,i])),A=T.map(t=>T.reduce((a,u,j)=>!t.every((x,l)=>x<=u[l])&&!t.every((x,l)=>x>=u[l])?a|bits[j]:a,0n)),contains=Array.from({length:s},(_,v)=>T.reduce((a,u,i)=>u.includes(v)?a|bits[i]:a,0n));
function pc(x){let c=0;while(x){x&=x-1n;c++}return c}
function color(P){let O=[],C=[],c=0;while(P){c++;let Q=P;while(Q){let b=Q&(-Q),i=idx.get(b);P^=b;Q^=b;Q&=~A[i];O.push(i);C.push(c)}}return[O,C]}
let ds=Array(s).fill(0),cl=[],calls=0,count=0,hist={},good=0,normalSet=new Set(),normalList=[],rankTwo=0,rankHigher=0,minCount=0,minGood=0,minHist={};
function search(P){calls++;if(cl.length===s+1){if(!cl.some(i=>new Set(T[i]).size<3))return;if(!ds.every(d=>d>=3))return;count++;let rows=cl.map(i=>T[i]),[r,bs]=kernel(rows,s);hist[r]=(hist[r]||0)+1;let hm=hallMin(rows,s);if(hm){minCount++;minHist[r]=(minHist[r]||0)+1;}
if(bs.length===1){let u=bs[0];if(!inc(u))u=neg(u);if(inc(u)){good++;if(hm)minGood++;normalSet.add(u.join(","));if(s===9)normalList.push({u:u.map(String),rows});}}
else if(bs.length===2){if(feasible(...bs)){good++;if(hm)minGood++;rankTwo++}}else if(bs.length>2){if(feasN(bs)){good++;if(hm)minGood++;rankHigher++}}
return;}
let need=ds.map(d=>Math.max(0,3-d));if(need.reduce((a,b)=>a+b,0)>3*(s+1-cl.length))return;
for(let v=0;v<s;v++)if(need[v]>0&&pc(P&contains[v])<need[v])return;
let [O,C]=color(P);for(let j=O.length-1;j>=0;j--){if(cl.length+C[j]<s+1)return;let i=O[j];cl.push(i);for(let v of new Set(T[i]))ds[v]++;search(P&A[i]);cl.pop();for(let v of new Set(T[i]))ds[v]--;P^=bits[i];}}
search((1n<<BigInt(T.length))-1n);return{s,calls,count,hist,good,distinctNormals:normalSet.size,rankTwo,rankHigher,minCount,minGood,minHist,normalList}}
for(let s of [9,10,11,12])console.log(JSON.stringify(scan(s)));
