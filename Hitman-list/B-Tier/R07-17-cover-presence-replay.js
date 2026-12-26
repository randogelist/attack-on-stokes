// Exact integer replay for R07 #17, see R07-12-22.txt.
const B=290,L=2500,T=6700000000000000n,S=1000000000000n; const spf=new Int32Array(1000001),P=[]; for(let i=2;i<spf.length;i++)if(!spf[i]){P.push(i);for(let j=i;j<spf.length;j+=i)if(!spf[j])spf[j]=i;} function pw(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r;} function ord(p){let k=p-1,d=k;while(d>1){let l=spf[d];while(d%l===0)d/=l;while(k%l===0&&pw(2,k/l,p)===1)k/=l;}return k;} let phi=Array(L+1),maxp=Array(L+1).fill(1);for(let i=1;i<=L;i++){phi[i]=(1n<<BigInt(i))-1n;if(i>1)maxp[i]=Math.max(spf[i],maxp[i/spf[i]]);}for(let i=1;i<=L;i++)for(let j=2*i;j<=L;j+=i){if(phi[j]%phi[i]!==0n)throw Error('cyclotomic division');phi[j]/=phi[i];}for(let p of P.slice(1)){let o=ord(p),q=BigInt(p);if(o<=L)while(phi[o]%q===0n)phi[o]/=q;}let slots=[];for(let o=1;o<=L;o++)while(phi[o]>=T*T){slots.push(o);phi[o]/=T*T;}slots.push(364,1755);if(slots.length!==16610)throw Error('slots');const nw=P.filter(q=>q>2&&q<=B+1).map(q=>[q,ord(q)]),ce=d=>(S+BigInt(d)-1n)/BigInt(d),desc=(a,b)=>a>b?-1:a<b?1:0;const single={43:[41,536352684],53:[41,518104754],59:[37,432812463],61:[41,510906749],67:[43,478123062],71:[41,424927495],79:[43,344761575],83:[41,308877158],89:[29,191525992]};
let leaves=[];
function bound(ell,abs,act){
 if(abs.some(q=>q<3||q>=ell)||act.some(([q,l])=>q<3||q>=ell||l<0||abs.includes(q)))throw Error('invalid branch');
 let eligible=nw.filter(([r,o])=>r<=ell&&!abs.some(q=>(r*o)%q===0)),base=eligible.reduce((t,[r,o])=>t+ce(r*o),0n),M=[],O=[],ls=act.map(([q,l])=>[q,BigInt(l)]);
 for(let o of slots)if(maxp[o]<=ell&&!abs.some(q=>o%q===0)){let sc=ce(o);for(let [q,l] of ls)if(o%q===0)sc+=l;(o%ell===0?M:O).push(sc)}
 let tail=ce(L+1)+ls.reduce((t,[q,l])=>t+l,0n);
 for(let i=0;i<B;i++){M.push(tail);O.push(tail)}
 M.sort(desc);O.sort(desc);
 let m=ell===2?0:ell-1,n=0,sc=M.slice(0,m).reduce((a,b)=>a+b,0n)+base;
 for(let j=m;j<B;j++)sc+=M[m]>=O[n]?M[m++]:O[n++];
 for(let[q,l]of ls)sc-=BigInt(Math.max(0,q-eligible.filter(([r,o])=>(r*o)%q===0).length))*l;
 if(sc>=S)throw Error('failed '+ell);
 leaves.push([ell,abs,act,sc]);
}
for(let ell of P.filter(p=>p<=B+1)){
 if(single[ell]){let [q,l]=single[ell];bound(ell,[q],[]);bound(ell,[],[[q,l]])}
 else if(ell===47){bound(47,[43],[]);bound(47,[41],[[43,546611012]]);bound(47,[],[[41,347810965],[43,414542138]])}
 else if(ell===73){bound(73,[43,67],[]);bound(73,[43],[[67,653900716]]);bound(73,[67],[[43,405961709]]);bound(73,[],[[43,0],[67,655220331]])}
 else bound(ell,[],[])
}
leaves.sort((a,b)=>desc(a[3],b[3]));
console.log(slots.length,P.filter(p=>p<=B+1).length,leaves.length,leaves.slice(0,8).map(([e,a,l,s])=>[e,a,l,s.toString()]));
