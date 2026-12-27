// R12 #22 finite necessary square gate for composite hypotenuse minimum radicals.
let B=100000,spf=Array.from({length:B+1},(_,i)=>i);
for(let i=2;i*i<=B;i++)if(spf[i]==i)for(let j=i*i;j<=B;j+=i)if(spf[j]==j)spf[j]=i;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
let cases=0,excluded=0,first=null;
for(let x=5;x<=B;x+=2){let z=x,F=1,k=0,ok=true;while(z>1){let p=spf[z];z/=p;if(p%4!=1||z%p==0){ok=false;break}F*=p-1;k++}if(!ok||k<2)continue;cases++;let g=gcd(x,F),R=x/g,f=F/g,a=R-f,J=Math.min(Math.floor((a-1)/16),Math.floor((a*f/16-1)/R)),w=[];for(let j=1;j<=J;j++){let v=a*f/16-j*R,t=Math.floor(Math.sqrt(v));if(t*t==v)w.push([j,t])}if(!w.length)excluded++;else if(first===null)first=[x,g,R,f,w]}
console.log(JSON.stringify({cases,excluded,allowed:cases-excluded,first}));
// Full modular and Gaussian norm gate for x=p*l, l=h*p+1.
let bad=[];
for(let h=4;h<=10000;h+=4){let H=h/4,sq=new Set();for(let t=0;t<H;t++)sq.add(t*t%H);let ok=false;
for(let j=1;j<=Math.floor(h/16);j++){if(!sq.has(((H-j)%H+H)%H))continue;let r=h+1-16*j,u=r,yes=true;for(let p=2;p*p<=u;p++)if(u%p===0){let e=0;while(u%p===0){u/=p;e++}if(p%4===3){let v=0,w=h+1;while(w%p===0){w/=p;v++}if(e%2||e>2*v)yes=false}}if(u>1&&u%4===3)yes=false;if(yes){ok=true;break}}if(!ok)bad.push(h)}
console.log(JSON.stringify({hBound:10000,excluded:bad}));
