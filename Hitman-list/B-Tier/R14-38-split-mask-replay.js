// R14 #38: exhaustive finite five-label split receiver. Masks are omitted labels.
const pc=n=>n.toString(2).split("1").length-1;
let P=[];for(let a=0;a<32;a++)for(let b=0;b<32;b++)if(!(a&b)&&pc(a)<=2&&pc(b)<=2&&pc(a|b)<=3)P.push([a,b]);
let checked=0;for(let u of P)for(let v of P){let ms=[...u,...v],ok=false;for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++)for(let d=0;d<5;d++){let z=[a,b,c,d];if(new Set(z).size!=4||z.some((x,i)=>ms[i]>>x&1))continue;if([0,1].every(i=>[2,3].every(j=>!((ms[i]>>z[j]&1)&&(ms[j]>>z[i]&1)))))ok=true;}if(!ok)throw Error('fail '+ms);checked++;}
console.log(JSON.stringify({pairs:P.length,checked}));
