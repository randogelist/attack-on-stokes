// Positive finite certificate: four disjoint native spectra with quadratic separators,
// plus a maximal 48-row partial Walsh-Hadamard matrix. Does not certify a 96-row carrier.
const U0=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831], U2=[0,1,2,8,65,129,256,512,1022,1112,1176,1224,1241,1240,1244,1272,1497,1753,63,963,969,1801,1821,1849];
const R=[U0,U0.map(x=>x^312),U0.map(x=>x^426),U2.map(x=>x^528)];
const Q=[20532691629663300072n,98573451639843192833n,18158936281487245313n,54210157840036302881n];
const C=[35,90,121,135,164,254,859,888,902,988,1023,1175,1204,1229,1262,1809,1867,1896,1973,1996,2031,717,1838,1368,331,197,1134,793,663,1970,1106,249,1500,1036,495,1658,28,864,93,688,1875,1269,1270,618,1734,995,1313,4];
let pairs=[];for(let i=0;i<11;i++)for(let j=i+1;j<11;j++)pairs.push([i,j]);
function ev(x){let z=1n|(BigInt(x)<<1n);pairs.forEach(([i,j],k)=>{if((x>>i&1)&&(x>>j&1))z|=1n<<BigInt(12+k)});return z}
function par(x){let b=0;while(x){b^=1;x&=x-1n}return b}
function bitpar(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return(0x6996>>>(x&15))&1}
if(new Set(R.flat()).size!==96)throw Error("overlap");
for(let j=0;j<4;j++)for(let s=0;s<4;s++)for(let x of R[s])if(par(ev(x)&Q[j])!==(j===s?0:1))throw Error("separator failure");
const W=Array.from({length:2048},(_,v)=>R.flat().reduce((s,l)=>s+(bitpar(l&v)?-1:1),0));
for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++)if(W[C[i]^C[j]])throw Error("row orthogonality failure");
const extend=Array.from({length:2048},(_,x)=>x).filter(x=>C.every(c=>W[x^c]===0));
console.log(JSON.stringify({spectralColumns:R.flat().length,orthogonalRows:C.length,oneRowExtensions:extend.length,quadraticSeparators:4}));
