'use strict';
// Exact parity threshold after mixed X2/X5 peeling, C=1125.
// Verifies numerical margin only, not graph enumeration.
function cap(u,L){return Number(BigInt(u)*BigInt(2*u-1000)**BigInt(L-1)/1000n**BigInt(L))}
function floorM(N,d,u,L){let n0=Math.max(25,Math.floor((N+1125-11*d)/20));return (3000-u)*N-(12000-2*u)*n0+(6500-u)*d-(6000-u)*(15*L-10)}
function contM(N,d,u,L){return 20*((3000-u)*N+(6500-u)*d-(6000-u)*(15*L-10))-(12000-2*u)*(N+1125-11*d)}
let sets=[[6,1044,1052,1632,[[1044,1050,1623,9],[1051,1051,1624,9]]],[8,1016,1029,1629,[[1016,1018,1619,9],[1019,1026,1620,9],[1027,1028,1621,9]]],[10,995,1006,1626,[[995,995,1616,9],[996,1003,1617,9],[1004,1005,1618,9]]]];
let out=sets.map(([D,N0,N,U,segments])=>{let prev=N0;let checked=segments.map(([a,b,u,L])=>{if(a!==prev||cap(u,L)<b||3*L-1>a-2)throw Error('gap or radius');let min=Math.min(...Array.from({length:b-a+1},(_,i)=>floorM(a+i,D,u,L)));if(min<=0)throw Error('margin');prev=b+1;return {a,b,u,L,cap:cap(u,L),min};});let cap8=cap(U,8),cap9=cap(U,9),cap10=cap(U,10),margin=contM(N,D,U,9),nextMargin=contM(cap9+1,D,U,10),nextIncrement=cap10-cap9,slope=contM(N+1,D,U,9)-margin,loss=contM(N,D,U,9)-contM(N,D,U,10);if(prev!==N||N<=cap8||N>cap9||margin<=0||nextMargin<=0||slope*nextIncrement<=loss||2*U-1000<=2000||26>N-2||29>cap9-1||Math.floor((N+1125-11*D)/20)<25)throw Error('tail');return {D,N0,segments:checked,tail:{N,U,cap8,cap9,cap10,margin,nextMargin,nextIncrement,slope,loss}}});
console.log(JSON.stringify(out));
