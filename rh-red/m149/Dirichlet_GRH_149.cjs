'use strict';
// Dirichlet GRH • 149 working states, two symbols, blank input.
// Node.js 20+ with no third-party packages. Default action checks the
// construction and finite inequalities. Option --csv emits the machine.
// There is no Lean invocation or external service. The machine is not simulated.
const assert=require('node:assert/strict');
// Named instruction addresses retain gaps from the earlier compiler.
// In the source only, q denotes the stored value (modulus minus one).
// inc(i,r,y) increments r and goes to y. dec(i,r,z,y) goes to z if
// r=0, or decrements r and goes to y. Special operations are atomic.
function source(){
 const ins=[];
 const labels={pair:3,prep:4,pass:7,final:13,double:17,mk:20,restore:24,
   candidate:27,copyQ:28,primeTest:33,power:34,mul:36,copyP:37,prod:42,
   end:46,flag:47,next:51};
 function inc(i,r,y){ins[i]={i,r,y}}
 function dec(i,r,z,y,test){ins[i]={i,r,z,y,test}}
 // next on zero replaces (n,q) by (q+1,1). Its positive path uses pair.
 dec(51,'n',4,3,'next'); inc(3,'q',4);
 // Transfer n to h and p. Use four ordinary passes, then the final pass.
 dec(4,'n',7,5); inc(5,'h',6); inc(6,'p',4);
 dec(7,'r',13,28);
 dec(13,'x',17,17,'save'); // y := x+1, x := 1
 dec(17,'h',20,18); inc(18,'n',19); inc(19,'p',17);
 // Repeatedly add n into a, restoring n via h.
 dec(20,'p',27,21);
 dec(21,'n',24,22); inc(22,'h',23); inc(23,'a',21);
 dec(24,'h',20,25); inc(25,'n',24);
 dec(27,'a',46,28);
 // Add the physical length of q into p. Test n after the addition.
 dec(28,'q',24,33,'addQ');
 dec(33,'p',27,34,'prime'); // primality of p+1
 // When a runs out restore it from h, clear h, and remove the d marker.
 dec(34,'a',27,35,'power'); inc(35,'h',36);
 dec(36,'x',42,37);
 dec(37,'p',36,36,'addP'); // d := d+p+1
 dec(42,'d',34,43); inc(43,'x',42);
 dec(46,'p',47,46);
 // If y>0, halt on x>=y and otherwise reset r,x,y and enter next.
 dec(47,'y',4,51,'flag');
 return {ins,labels}
}
const plan={
 order:'rxyahnqpd',
 edge:{4:-1,7:-1,13:1,17:1,20:1,21:1,27:-1,28:1,33:-1,34:1,36:-1,37:1,42:1,46:1,47:-1,51:-1},
 side:{23:1,46:1},fuse:{4:1,17:1,42:-1}
};
// Source state, action on 0, action on 1. Actions give write, move and target.
// Primality exits leave the head on the delimiter after p.
// The copy exit (done) starts on the last bit of the grown destination.
const primeProgram=`enter   0Rseed       1Renter
seed    1Rseed1      -
seed1   1Rgrow       -
grow    1Rsep        1Rgrow
sep     0Rmark       0Rmark
mark    1Lgap        1Lgap
gap     0Lrewind     -
rewind  0Rskip       1Lrewind
skip    -            1Rcut
cut     -            0Lback
back    0Lpop        1Lback
pop     0Lpop        0Lcheck
check   0Rrestore    1Radvance
advance 0Radvance    1Rscan
scan    1Rtick       1Rscan
tick    0Rzap        0Lback
zap     0Ljmp        1Rset
set     1Lret        1Lret
ret     -            1Lgap
jmp     0Lback       -
restore 1Rrestore    1Lsplit
split   -            0Rtest
test    1Rfinish     1Rtest
finish  1Rresult     1Rgrow
result  0Ltrim       1Rchoice
choice  0Lep         0Lcomposite
trim    -            0Ldone
ep      0Rdp         0Lep
dp      1Lprime      -`;

const H=-1,L=-1,R=1;
function compile(){
 const options=plan;
 const {ins,labels}=source();
 const order=options.order, last=order.length-1;
 const bit=(map,i)=>options[map]?.[i]||0;
 const index=ins.map(({r})=>order.indexOf(r));

 const states=[],entry={}, ref={}, fused={}, special={};
 const state=(kind)=>{const a=states.length;states.push([null,null,kind]);return a};
 const put=(a,v,b,d,t)=>{if(states[a][v])throw Error('duplicate');states[a][v]=[b,d,t]};
 assert(!index.includes(-1));
 const isDec=i=>ins[i]?.z!==undefined;
 const ix=i=>index[i];
 const toward=(e,j)=>e<0?j:last-j;
 const side=(j,id)=>bit('side',id)||(j<=last/2?L:R);
 // Entry to a test is at the indicated end. Increment accepts any one.
 function get(i,end){
   if(i==='H')return H;
   if(!isDec(i))end=0;
   else end=bit('edge',i)||end;
   let key=i+':'+end;
   if(entry[key]===undefined){
     const a=entry[key]=state(key); ref[a]=[i,end]; todo.push([a,i,end]);
   }
   return entry[key];
 }
 const todo=[];
 // State entered at an end of a block. Traverse k whole blocks in direction d.
 function walk(k,d,dest){
   if(k<0)throw Error('bad walk');
   while(k--){const a=state('walk');put(a,1,1,d,a);put(a,0,0,d,dest);dest=a}
   return dest;
 }
 // Arrive at register j from side e, flip orientation if requested.
 function arrive(j,e,i){
   if(i==='H')return H;
   const f=bit('edge',i);
   if(isDec(i)&&f&&f!==e){
     const a=state('flip');put(a,1,1,-e,a);put(a,0,0,e,get(i,f));return a;
   }
   return get(i,e)
 }
 function outside(i,e){return i==='H'?H:walk(toward(e,ix(i))-(e===1&&(i<34||i===46)?1:0),-e,arrive(ix(i),e,i))}
 // Next step from a zero immediately in direction d from block r.
 function delim(a,r,d,i){
   if(i==='H'){put(a,0,0,R,H);return}
   const delta=(ix(i)-r)*d;
   const s=delta>0?d:-d;
   // Seek the outside by detecting the first pair of consecutive zeros.
   if([labels.pass,labels.prod,labels.flag,labels.mul,labels.mk].includes(i)&&(delta>0||-delta>2)){
     const wall=state('wall'), wall2=state('wall2'), back=state('back');
     put(a,0,0,s,wall);put(wall,1,1,s,wall);put(wall,0,0,s,wall2);
     put(wall2,1,1,s,wall);put(wall2,0,0,-s,back);put(back,0,0,-s,outside(i,s));return
   }
   put(a,0,0,s,walk(delta>0?delta-1:-delta,s,arrive(ix(i),-s,i)));
 }
 // Enter the next instruction after a transfer in direction e.
 function moveExit(a,t,e,i){
   const delta=(ix(i)-t)*e;
   if(delta<0){
     const u=state('back');put(a,0,1,-e,u);delim(u,t,-e,i)
   }else if(delta===0){
     if(!isDec(i))put(a,0,1,e,get(i,0));
     else{const u=state('second');put(a,0,1,e,u);put(u,1,1,-e,arrive(t,-e,i));}
   }else if(i===labels.mul){const done=state('left'),u=state('left2'),v=state('left3');put(done,1,1,L,done);put(done,0,0,L,u);put(u,1,1,L,done);put(u,0,0,R,v); put(v,0,0,R,outside(labels.mul,L));put(a,0,1,L,done)}else put(a,0,1,e,walk(delta,e,arrive(ix(i),-e,i)));
 }
 function atEnd(b,d,e,u){
   if(d===e){
     const s=state('toEnd');put(b,1,1,e,s);put(s,1,1,e,s);put(s,0,0,-e,u);
   } else put(b,1,1,e,u)
 }
 const start=state('init');
 const z0=L;
 const initial={n:1,r:4,x:1};
 let a0=start;
 const data=Array.from(order.slice(0,-1),k=>'1'.repeat(1+(initial[k]||0))).join('0').split('');
 if(z0===L)data.reverse();
 for(const ch of data){
   const next=state('init');
   put(a0,0,Number(ch),z0,next);a0=next;
 }
 put(a0,0,0,-z0,outside(labels.next,z0));
 for(let k=0;k<todo.length;k++){
   const [a,i,end]=todo[k], r=ix(i), {y,z}=ins[i];
   // The specialized paths implement complete blocks of the register source.
   if(i===28){assert.equal(end,R);special.qcopy=a;get(labels.primeTest,L);continue;}
   if(i===labels.copyP){
 const P=special.P;put(a,1,0,L,P.check);continue;
 }
   if(i===labels.primeTest){
     assert.equal(ins[i].test,'prime');assert.equal(y,labels.power);assert.equal(z,labels.candidate);
     assert.equal(end,L); assert.equal(order.slice(-2),'pd');
     const P={enter:a,prime:state('prime'),composite:state('composite')};
     const f=state("probe1"),g=state("probe1zero"),j=state("probe2"),k=state("probe2zero"),u=state("mon"),l=state("wall"),v=state("wall2"),e=state("back");
 P.done=walk(2,L,f);put(f,1,1,L,g);delim(g,ix(4),L,labels.restore);put(g,1,1,L,u);
 put(u,1,1,L,u);put(u,0,0,L,j);put(j,1,1,L,k);
 delim(k,ix(24),L,labels.primeTest);put(k,1,1,L,l);
 put(l,1,1,L,l);put(l,0,0,L,v);put(v,1,1,L,l);put(v,0,0,R,e);put(e,0,0,R,outside(labels.mul,L));
 const program=primeProgram.split('\n').map(line=>line.trim().split(/\s+/));
     for(const [name] of program)if(name!=='enter')P[name]=state('div.'+name);
     for(const [name,...branches] of program)for(const bit of [0,1]){
       const z=branches[bit];if(z==='-')continue;
       assert(Number.isInteger(P[z.slice(2)]));
       put(P[name],bit,+z[0],z[1]==='R'?R:L,P[z.slice(2)]);
     }
     delim(P.prime,r,R,labels.power);delim(P.composite,r,R,labels.candidate);
     put(P.composite,1,0,L,P.composite);
     special.P=P;put(special.qcopy,1,0,L,P.check);continue;
   }
   if(i===labels.final){
     assert.equal(end,R);assert.equal(order.slice(0,3),'rxy');
     const u=state('join'),v=state('scanJoin'),w=state('separate'),
       x=state('skipX'),r0=state('makeR');
     put(a,1,1,R,u);
     put(u,0,1,L,v);
     put(v,1,1,L,v);put(v,0,1,R,w);
     put(w,1,0,L,x);
     put(x,1,1,L,x);put(x,0,0,L,r0);
     const sp=state('sep');put(r0,0,1,R,sp);delim(sp,0,R,labels.double);continue;
   }
   if(i===labels.flag){
     assert.equal(end,L);assert.equal(order.slice(0,3),'rxy');
     const f=state('flag'),sx=state('leftScan'),left=state('leftTest'),
       sy=state('rightScan'),right=state('rightTest'),cut=state('cut'),
       finish=state('finish'),clear=state('clear');
     Object.assign(special,{a,f,sx,left,sy,right,cut,finish,clear});
     put(a,1,1,R,f);delim(f,r,R,z);put(f,1,1,L,sy);
     put(sx,0,0,L,sx);put(sx,1,0,L,left);
     put(left,1,1,R,sy);put(left,0,0,L,cut);
     put(sy,0,0,R,sy);put(sy,1,0,R,right);
     put(right,0,0,R,H);put(right,1,1,L,sx);
     put(cut,1,0,R,finish);put(finish,0,0,R,finish);put(finish,1,0,R,clear);
     put(clear,1,0,R,clear);
     let u=state('print');put(clear,0,0,L,u);
     for(const b of [1,0,1,1,0,1,1,1,1,1]){const v=state('print');put(u,0,b,L,v);u=v}
     put(u,0,0,R,outside(labels.next,L));continue;
   }
   if(!isDec(i)){
     if((r===0||r===last||r===7&&i<34)){
       const e=r===0?L:R;
       let next=y, k=1;
       while(!isDec(next)&&ix(next)===r){k++;next=ins[next].y}
       put(a,1,1,e,a);
       let b=a;
       for(let j=1;j<k;j++){const v=state('append');put(b,0,1,e,v);b=v}
       // Last appended one is behind the head after reversing direction.
       if(ix(next)===r&&isDec(next)){
          const u=state('appendReturn');put(b,0,1,-e,u);put(u,1,1,e,arrive(r,e,next));
       } else put(b,0,1,-e,outside(next,e));
       continue;
     }
     const e=side(ix(y),i),b=state('grow');
     put(a,1,1,e,a);put(a,0,1,e,b);
     put(b,1,0,e,a);put(b,0,0,-e,outside(y,e));
     continue;
   }
   if(y===i&&(r===0||r===last||i===46)&&z!=='H'){
     const e=r===0?L:R;
     const u=e===end?a:state('clearEnd');
     if(u!==a){put(a,1,1,e,a);put(a,0,0,-e,u)}
     const w=state('restore');
     put(u,1,0,-e,u);put(u,0,0,e,w);
     const v=state('separator');put(w,0,1,-e,v);delim(v,r,-e,z);
     continue;
   }
   const d=-end,b=state('test');
   put(a,1,1,d,b);if(i===labels.next){
     assert.equal(end,L);const seek=state('seekN'),sk=state('resetQ'),append=state('appendN'),back=state('returnN'),on=state('walkQ');
     put(b,0,1,R,seek);put(seek,1,1,R,seek);put(seek,0,1,L,sk);
     put(sk,1,0,R,on);put(on,1,1,R,on);put(on,0,0,R,append);put(append,0,1,L,back);
     delim(back,7,L,labels.prep);
   }else if(i===34){
     const scan=state('scanShift'),rev=state('rev'), cut=state('cutH');
     if(end===R){
       const point=state('point'),join=state('joinA');put(b,0,0,R,point);put(point,1,1,R,join);
       put(join,0,1,R,scan);
     }else put(b,0,1,R,scan);
     put(scan,1,1,R,scan);put(scan,0,0,L,rev);put(rev,1,1,L,cut);
     const wall=state('wall'),wall2=state('wall2'),back=state('back'),erase=state('erase'),del=state('del');
     put(cut,1,0,R,wall);put(wall,1,1,R,wall);put(wall,0,0,R,wall2);put(wall2,1,1,R,wall);put(wall2,0,0,L,back);
     put(back,0,0,L,erase);put(erase,1,0,L,del);delim(del,8,L,labels.candidate);
    }else delim(b,r,d,z);
   const t=ix(y), e=Math.sign(t-r);
   if(!isDec(y)&&e&&(bit('fuse',i)>0||(!bit('fuse',i)&&Math.abs(t-r)<=3))){
     fused[i]=true;
     let u=state('move');atEnd(b,d,e,u);
     for(let j=r;j!==t;j+=e){
       put(u,1,0,e,u);
       if(j+e===t){moveExit(u,t,e,ins[y].y);break}
       const s=state('across');put(u,0,1,e,s);
       u=state('move');put(s,1,1,e,s);put(s,0,0,-e,u);
     }
   }else{
     const e=i===20?R:side(ix(y),i),u=state('take');atEnd(b,d,e,u);
     if(!toward(e,r)||e===1&&r===7&&i<34){
       put(u,1,0,-e,outside(y,e));
     }else{
       const s=state('shrink'), v=state('checkEnd'),tail=state('erase');
       put(u,1,0,e,u);put(u,0,1,e,v);
       put(v,1,1,e,s);put(v,0,0,-e,tail);
       put(s,1,1,e,s);put(s,0,0,-e,u);
       put(tail,1,0,-e,tail);put(tail,0,0,-e,outside(y,e));
     }
   }
 }
 return {states,ref,ins,fused,labels,order,special}
}


// Fold transitions with identical futures. A state may leave a symbol
// unspecified only when its input contract excludes that symbol.
function quotient(states){
 const n=states.length,id=new Int32Array(n);
 const next=new Int32Array(n),stride=4*(n+2);
 const code=t=>t?1+4*(t[2]<0?0:id[t[2]]+1)+(t[1]>0?2:0)+t[0]:0;
 let count=1;
 for(;;){
   const map=new Map();
   for(let i=0;i<n;++i){
     const a=states[i], key=code(a[0])*stride+code(a[1]);
     let label=map.get(key);
     if(label===undefined)map.set(key,label=map.size);
     next[i]=label;
   }
   id.set(next);
   if(map.size===count)break;
   count=map.size;
 }
 return id
}
function reduce(raw){
 let classes=quotient(raw),rows;
 for(let round=0; ; ++round){
   rows=[];
   for(let i=0;i<raw.length;i++){
     if(!rows[classes[i]])rows[classes[i]]=[null,null];
     for(let v=0;v<=1;v++)if(raw[i][v]){
       const [b,d,t]=raw[i][v];
       rows[classes[i]][v]=[b,d,t<0?t:classes[t]];
     }
   }
   const ids=rows.map((_,i)=>i);
   const full=[new Map(),new Map()], half=[[],[]];
   const sig=([b,d,t])=>4*t+d+b;
   for(let i=0;i<rows.length;i++){
     const a=rows[i];
     if(a[0]&&a[1]){for(let v=0;v<=1;v++)full[v].set(sig(a[v]),i)}
     else half[+!!a[1]].push(i);
   }
   let changes=0;
   for(let v=0;v<=1;v++) half[v]=half[v].filter(i=>{
     const x=full[v].get(sig(rows[i][v]));
     if(x===undefined)return true;
     ids[i]=x;changes++;return false
   });
   if(!changes){
     while(half[0].length&&half[1].length){ids[half[0].pop()]=half[1].pop();changes++}
   }
   if(!changes)break;
   const tmp=[];
   for(let i=0;i<rows.length;i++){
     const m=ids[i];
     if(!tmp[m])tmp[m]=[null,null];
     for(let v=0;v<=1;v++)if(rows[i][v]){
       const [b,d,t]=rows[i][v]; tmp[m][v]=[b,d,t<0?t:ids[t]];
     }
   }
   for(let i=0;i<rows.length;i++)if(!tmp[i])tmp[i]=tmp[ids[i]];
   const after=quotient(tmp);
   for(let i=0;i<classes.length;i++)classes[i]=after[ids[classes[i]]];
   if(round>50)throw Error('fold failure');
 }
 return {rows,classes:Array.from(classes)};
}


// Static symbolic check of the binary table against its register source.
// A string token represents an arbitrary (possibly empty) run of ones.
// No upper bound on the represented counter values is used.

// A letter denotes an arbitrary run, possibly empty. Uppercase denotes
// ones, lowercase zeros. The letter's identity preserves its exact length.
// We cross a variable run only by a self-loop going in the same direction.
function proveDiv(states,P,visited){
 let cases=0,loops=0;
 function step(start,tape,finish,expected){
   const a=[...tape.replace('|','')];
   let h=tape.indexOf('|'),j=P[start],d=0;
   assert(h>=0);cases++;
   for(let cost=0;cost<150;cost++){
     assert(h>=0&&h<a.length);
     const s=a[h],variable=/[a-z]/i.test(s);
     const v=variable?Number(s===s.toUpperCase()):Number(s);
     const t=states[j][v];
     assert(t,'undefined transition '+j+' '+s);
     visited.add(2*j+v);
     if(variable){
       assert.equal(t[2],j,'non-loop at '+s+' '+states[j][2]);
       assert.equal(t[1],d);
       a[h]=t[0]?s.toUpperCase():s.toLowerCase();loops++;
     }else a[h]=String(t[0]);
     const old=j;j=t[2];d=t[1];h+=d;
     if(j===P[finish]&&((finish==='composite')?a[h]==='0':old!==j)){
       assert.equal([...a.slice(0,h),'|',...a.slice(h)].join(''),expected,tape);
       return
     }
   }
   throw Error('unresolved division path');
 }
 if(P.first!=null){
   step('first','0U1|101V0000','pop','0U1|001V1000');
   step('pop','0U11g|001V0000','pop','0U10g|001V1000');
   step('first','0|101V0000','done','0101V|1000');
   step('pop','01g|001V0000','done','01G101V|1000');
   return {cases,loops}
 }
 step('enter','0|1U0000000000','back','01U0|101010000');
 for(const f of ['11','10']){
   // Another dividend bit and room to advance the marker.
   for(const g of ['|1','1B|1']){
     step('back','0U11g0'+g+'01V0'+f+'00','back',
       '0U10g0'+g.replace('|','')+'|10V0'+f+'00');
   }
   // Another bit after a complete group. Wrap and set the second flag bit.
   for(const [g,t] of [['1|1','1'],['11B|1','B11']]){
     step('back','0U11g0'+g+'00'+f+'00','back','0U10g0|10'+t+'01100');
   }
   // No more bits. A nonzero remainder grows the divisor.
   if(f==='11')for(const [g,t] of [['|1',''],['1|1','1'],['11B|1','B11']]){
     step('back','01g0'+g+'01V0'+f+'000','back','01G0|10'+t+'1V101000');
   }
   // Exact. Only the prime exit creates the singleton d marker.
   step('back','01g01B|100'+f+'00',f==='10'?'prime':'composite','01G|0'+(f==='10'?1:0)+'b0000000');
 }
 return {cases,loops}
}

function check(raw,packed) {
 let division,copyCases=0;
 const {states,ref,order,ins,fused}=raw, {rows,classes}=packed;
 const limit=i=>i>=34&&i<=43?9:8; const pos=i=>order.indexOf(ins[i].r);
 let paths=0, splits=0, skips=0, goals=0, edges=0;
 const visited=new Set();
 assert.equal(classes[0],0);
 for(const [j,row] of states.entries())for(const v of [0,1])if(row[v]){
   const [b,d,t]=row[v];
   assert.deepEqual(rows[classes[j]][v],[b,d,t<0?t:classes[t]]);
   edges++;
 }
 function prove(q,i,tape,head,direction,goal,base,vars,cost=0){
   const fail=msg=>{throw Error(JSON.stringify({msg,q,i,tape,head,direction,goal,base,vars,cost}))};
   function finished(){
     if(q<0)return goal==='H';
     if(!ref[q]||ref[q][0]!==goal||tape[head]!==1)return false;
     const e=ref[q][1];
     if(e&&tape[head+e]!==0)return false;
     let j=0;
     while(tape[j]===0||tape[j]==='pad')j++;
     for(let r=0;r<limit(goal);r++){
       if(r) {if(tape[j]!==0)return false;j++}
       const start=j, tokens=[];
       let count=0;
       while(j<tape.length&&tape[j]!==0&&tape[j]!=='pad'){
         if(tape[j]===1)count++;else tokens.push(tape[j]);
         j++;
       }
       if(!count||count!==base[r]||tokens.length!==vars[r].length||
           tokens.some((t,b)=>t!==vars[r][b]))return false;
       if(pos(goal)===r&&(head<start||head>=j))return false;
     }
     return tape.slice(j).every(t=>t===0||t==='pad');
   }
   for(;;){
     if(++cost>250)fail('unresolved symbolic path');
     if(cost>1&&finished()){paths++;return}
     if(q<0||head<0||head>=tape.length)fail('target or padding');
     const symbol=tape[head];
     if(symbol==='pad')fail('return to variable zero run');
     if(typeof symbol==='string'){
       const t=states[q][1];
       if(symbol.startsWith('drop')&&t&&t[0]===0&&t[1]===direction&&t[2]===q){
          skips++;visited.add(2*q+1);tape[head]='pad';head+=direction;continue;
       }
       if(t&&t[0]===1&&t[1]===direction&&t[2]===q){
         // Induction on the length of this unchanged run, including zero.
         skips++;visited.add(2*q+1);head+=direction;continue;
       }
       const r=vars.findIndex(w=>w.includes(symbol));if(r<0)fail('lost symbol');
       const v2=vars.map(w=>w.filter(x=>x!==symbol)), t2=tape.slice();
       t2.splice(head,1);splits++;
       prove(q,i,t2,head-(direction<0?1:0),direction,goal,base.slice(),v2,cost);
       // Remaining branch has length 1 plus an arbitrary new residual.
       base[r]++;tape.splice(head+(direction<0?1:0),0,1);
       if(direction<0)head++;
       continue;
     }
     const step=states[q][symbol];if(!step)fail('undefined transition');
     visited.add(2*q+symbol);
     const [b,d,t]=step;tape[head]=b;head+=d;direction=d;q=t;
   }
 }
 const pad=()=>Array(12).fill(0);
 const zeros=()=>Array(order.length).fill(1);
 const word=()=>zeros().map(()=>[]);
 goals++;
 prove(0,'start',Array(80).fill(0),40,1,raw.labels.next,Array.from(order,k=>1+({n:1,r:4,x:1}[k]||0)),word());
 for(const [q0,[i,end]] of Object.entries(ref)){
   const q=Number(q0),r=pos(i),{y,z}=ins[i];
   if(i===28||i===raw.labels.copyP){
     const C={...raw.special.P,first:q};
     assert.equal(end,R);assert.equal(r,limit(i)-2);assert.equal(order,'rxyahnqpd');
     const certificate=proveDiv(states,C,visited);assert.equal(certificate.cases,4);copyCases+=certificate.cases;
     for(const goal of i===28?[raw.labels.restore,raw.labels.primeTest]:[raw.labels.mul]){
       const tape=pad(),base=zeros(),vars=word();
       for(let k=0;k<limit(i);k++){
         if(k)tape.push(0);
         const key=order[k];if(k===limit(i)-1){base[k]++;tape.push(1,'v'+k,1);vars[k].push('v'+k);continue}tape.push(1);
         if(key==='n'&&goal===raw.labels.restore||key==='h'&&goal===raw.labels.primeTest)continue;
         tape.push('v'+k);vars[k].push('v'+k);
         if(key==='n'||key==='q'&&goal===raw.labels.mul){tape.push(1);base[k]++}
       }
       const head=tape.length-1;tape.push(...pad());goals++;
       prove(C.done,'copyExit',tape,head,L,goal,base,vars)
     }
     continue;
   }
   if(i===raw.labels.primeTest){
     assert.equal(end,L);const P=raw.special.P;assert.equal(q,P.enter);
     assert.equal(r,order.length-2);assert.equal(order.slice(-2),'pd');
     division=proveDiv(states,P,visited);
     for(const b of [true,false]){
       const tape=pad(),base=zeros(),vars=word();
       for(let k=0;k<order.length-1;k++){
         if(k)tape.push(0);
         tape.push(1,'v'+k);vars[k].push('v'+k);
       }
       const head=tape.length;tape.push(0,b?1:0,...pad());goals++;
       prove(b?P.prime:P.composite,'divExit',tape,head,L,b?raw.labels.power:raw.labels.candidate,base,vars)
     }
     continue;
   }
   if(i===raw.labels.final){
     assert.equal(end,R);
     const tape=pad(),base=zeros(),vars=word();
     let head,goal=raw.labels.double;
     for(let k=0;k<limit(i);k++){
       if(k)tape.push(0);
       if(k===0||k===2){tape.push(1);continue}
       const tok='v'+k;
       if(k===1){
         tape.push(tok,1);head=tape.length-1;
         vars[2].push(tok);base[2]+=1;base[1]=2;
       }else{tape.push(1,tok);vars[k].push(tok)}
     }
     tape.push(...pad());goals++;prove(q,i,tape,head,0,goal,base,vars);continue
   }
   // For positive y, check the exact graph used by the cancellation induction
   // in the proof. Then symbolically check the exit on every remaining suffix.
   // The zero case is handled by the ordinary symbolic procedure below.
   if(i===raw.labels.flag){
     const {a,f,sx,left,sy,right,cut,finish,clear}=raw.special;
     assert.equal(q,a);assert.equal(end,L);assert.equal(order.slice(0,3),'rxy');
     const arc=(j,v,b,d,t)=>{assert.deepEqual(states[j][v],[b,d,t]);visited.add(2*j+v)};
     arc(a,1,1,R,f);arc(f,1,1,L,sy);
     arc(sy,1,0,R,right);arc(right,1,1,L,sx);arc(right,0,0,R,H);
     arc(sx,0,0,L,sx);arc(sx,1,0,L,left);
     arc(left,1,1,R,sy);arc(sy,0,0,R,sy);arc(left,0,0,L,cut);
     arc(cut,1,0,R,finish);arc(finish,0,0,R,finish);arc(finish,1,0,R,clear);arc(clear,1,0,R,clear);
     const tape=pad(),base=zeros(),vars=word(),head=tape.length;
     tape.push(0);
     for(let k=3;k<limit(i);k++){
       if(k>3)tape.push(0);
       tape.push(1,'v'+k);vars[k].push('v'+k);
     }
     tape.push(...pad());goals++;
     base[0]=5;base[1]=2;prove(clear,'cleanup',tape,head,R,raw.labels.next,base,vars);
   }
   const cases=i===raw.labels.flag?['zero']:end?['zero','positive']:['increment'];
   for(const kind of cases){
     const tape=pad(),base=zeros(),vars=word();
     let head,goal=y;
     for(let k=0;k<limit(i);k++){
       if(k)tape.push(0);
       const tok='v'+k;
       if(i===raw.labels.next&&'hap'.includes(order[k])){tape.push(1);continue}
       if(i===raw.labels.power&&kind==='zero'&&order[k]==='d'){tape.push(1);continue}
       if(k!==r){tape.push(1,tok);vars[k].push(tok);continue}
       if(!end){
         tape.push('front');head=tape.length;tape.push(1,'back');
         vars[k].push('front','back');
       }else{
         head=tape.length;tape.push(1);
         if(kind==='positive'){
           tape.push(tok,1);vars[k].push(tok);base[k]++;
           if(end>0)head+=2;
         }
       }
     }
     tape.push(...pad());
     if(!end){
       base[r]++;
       if(r===0||r===order.length-1)
         while(ins[goal]?.z===undefined&&ins[goal]&&pos(goal)===r){base[r]++;goal=ins[goal].y}
     }else if(y===i&&(r===0||r===limit(i)-1)&&z!=='H'){
       if(kind==='positive'){base[r]=1;vars[r]=[];tape[tape.indexOf('v'+r)]='drop'+r}
       goal=z;
     }else if(i===raw.labels.next&&kind==='zero'){
        vars[5]=vars[6];vars[6]=[];base[5]=2;base[6]=2;goal=raw.labels.prep;
     }else if(i===raw.labels.power&&kind==='zero'){
        vars[r]=vars[r+1];vars[r+1]=[];goal=raw.labels.candidate;
     }else if(kind==='zero')goal=z;
     else{
       base[r]--;
       if(fused[i]){
         assert.equal(ins[y].z,undefined);
         base[pos(y)]++;goal=ins[y].y
       }
     }
     goals++;prove(q,i,tape,head,0,goal,base,vars);
   }
 }
 return {rows:rows.length,raw:states.length,division,copyCases,goals,paths,splits,skips,edges,covered:visited.size,unused:states.flatMap((s,i)=>[0,1].filter(v=>s[v]&&!visited.has(2*i+v)).map(v=>[i,v,s[2]]))};
}


// Interval bounds. All arithmetic in the analytic bound is BigInt, scaled
// by S. For positive terms up() rounds up, plain division rounds down.

const S=10n**12n, up=(a,b)=>(a+b-1n)/b;
function root(x,k) {
 let lo=0n, hi=1n;
 while(hi**k<=x)hi*=2n;
 while(hi-lo>1n){const m=(lo+hi)/2n;if(m**k<=x)lo=m;else hi=m}
 return lo
}
function logU(x) {
 assert(x>=1n);
 // log(2) < .693148, log(2) > .693147. For 1 <= u < 2,
 // log u = 2 atanh z, z=(u-1)/(u+1), 0<=z<=1/3.
 let b=1n, t=0n;
 while(b*2n<=x){b*=2n;t++}
 let a=x-b,d=x+b,v=693148000000n*t;
 for(let j=1n;j<=25n;j+=2n)v+=up(2n*S*a**j,j*d**j);
 return v+1n; // tail < 2*(1/3)^27/(27*(1-1/9)) < 1/S.
}
function analytic() {
 let least=S, at;
 const n=256n;
 for(let q=2n;q<100n;q++){
   const Y=q*n*(n+q), X=2n*n*n*q;
   const yu=root(Y*S*S,2n)+1n, xu=root(X*S*S,2n)+1n;
   const score=(4n*Y*Y-X*X)*S*S/(2n*(4n*Y*yu+X*xu));
   const l=logU(q),logY=logU(Y);
   const main=q===2n?score-300000000000n:
      (score-3n*S-l*(q-2n))/(q-1n)+1414000000000n-1n;
   const H=7n*S+3n*l+logY+up(l*logY,693147000000n);
   const R=up(H*S,yu-1n)+up(26n*S+l,Y);
   const P=555000000000n+up(1575000000000n*S,root(Y*S**6n,6n));
   const gap=main-P-R;
   assert(score>2n*S||q===2n); // for the totient substitution, see note
   assert(gap>0n,'analytic margin q='+q);
   if(gap<least){least=gap;at=q}
 }
 return {cases:98,leastScaled:String(least),at:Number(at)};
}
// Finite product inequalities via integer lower/upper bounds on B log_2 p.
// 2^e (B+i)/B <= p < 2^e (B+i+1)/B, where B is a power of two.
function products(){
 const B=1024, N=255, limit=2*N*N;
 const composite=new Uint8Array(99*limit+2);
 composite[0]=composite[1]=1;
 for(let k=2;k*k<composite.length;k++)if(!composite[k])
    for(let j=k*k;j<composite.length;j+=k)composite[j]=1;
 const bits=Array.from({length:B+1},(_,i)=>
     (BigInt(B+i)**BigInt(B)).toString(2).length-1-10*B);
 let count=0,min=Number.MAX_SAFE_INTEGER,at=[];
 for(let q=2;q<100;q++){
   const lo=new Float64Array(limit+1),hi=new Float64Array(limit+1);
   let a=0,b=0;
   for(let j=1;j<=limit;j++){
     lo[j]=lo[j-1]+a;hi[j]=hi[j-1]+b;
     const p=q*j+1;
     if(!composite[p]){
       const e=31-Math.clz32(p),i=Math.floor((B*p)/(2**e))-B;
       a+=e*B+bits[i]; b+=e*B+bits[i+1]+1;
     }
   }
   for(let n=q+1;n<=N;n++){
     const gap=4*lo[n*(n+q)]-hi[2*n*n];
     assert(Number.isSafeInteger(gap)&&gap>=0,'product gap '+q+','+n);
     if(gap<min){min=gap;at=[q,n]}
     count++;
   }
 }
 return {count,min,at};
}

// Every packed state has both inputs defined for this construction.
function construct(){
 const raw=compile();
 const packed=fold(raw.states);
 const table=packed.rows;assert(table.every(row=>row[0]&&row[1]));
 const seen=new Set([0]);
 let halts=[];
 for(const j of seen)for(let v=0;v<=1;v++){
   const [b,d,t]=table[j][v];
   assert([0,1].includes(b)&&[-1,1].includes(d));
   assert(Number.isInteger(t)&&t>=-1&&t<table.length);
   if(t<0)halts.push([j,v]);else seen.add(t)
 }
 assert.equal(table.length,149);assert.equal(seen.size,table.length);
 assert.deepEqual(halts,[[145,0]]);
 const header='state,write_0,move_0,next_0,write_1,move_1,next_1';
 const fmt=([b,d,t])=>[b,d<0?'L':'R',t<0?'H':t];
 const csv=[header,...table.map((r,i)=>[i,...fmt(r[0]),...fmt(r[1])].join(','))].join('\n')+'\n';
 return {raw,packed,table,csv};
}
// Finite overapproximation of the register program. Each bit records
// positivity. Decrement of a positive counter allows either resulting sign.
function proveSigns({ins,labels,order}){
 const seen=ins.map(()=>new Set());
 const bit=k=>1<<order.indexOf(k);
 const mask=s=>[...s].reduce((v,k)=>v|bit(k),0);
 const work=[[labels.next,mask('rxn')]];
 for(const [i,s] of work){
   assert(seen[i]);if(seen[i].has(s))continue;
   seen[i].add(s);
   const {r,y,z,test}=ins[i];
   const pos=k=>!!(s&bit(k)), zero=ks=>assert.equal(s&mask(ks),0,'at '+i+' require zero '+ks);
   const go=(j,value=s)=>work.push([j,value]);
   if(i<34||i>43)zero('d');
   if(i===labels.prep){zero('a');assert(pos('q'));assert.equal(pos('h'),pos('p'))}
   if(i===labels.candidate){zero('h');if(pos('a'))assert(pos('n'))}
   if(i===labels.restore&&pos('a'))assert(pos('n')||pos('h'));
   if(i===labels.power)zero('d');
   if(i===labels.mul){assert(pos('q')&&pos('n')&&pos('h'))}
   switch(test){
     case 'next':
       zero('yhap');assert(pos('r')&&pos('x'));
       if(!pos('n')){go(z,s|mask('nq'));continue}
       break;
     case 'save':
       zero('ry');go(y,s|mask('xy'));continue;
     case 'addQ':
       assert(pos('q'));
       if(pos('n'))zero('h');
       go(pos('n')?y:z,s|bit('p'));continue;
     case 'prime':
       zero('h');assert(pos('n')&&pos('q')&&pos('p'));
       go(y);go(z);continue;
     case 'power':
       if(!pos('a')){go(z,(s&~bit('h'))|(pos('h')?bit('a'):0));continue}
       break;
     case 'addP':
       assert(pos('q')&&pos('n')&&pos('p'));go(y,s|bit('d'));continue;
     case 'flag':
       zero('ahp');if(!pos('y'))go(z);
       else {zero('r');go(y,(s&~bit('y'))|mask('rx'))}
       continue;
   }
   if(z===undefined)go(y,s|bit(r));
   else if(!pos(r))go(z);
   else {go(y);go(y,s&~bit(r))}
 }
 const counts=seen.filter(Boolean).map(set=>set.size);
 assert(counts.every(x=>x>0));
 return {instructions:counts.length,reachableSignPatterns:counts.reduce((a,b)=>a+b,0)}
}

// Fixed graph lower bound. A quotient assigns ONE packed state to each
// raw state. No assertion is made for machines with another representation.
function controllerMinimum(A,table){
 const N=A.length, ids=Array.from({length:N},(_,i)=>i);
 // An incompatible pair disagrees now or forces an incompatible pair
 // of successors on a jointly defined input.
 const bad=new Uint8Array(N*N);
 const different=(x,y)=>x[0]!==y[0]||x[1]!==y[1]||(x[2]<0)!==(y[2]<0);
 let changed;
 do{
   changed=false;
   for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(!bad[i*N+j]){
     for(const bit of [0,1]){
       const x=A[i][bit], y=A[j][bit]; if(!x||!y)continue;
       if(different(x,y)||(x[2]>=0&&bad[x[2]*N+y[2]])){
         bad[i*N+j]=bad[j*N+i]=1;changed=true;break;
       }
     }
   }
 }while(changed);
 const anchors=[28,37,38,41,42,46,47,50,51,64,69,72,73,74,76,81,82,83,84,90,96,104,105,106,108,109,113,114,115,116,117,122,124,125,127,142,152,153,154,160,161,172,177,178,188,189,194,195,197,198,199,207,208,209,210,216,219,220,221,222,224,225,231,235,236,238,239,241,21,27,32,43,129,196,226,48,49,68,103,77,85,86,92,93,107,4,130,223,0,2,5,7,9,11,13,14,16,17,18,19,20,133,134,135,141,150,217,227,25,229,243,23,102,230,244,24,94,26,34,36,54,57,136,138,139,140,58,112,55,118,162,179,78,242,52,70,126,173,206,234,237,88,91,95,151,132,149];
 assert.equal(new Set(anchors).size,147);
 let separated=0;
 for(const i of anchors)for(const j of anchors)if(i<j){
   assert(bad[i*N+j]);separated++;
 }
 // v is a direct representative map. All constraints on a block are
 // the union of the specified actions of its members. Existing members
 // already agree modulo v. Queue every newly forced successor equality.
 function identify(a,b,base){
   const v=base.slice(),rows=A.map(x=>x.slice(0,2));
   for(const k of ids)if(v[k]!==k)
     for(const bit of [0,1])rows[v[k]][bit]??=A[k][bit];
   const todo=[[a,b]];
   for(const [x,y] of todo){
     const i=v[x],j=v[y];if(i===j)continue;
     for(const bit of [0,1]){
       const u=rows[i][bit], t=rows[j][bit];
       if(!u)rows[i][bit]=t;
       else if(t){
         if(different(u,t))return null;
         if(u[2]>=0)todo.push([u[2],t[2]]);
       }
     }
     for(const k of ids)if(v[k]===j)v[k]=i;
   }
   return v;
 }
 let calls=0,deadEnds=0;
 function possible(v,R,K){
   calls++;
   const reps=R.map(i=>v[i]), saved=new Set(reps);
   assert.equal(saved.size,R.length);
   const free=ids.filter(i=>i===v[i]&&!saved.has(i));
   if(!free.length)return true;
   // Choose a block with few options. Early breaks only affect which
   // block is selected. Every option of the selected block is retained.
   const counts=free.map(i=>[i,reps.filter(j=>!bad[i*N+j])])
                    .sort((a,b)=>a[1].length-b[1].length);
   let best=Infinity,item,branches;
   for(const [a,opts] of counts){
     if(opts.length>=6&&best<=1)break;
     const choices=[];
     for(const b of opts){
       const w=identify(a,b,v);
       if(w&&new Set(reps.map(x=>w[x])).size===R.length)choices.push([w,R]);
       if(choices.length>=best)break;
     }
     if(choices.length<best){
       best=choices.length;item=a;branches=choices;
       if(best===0)break;
     }
   }
   // The only remaining possibility is a previously unnamed class.
   if(R.length<K)branches.push([v,[...R,item]]);
   if(!branches.length)deadEnds++;
   return branches.some(([w,T])=>possible(w,T,K));
 }
 assert.equal(possible(ids,anchors,148),false);
 const excluded={atMost:148,calls,deadEnds};
 calls=deadEnds=0;
 assert.equal(possible(ids,anchors,149),true);
 assert.equal(table.length,149);
 return {anchors:anchors.length,separated,excluded,quotientMinimum:149};
}

// Impose the following compatible identifications, including all their
// forced successor matches. The checker verifies the final map directly.
function fold(A){
 const N=A.length,pairs=[[132,67],[232,15],[151,6],[226,44],[98,24],[180,8],[246,206],[251,29],[163,3],[254,119],[52,1],[179,157]];
 const cls=A.map((_,i)=>i),tmp=A.map(a=>a.slice(0,2));
 for(const [a,b] of pairs){
  const u=cls[a],v=cls[b];if(u===v)continue;
  for(let k=0;k<2;k++){
   let x=tmp[u][k],y=tmp[v][k];if(!x)tmp[u][k]=y;else if(y){
    if(x[0]!==y[0]||x[1]!==y[1]||(x[2]<0)!==(y[2]<0))throw Error("merge conflict");
    if(x[2]>=0)pairs.push([x[2],y[2]]);
   }
  }
  for(let j=0;j<N;j++)if(cls[j]===v)cls[j]=u;
 }
 let t=A.map((_,i)=>tmp[cls[i]].map(x=>x?[x[0],x[1],x[2]<0?x[2]:cls[x[2]]]:null));
 const packed=reduce(t);
 return packed;
}

function verify(){
 const fs=require('node:fs');
 const {raw,packed,table,csv}=construct();
 const signs=proveSigns(raw),symbolic=check(raw,packed);
 assert.deepEqual(symbolic.unused,[]);
 assert.equal(symbolic.edges,432);
 assert.equal(symbolic.division.cases,14);
 const adjacent=require('node:path').join(__dirname,'Dirichlet_GRH_149.csv');
 const supplied=fs.existsSync(adjacent);
 if(supplied)assert.equal(fs.readFileSync(adjacent,'utf8').replace(/\r\n/g,'\n'),csv);
 const controller=controllerMinimum(raw.states,table);
 return {signs,adjacentCsvChecked:supplied,haltState:145,
         symbolic,controller,analytic:analytic(),products:products()};
}
module.exports={plan,fold,reduce,source,compile,construct,verify,check,proveSigns,controllerMinimum};
if(require.main===module){
 if(process.argv[2]==='--csv')process.stdout.write(construct().csv);
 else console.log(JSON.stringify(verify(),null,2));
}
