// Independent finite comparisons for the formulas in the Lean draft.
// Run with Node. All histogram counts and hit counts use integer arithmetic.
import assert from 'node:assert/strict'
const bump = (m,k,v=1)=>m.set(k,(m.get(k)??0)+v)
function histogram(t){
  const Q=2**t, full=new Map(), restricted=new Map(), words=new Map()
  for(let a=1; a<=3*Q; a++){
    let u=a,h=0
    for(let i=0;i<t;i++){
      const b=u%2
      h+=b
      u=(u*(1+2*b)+b)/2
    }
    const p=3**h, x=(Q*(u%(3*p))+p)%(3*p), key=h+','+x
    bump(full,key)
    if(a%3===2)bump(restricted,key)
  }
  for(let mask=0;mask<Q;mask++){
    let Y=0,h=0
    for(let j=0;j<t;j++){
      const b=(mask>>j)&1
      Y=2*Y+b*3**h
      h+=b
    }
    bump(words,h+','+Y%(3*3**h))
  }
  assert.deepEqual(words,restricted)
  const expected=new Map()
  for(const [key,c] of words){
    const [h,x]=key.split(',').map(Number), p=3**h
    for(let i=0;i<3;i++)bump(expected,h+','+(x+i*p)%(3*p),c)
  }
  assert.deepEqual(expected,full)
  let delta=0,absolute=0
  for(const [key,n] of full){
    const d=3*(words.get(key)??0)-n
    delta+=Math.max(d,0)
    absolute+=Math.abs(d)
  }
  assert.equal(absolute,2*delta)
  return delta
}
function hit(D,n){
  const z=(D-n%D)%D
  return +(D<=14*z && 14*z<=13*D)
}
function verify(r){
  const d=Math.floor(9*r/10), D=3**(r+1)
  let tested=0,zero=0
  // Enumerate the actual reverse bitstrings, grouping by all pair counts.
  for(let a=1;a<D;a++)if(a%3!==0){
    tested++
    const direct=Array(d+1).fill(0)
    for(let w=0;w<4**d;w++){
      let m=0,c=1
      for(let j=0;j<d;j++){
        m+=hit(D,a*c*4**(d-j-1))
        const b=(w>>(2*j))&3
        c*=b===0?1:b===3?9:3
      }
      direct[m]++
    }
    let states=new Map([[0,1]])
    for(let j=d;j>0;j--){
      const next=new Map()
      for(const [key,c] of states){
        const A=Math.floor(key/(d+1)), m=key%(d+1)+hit(D,(a*3**A)%D*4**(j-1))
        for(let l=0;l<=2;l++)bump(next,(A+l)*(d+1)+m,c*(l===1?2:1))
      }
      states=next
    }
    const bins=Array(d+1).fill(0)
    for(const [key,c] of states)bins[key%(d+1)]+=c
    assert.deepEqual(direct,bins)
    zero=Math.max(zero,bins[0])
  }
  console.log({r,d,tested,maxZeroHits:zero,words:4**d})
}
console.log('positive excess at depths 0 to 17',Array.from({length:18},(_,t)=>histogram(t)))
for(let r=1;r<=6;r++)verify(r)
