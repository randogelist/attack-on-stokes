// Recompute the r9 arithmetic table using exact integer cross-products.
// No Lean module reads this table. It supplies no trusted proof inputs.
const R = (n, d = 1) => [BigInt(n), BigInt(d)]
const pow = ([n,d], k) => [n ** BigInt(k), d ** BigInt(k)]
const mul = (...xs) => xs.reduce(([n,d],[m,e]) => [n*m,d*e], R(1))
const sub = ([n,d],[m,e]) => [n*e-m*d,d*e]
const rows = ['group\tcomparison\tleft_cross_product\tright_cross_product\tdifference\tmax_bits']
function check(group, label, [n,d], [m,e], equal = false) {
  if (d <= 0n || e <= 0n) throw Error('nonpositive denominator')
  const l = n*e, r = m*d
  if (equal ? l !== r : l >= r) throw Error('false comparison: '+label)
  const bits = x => (x < 0n ? -x : x).toString(2).length
  rows.push([group,label,l,r,r-l,Math.max(bits(l),bits(r))].join('\t'))
}
const A=R(985,576), B=R(122,113), r=R(1561,1152), c=R(6092,1807), q=R(764,757), u=R(335,317)
check('parity','3^3 < A^6 B',pow(R(3),3),mul(pow(A,6),B))
check('parity','B^7 < A',pow(B,7),A)
check('parity','r^4 < c',pow(r,4),c)
check('parity','c^4 < 2^7 q',pow(c,4),mul(pow(R(2),7),q))
check('parity','q^6 < u',pow(q,6),u)
check('parity','u^5 q^3 < r',mul(pow(u,5),pow(q,3)),r)
const w=R(3,2)
check('tilt','(5/2)^7 < 2^7 w^4',pow(R(5,2),7),mul(pow(R(2),7),pow(w,4)))
check('tilt','(5/2)^2 < (3/4) 2^2 w^4',pow(R(5,2),2),mul(R(3,4),pow(R(2),2),pow(w,4)))
check('tilt','3^5 < 2^8',pow(R(3),5),pow(R(2),8))
check('tilt','3^4 < 2^7',pow(R(3),4),pow(R(2),7))
const k=R(101,100), d=R(199,200)
check('tilt','(19/20)^6 < k (9/10)^3',pow(R(19,20),6),mul(k,pow(R(9,10),3)))
check('tilt','(21/20)^6 < k (11/10)^3',pow(R(21,20),6),mul(k,pow(R(11,10),3)))
check('tilt','k^6 (9/10) < d^4',mul(pow(k,6),R(9,10)),pow(d,4))
check('tilt','k^6 < d^4 (11/10)',pow(k,6),mul(pow(d,4),R(11,10)))
check('tilt','d < (999/1000)^5',d,pow(R(999,1000),5))
check('tilt','8/25 < (4/5)^5',R(8,25),pow(R(4,5),5))
check('tilt','4/5 < (19/20)^4',R(4,5),pow(R(19,20),4))
check('tilt','1 < 10 (8/25)^2',R(1),mul(R(10),pow(R(8,25),2)))
check('tilt','(21/20)^4 < 5/4',pow(R(21,20),4),R(5,4))
check('tilt','(5/4)^5 < 10',pow(R(5,4),5),R(10))
const g=R(5001,100000)
const gap=sub(sub(mul(R(21,43),sub(R(1),R(1,524288))),R(5004,100000)),R(231,527))
check('identity','parity slack = 36784329/37127782400000',gap,R(36784329,37127782400000),true)
check('identity','1 - 20g = -1/5000',sub(R(1),mul(R(20),g)),R(-1,5000),true)
check('identity','1/20 - g = -1/100000',sub(R(1,20),g),R(-1,100000),true)
check('identity','2r - 1 = A',sub(mul(R(2),r),R(1)),A,true)
check('identity','5004/100000 - 3/100000 = g',sub(R(5004,100000),R(3,100000)),g,true)
if (rows.length !== 26) throw Error('incomplete table')
console.log(rows.join('\n'))
