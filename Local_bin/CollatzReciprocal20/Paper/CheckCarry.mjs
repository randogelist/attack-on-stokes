// Exhaustive checks for the fixed-window argument on ranks 1 through 6.
// Record decoding is compared across different starts and frequencies
// at a fixed modulus. These finite checks give no asymptotic conclusion.
import assert from 'node:assert/strict'

let paths = 0, steps = 0, early = 0, windows = 0, clean = 0, matched = 0
let greatest = 0
for (let r = 1; r <= 6; r++) {
  const D = 3 ** (r+1), d = Math.floor(9*r/10)
  const center = n => {
    const v = (D - n%D)%D
    return 2*v <= D ? v : v-D
  }
  const residues = new Map()
  for (let a = 1; a < D; a++) if (a%3 !== 0) {
    for (let w = 0; w < 4**d; w++) {
      paths++
      const x = [], b = [], carry = []
      let H = 0, e = 1
      for (let j = 0; j < d; j++) {
        const pair = (w >> (2*j)) & 3
        b[j] = (pair & 1) + (pair >> 1)
        x[j] = center(a*e*4**(d-j-1))
        if (14*Math.abs(x[j]) >= D) H++
        e *= 3**b[j]
      }
      let nz = 0
      for (let j = 0; j+1 < d; j++) {
        steps++
        const m = (4*x[j+1] - 3**b[j]*x[j])/D
        assert.ok(Number.isInteger(m) && Math.abs(m) <= 6)
        greatest = Math.max(Math.abs(m), greatest)
        if (m !== 0) {
          nz++
          assert.ok(Math.max(Math.abs(x[j]), Math.abs(x[j+1]))*14 >= D)
          if (x[j]%4 === 0) {
            early++
            assert.equal(Math.abs(m), 4)
            assert.equal(b[j], 2)
            assert.ok(9*Math.abs(x[j]) >= 2*D)
          }
        }
        carry.push(m)
      }
      assert.ok(nz <= 2*H)
      // Every admissible pair (M,L) on the shortfall event.
      for (let M = H+1; M <= d; M++) for (let L = 1; M*(L+1) <= d; L++) {
        windows++
        let found = false
        for (let i = 0; i < M; i++) {
          const u = i*(L+1)
          if (carry.slice(u,u+L).every(m => m === 0)) found = true
        }
        assert.ok(found)
      }
      for (let u = 0; u+1 < d; u++) {
        let s = 0, allzero = true, code = 1, rec = 1
        for (let j = u; j+1 < d; j++) {
          s += b[j]
          // Leading 1 preserves the length. At these ranks g <= 4.
          code = code*3 + b[j]
          rec = rec*13 + carry[j]+6
          assert.ok(rec < 100000)
          const g = j+1-u, t = 4**g, k = code*100000 + rec
          const v = ((x[u]%t)+t)%t
          if (residues.has(k)) {
            matched++
            assert.equal(residues.get(k), v)
          } else residues.set(k,v)
          if (carry[j] !== 0) allzero = false
          if (allzero) {
            clean++
            assert.equal(t*x[j+1], 3**s*x[u])
            if (j+2 < d && carry[j+1] !== 0 && x[j+1]%4 === 0 && x[u] !== 0)
              assert.ok(4**g <= 3**(s+1))
          }
        }
      }
    }
  }
}
console.log({paths,steps,early,windows,clean,matched,greatest})
let C = Array(31).fill(1n)
for (let t = 0; t <= 256; t++) {
  for (let j = 0; j <= 30; j++) assert.ok(2n**BigInt(t)*C[j] <= 24n**BigInt(j)*3n**BigInt(t))
  C = C.map((v,j) => j === 0 ? 1n : v+12n*C[j-1])
}
console.log('Record budget inequalities passed for 0 <= t <= 256 and 0 <= J <= 30')
