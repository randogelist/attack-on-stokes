/- Adapted from Level.Descent.Coupling.Deadline by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Descent
public import FrozenDescent.Coupling.Reduction
public import FrozenDescent.Coupling.Potential
public import FrozenDescent.Coupling.Fees
public import FrozenDescent.Coupling.ShortPair

/-!
# A common parity history in logarithmic time

For every positive width D at most 2^L we find a residue class
on which the entire block coalesces after at most 2^97 L shortcut
steps with identical odd counts.
-/

@[expose] public section
namespace Fuse.Linear
open CollatzPosDens.Level.FixedTime

theorem logarithmic {D L : ℕ} (hl : 0 < L) (hd : 0 < D) (hD : D ≤ 2^L) :
    ∃ B z n, n ≤ 2^97*L ∧ Flight (initial D) 0 n B z ∧ B.card = 1 := by
  obtain ⟨a,s⟩ := choose_scale hl
  have pair : PairBound := short_pairs holding fee_sum
  obtain ⟨f,pf⟩ := potential_exists s (fee_interval s)
  obtain ⟨A,x,m,hm,hf,he,ht⟩ := thin s pair hd hD
  obtain ⟨B,z,n,hn,hg,hb⟩ := finish_thin s pf he ht
  exact ⟨B,z,m+n,by omega,hf.trans hg,hb⟩

theorem joint {D L : ℕ} (hl : 0 < L) (hd : 0 < D) (hD : D ≤ 2^L) :
    ∃ n r q y : ℕ, n ≤ 2^97*L ∧ r < 2^n ∧ q ≤ n ∧
      ∀ i : ℕ, i < D → ∀ w : ℕ, 0 < r + 2^n * w + i →
        collatz^[n + q] (r + 2^n*w+i) = y + 3^q*w ∧
        collatzAccel^[q] (oddPart (r + 2^n*w+i)) = oddPart (y + 3^q*w) := by
  obtain ⟨B,z,n,hn,hf,hb⟩ := logarithmic hl hd hD
  obtain ⟨r,q,y,hr,hq,hw⟩ := realize hf hb
  exact ⟨n,r,q,y,hn,hr,hq,hw⟩

end Fuse.Linear
end
