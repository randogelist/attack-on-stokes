import OddZeta.Uniform10r3.Spine.ShiftLimit
import OddZeta.Uniform10r3.Spine.MatchSpan
import OddZeta.Uniform10r3.Spine.TuplePrimitive
import OddZeta.Uniform10r3.Spine.RaiseAll
import OddZeta.Uniform10r3.Spine.Lift

/-! Transport on the region where the first boundary vanishes at infinity. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def Fits (r t : ℕ) (v : Multiset ℕ) : Prop :=
  ∃ L : DualP, IsOddP L ∧ FiniteP L ∧ Tests L (tupleA r (M t) v) ∧
    ∀ P : Poly, P.natDegree ≤ 2*(r + width r) → Matches r t (tupleG r t v) L P

def premul (L : DualP) (P : Poly) : DualP where
  toFun Q := L (P*Q)
  map_add' Q R := by rw [mul_add, map_add]
  map_smul' c Q := by
    change L (P * (c • Q)) = c • L (P * Q)
    rw [mul_smul_comm, map_smul]

theorem premul_odd (L : DualP) (P : Poly) (ho : IsOddP L)
    (hp : P.comp (-Polynomial.X) = P) : IsOddP (premul L P) := by
  intro Q
  have hh := ho (P*Q)
  rw [Polynomial.mul_comp, hp] at hh
  exact hh

theorem premul_finite (L : DualP) (P : Poly) (hf : FiniteP L) :
    FiniteP (premul L P) := by
  obtain ⟨Q, hq, hk⟩ := hf
  refine ⟨Q,hq,fun R => ?_⟩
  change L (P * (Q * R)) = 0
  rw [mul_left_comm, hk]

theorem tuple_match_self (r t : ℕ) (v : Multiset ℕ) (hv : ∀ b ∈ v, b ≤ M t)
    (hc : v.card = cutoff r) (hb : r*M t+r < v.sum) (h3 : 3 ≤ r)
    (L : DualP) (ha : Tests L (tupleA r (M t) v)) :
    Matches r t (tupleG r t v) L (tupleA r (M t) v) := by
  have hz : L (tupleA r (M t) v) = 0 := by
    simpa only [Polynomial.one_comp, mul_one] using ha 1
  unfold Matches
  rw [hz, mul_zero, ← neg_zero, ← tupleT_vanish r t v hv h3]
  refine partialTest_shift r t _ _ (tupleT_smooth r t v hv) ?_ (tupleT_decay r t v hv hb)
  intro x hx
  unfold tupleT tested
  rw [mul_sub, tupleG_shift r t v hv hc x hx]

theorem matches_move (r t b : ℕ) (v : Multiset ℕ)
    (hb : b + 1 ≤ M t) (hv : ∀ j ∈ v, j ≤ M t) (U L : DualP)
    (hl : ∀ Q : Poly, U (sqFactor (↑(b+1:ℕ):ℝ) * Q) = L Q) (P : Poly) :
    Matches r t (tupleG r t ((b+1) ::ₘ v)) U (sqFactor (↑(b+1:ℕ):ℝ) * P) ↔
      Matches r t (tupleG r t (b ::ₘ v)) L P := by
  unfold Matches
  rw [hl]
  have he : partialTest r t (tested (tupleG r t ((b+1) ::ₘ v)) (sqFactor (↑(b+1:ℕ):ℝ) * P)) =
      partialTest r t (tested (tupleG r t (b ::ₘ v)) P) := by
    apply partialTest_congr
    intro x hx
    unfold tested
    have hs : (sqFactor (↑(b+1:ℕ):ℝ)).eval (-x) = (sqFactor (↑(b+1:ℕ):ℝ)).eval x := by
      simp only [sqFactor, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, neg_sq]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hs, ← mul_sub, ← mul_assoc,
      tupleG_step r t b v hb hv x hx]
  rw [he]

theorem fits_step (r t : ℕ) (h3 : 3 ≤ r) (b : ℕ) (v : Multiset ℕ)
    (hb : b+1 ≤ M t) (hv : ∀ j ∈ v, j ≤ M t) (hc : v.card+1 = cutoff r)
    (hs : r*M t+r < b + v.sum) : Fits r t ((b+1) ::ₘ v) ↔ Fits r t (b ::ₘ v) := by
  let W := (b+1) ::ₘ v
  let A := tupleA r (M t) W
  let A' := tupleA r (M t) (b ::ₘ v)
  let c : ℝ := ↑(b+1:ℕ)
  have he : sqFactor c * A' =
      A * ((Polynomial.X + Polynomial.C (1/2:ℝ))^2 - Polynomial.C ((c-1/2)^2)) :=
    endpoint_algebra r (M t) b v
  have hW : ∀ j ∈ W, j ≤ M t := by
    intro j hj
    rcases Multiset.mem_cons.mp hj with h|h
    · rw [h]; exact hb
    · exact hv j h
  have hsum : r*M t+r < W.sum := by rw [show W = (b+1) ::ₘ v from rfl, Multiset.sum_cons]; omega
  have hcard : W.card = cutoff r := by simpa only [W, Multiset.card_cons] using hc
  have hd : A.natDegree = 2*(r+width r)+2 := by
    unfold A
    rw [tupleA_degree, hcard]
    unfold cutoff
    omega
  have hx : A.nextCoeff ≠ 0 := by
    unfold A
    rw [tupleA_next]
    have hl : (r:ℝ)*(M t:ℝ)+r < (W.sum:ℝ) := by exact_mod_cast hsum
    linarith
  have h0 : A.eval c = 0 := by
    unfold A W c
    rw [tupleA_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul]
  have hn : A.eval (-c) ≠ 0 := tupleA_neg_ne_zero r (M t) (b+1) W (by omega) hb
  have hg : SmoothTail r t (tupleG r t W) := tupleG_smooth r t W hW
  constructor
  · rintro ⟨U,hu,hf,ha,hm⟩
    let L := premul U (sqFactor c)
    have ho : IsOddP L := by
      apply premul_odd U _ hu
      simp only [sqFactor, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.C_comp, neg_sq]
    have ht : Tests L A' := by
      intro H
      change U (sqFactor c * (A' * H.comp ((Polynomial.X + Polynomial.C (1/2:ℝ))^2))) = 0
      rw [← mul_assoc, he, mul_assoc]
      have h := ha ((Polynomial.X - Polynomial.C ((c-1/2)^2))*H)
      rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp] at h
      exact h
    refine ⟨L, ho, premul_finite U _ hf, ht, ?_⟩
    intro P hP
    apply (matches_move r t b v hb hv U L (fun _ => rfl) P).mp
    apply match_down (agreement r t (tupleG r t W) U hg) (r+width r) A
      (tuple_match_self r t W hW hcard hsum h3 U ha) hd hx (match_even r t (tupleG r t W) U hu) hm
    have hd2 : (sqFactor c).natDegree ≤ 2 := by
      unfold sqFactor
      apply (Polynomial.natDegree_sub_le_iff_left (by simp : (Polynomial.C (c^2)).natDegree ≤ 2)).mpr
      simp
    exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hd2 hP).trans (by omega))
  · rintro ⟨L,ho,hf,ha,hm⟩
    obtain ⟨U,hu,huf,hua,hl⟩ := lift_tests L A A' c ho hf ha h0 hn he
    refine ⟨U,hu,huf,hua,?_⟩
    refine match_up (agreement r t (tupleG r t W) U hg) (r+width r) A c
      (tuple_match_self r t W hW hcard hsum h3 U hua) hd h0 hn (match_even r t (tupleG r t W) U hu) ?_
    intro P hP
    exact (matches_move r t b v hb hv U L hl P).mpr (hm P hP)

end UniformOddZeta
