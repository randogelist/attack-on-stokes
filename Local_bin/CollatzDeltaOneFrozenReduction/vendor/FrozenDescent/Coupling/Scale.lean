/- Adapted from Level.Descent.Coupling.Scale by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters
import all FrozenDescent.Coupling.Ties
import all FrozenDescent.Coupling.Packing

/-!
# Choice of the scale and the cost of clearing an equal-count pair
-/

@[expose] public section

namespace Fuse.Linear
open Finset

theorem choose_scale {L : ℕ} (hl : 0 < L) : ∃ a, Scale L a := by
  let a := Nat.log 2 L / 512 + 1
  have h := Nat.log_lt_self 2 hl.ne'
  refine ⟨a,hl,by unfold a; omega,by unfold a; omega,?_,?_⟩
  · exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) L).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  · by_cases ha : a = 1
    · exact Or.inl ha
    right
    apply le_trans _ (Nat.pow_log_le_self 2 hl.ne')
    apply Nat.pow_le_pow_right (by decide)
    unfold a at *
    omega

theorem initial_levels (D : ℕ) : Levels (initial D) 0 := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact le_rfl

theorem mass_budget {L a : ℕ} (sc : Scale L a) {m : ℝ}
    (hm : m/(2^46*L) ≤ 2^96*L) : m ≤ 2^(1200*a) := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast sc.pos
  have h := (div_le_iff₀ (by positivity : 0 < 2^46*(L:ℝ))).mp hm
  have hl : (L:ℝ) ≤ 2^(512*a) := by exact_mod_cast sc.upper
  calc
    m ≤ (2:ℝ)^96*L*(2^46*L) := h
    _ ≤ 2^96*2^(512*a)*(2^46*2^(512*a)) := by gcongr
    _ = (2:ℝ)^(96+512*a+(46+512*a)) := by rw [pow_add _ (96+512*a),pow_add _ 96,pow_add _ 46]
    _ ≤ 2^(1200*a) := pow_le_pow_right₀ (by norm_num) (by have := sc.one; omega)

theorem clear_equal {L a : ℕ} (sc : Scale L a) {A : SetP} {x : ℝ}
    (hv : Valid A x) (hm : mass A x ≤ 2^(1200*a)) (ht : Tied A) :
    ∃ B z n, n ≤ 2^15*a ∧ Flight A x n B z ∧ B.card < A.card := by
  obtain ⟨p,hp,q,hq,he,hne⟩ := ht
  have hval (r : Pt) (hr : r ∈ A) : v x r ≤ ((2^(2400*a):ℕ):ℝ) := by
    have hs : Real.sqrt (v x r) ≤ mass A x :=
      single_le_sum (f := fun i => Real.sqrt (v x i)) (fun _ _ => Real.sqrt_nonneg _) hr
    have hb := (Real.sqrt_le_iff.mp (hs.trans hm)).2
    rw [← pow_mul,show 1200*a*2=2400*a by omega] at hb
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hb
  have hpq := same_count_le he (hval p hp) (hv q hq)
  have hqp := same_count_le he.symm (hval q hq) (hv p hp)
  have hd : Nat.dist p.2 q.2 ≤ 2^(2400*a) := by unfold Nat.dist; omega
  obtain ⟨n,hn,meet⟩ := bounded_meet (4 * (2400*a)) he (four_rounds hd)
  obtain ⟨B,z,i,hi,hf,hc⟩ := meet.execute hp hq hne x
  exact ⟨B,z,i,by have := sc.one; omega,hf,hc⟩

end Fuse.Linear

end
