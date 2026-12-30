import CollatzUniformPrefixBound.Spine.Attenuation
import CollatzUniformPrefixBound.Spine.Concentration
import CollatzUniformPrefixBound.Spine.Joint

/-! Induction on the remaining weight. A path in the central band
leaves at least 1/20 of that weight. Choose the attenuation budget
after fixing the desired power k. -/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem residual {k i h j : ℕ} {z : Res h} {C : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : Typical i s) :
    ((i:ℝ)+1)^k * coeff h z t (i-s) (j+s) ≤ (20:ℝ)^k * C := by
  obtain ⟨hl,hu⟩ := hs
  have he : (i:ℝ)+1 ≤ 20 * (((i-s:ℕ):ℝ)+1) := by
    exact_mod_cast (show i+1 ≤ 20*(i-s+1) by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (by omega) (j+s) (by omega)) (by positivity)

private theorem inductive_step {i n k h j : ℕ} {z : Res h} {C B : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h) (hC : 0 ≤ C) (hB : 2*B ≤ C)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (hc : ((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n)
    (hd : ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
      (20:ℝ)^k * (∑ w ∈ S, prodDamp h z (t+2*n) j w) ≤ 4^n / 2) :
    ((i:ℝ)+1)^k * coeff h z (t+2*n) i j ≤ C := by
  let G := fun w : Word (2*n) => Typical i (wt w)
  let D := fun w : Word (2*n) => prodDamp h z (t+2*n) j w
  let F := fun w : Word (2*n) => D w * coeff h z t (i-wt w) (j+wt w)
  let A := ((i:ℝ)+1)^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : A * (∑ w ∈ univ.filter G, F w) ≤ C * (4^n / 2) := by
    have hg : ∀ w ∈ univ.filter G, wt w ≤ i := by
      intro w hw
      have hw' : Typical i (wt w) := (mem_filter.mp hw).2
      obtain ⟨_,hu⟩ := hw'
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hg) hC)
    change A * (∑ w ∈ univ.filter G, F w) ≤ C * (20^k * ∑ w ∈ univ.filter G, D w)
    simp only [mul_sum]
    refine sum_le_sum ?_
    intro w hw
    have hs := residual (z := z) t hi hij ih (wt w) (mem_filter.mp hw).2
    calc
      _ = D w * (A * coeff h z t (i-wt w) (j+wt w)) := mul_left_comm _ _ _
      _ ≤ D w * (20^k*C) := mul_le_mul_of_nonneg_left hs (prodDamp_nonneg _ _ _ _ _)
      _ = _ := by ring
  have he : A * (∑ w ∈ univ.filter (fun w => ¬ G w), F w) ≤ B * 4^n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hA) hc
    calc
      _ ≤ ∑ _w ∈ univ.filter (fun w => ¬ G w), (1:ℝ) :=
        sum_le_sum fun w _ => (mul_le_of_le_one_right
          (prodDamp_nonneg h z (t+2*n) j w) (coeff_le_one h z t (i-wt w) (j+wt w))).trans
            (prodDamp_le_one h z (t+2*n) j w)
      _ = _ := by simp [G]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_paths h z t i j n) hA).trans ?_
  change A * (∑ w, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not univ G F, mul_add]
  refine (add_le_add hh he).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ 4^n)]

/-- Polynomial decay of arbitrary order, uniformly in length, modulus
and the already exposed odd count. -/
theorem primitive_decay (k : ℕ) : PrimitiveDecay k := by
  obtain ⟨R,hR,hd⟩ := attenuation k
  obtain ⟨B,hB,hc⟩ := concentration k
  let C := ((R:ℝ)+1)^k + 2*B
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : 2*B ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,hC,?_⟩
  intro h z hz t i j hij
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 9*i/10
      obtain ⟨hout,hshort⟩ := hc i n rfl
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := inductive_step (z := z) (n := n) (k := k) a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') hout
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (hshort h z t j (by omega)).trans (by linarith only [hb,hB])
    · have hsmall : (i:ℝ)+1 ≤ (R:ℝ)+1 :=
        add_le_add (Nat.cast_le.mpr (by omega : i ≤ R)) le_rfl
      exact (mul_le_of_le_one_right (by positivity) (coeff_le_one h z t i j)).trans
        ((pow_le_pow_left₀ (by positivity) hsmall k).trans (le_add_of_nonneg_right (by positivity)))

end CollatzUniformPrefixBound
end
