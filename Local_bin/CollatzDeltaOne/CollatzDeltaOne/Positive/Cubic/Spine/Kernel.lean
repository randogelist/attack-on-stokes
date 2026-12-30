import CollatzDeltaOne.Positive.Cubic.Spine.Trim
import CollatzDeltaOne.Positive.Cubic.Spine.Packing
import CollatzDeltaOne.Positive.Cubic.Spine.Bounds

noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def point {n : ℕ} (u : Word n) (y : ℕ) : ℕ :=
  (2^n*y - offset u) / (3^wt u)

def charge {n : ℕ} (u : Word n) : ℝ := (3:ℝ)^(wt u) / 2^n

def atoms (n y : ℕ) : Finset (Word n) :=
  univ.filter (fun u => survives u ∧ legal u y)

def K (n : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ u ∈ atoms n y, charge u * f (point u y)

theorem point_spec {n y : ℕ} {u : Word n} (hy : 0 < y) (hu : legal u y) :
    0 < point u y ∧ parityWord n (point u y) = u ∧
    2^n*y = 3^wt u * point u y + offset u := by
  obtain ⟨x,hx,he,hp⟩ := (legal_iff u hy).mp hu
  have ha := parityWord_affine n x
  rw [he,hp] at ha
  have hd : point u y = x := by
    unfold point
    rw [ha, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left x (by positivity : 0 < (3 : ℕ)^wt u)
  rw [hd]
  exact ⟨hx,hp,ha⟩

theorem mem_atoms {n y : ℕ} {u : Word n} :
    u ∈ atoms n y ↔ survives u ∧ legal u y := by simp [atoms]

-- Within a fixed weight the affine identity turns the offset bound into
-- a bound on the span of the points. Their parity words separate them.
private theorem K_weight_bound {n q y : ℕ} (hy : 0 < y) (hq : 20*q ≤ n)
    (f : ℕ → ℝ) (hp : ∀ z : ℕ, f (z % 3^q) = f z) (h : ℕ) :
    (∑ u ∈ (atoms n y).filter (fun u => wt u = h), charge u * f (point u y)) ≤
      9 * 3^32 * cylMean q (fun z => |f z|) := by
  let s := (atoms n y).filter (fun u => wt u = h)
  change (∑ u ∈ s, charge u * f (point u y)) ≤ _
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, sum_empty]
    unfold cylMean
    exact mul_nonneg (by positivity)
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hm (u : Word n) (hu : u ∈ s) : (survives u ∧ legal u y) ∧ wt u = h := by
    obtain ⟨ha, he⟩ := mem_filter.mp hu
    exact ⟨mem_atoms.mp ha, he⟩
  have he (u : Word n) (hu : u ∈ s) : 2^n*y = 3^h * point u y + offset u := by
    rw [← (hm u hu).2]
    exact (point_spec hy (hm u hu).1.2).2.2
  have hi : Set.InjOn (fun u : Word n => point u y) (↑s : Set (Word n)) := by
    intro u hu v hv huv
    have hu' := (point_spec hy (hm u hu).1.2).2.1
    have hv' := (point_spec hy (hm v hv).1.2).2.1
    exact hu'.symm.trans ((congrArg (parityWord n) huv).trans hv')
  have hspan : ∀ u ∈ s, ∀ v ∈ s,
      3^h * point u y ≤ 3^h * point v y + (8 * 3^32) * 2^n := by
    intro u hu v hv
    calc
      _ ≤ 3^h * point u y + offset u := Nat.le_add_right _ _
      _ = 2^n*y := (he u hu).symm
      _ = 3^h * point v y + offset v := he v hv
      _ ≤ _ := Nat.add_le_add le_rfl (offset_bound v (hm v hv).1.1)
  obtain ⟨u, hu⟩ := hs
  have hd := digit_bound u (hm u hu).1.1 hq
  rw [(hm u hu).2] at hd
  unfold cylMean
  calc
    _ ≤ ∑ v ∈ s, (3 : ℝ)^h / 2^n * |f (point v y % 3^q)| := by
      refine sum_le_sum ?_
      intro v hv
      rw [charge, (hm v hv).2, hp]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := packing s (fun v => point v y) n h q hi hspan hd f

theorem K_bound {n q y : ℕ} (hy : 0 < y) (hq : 20*q ≤ n)
    (f : ℕ → ℝ) (hp : ∀ z : ℕ, f (z % 3^q) = f z) :
    K n f y ≤ 9 * 3^32 * ((n:ℝ)+1) * cylMean q (fun z => |f z|) := by
  calc
    K n f y = ∑ h ∈ range (n+1), ∑ u ∈ (atoms n y).filter (fun u => wt u = h),
        charge u * f (point u y) := by
      unfold K
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro u _
      have hu : wt u ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (wt_le u))
      rw [sum_eq_single_of_mem (wt u) hu]
      · rw [if_pos rfl]
      · intro h _ hne
        exact if_neg (Ne.symm hne)
    _ ≤ ∑ _h ∈ range (n+1), 9 * 3^32 * cylMean q (fun z => |f z|) :=
      sum_le_sum fun h _ => K_weight_bound hy hq f hp h
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      ac_rfl

end CollatzDeltaOne.Positive.Cubic
end
