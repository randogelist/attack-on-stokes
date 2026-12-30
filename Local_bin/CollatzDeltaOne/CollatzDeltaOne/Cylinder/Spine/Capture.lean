import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Cut

/-! A positive cofinal inverse weight on one ternary cylinder suffices.
The existing residue theorem supplies a successful start in that cylinder.
Two extra ternary digits keep this start away from the exceptional pair
1 and 2, so the cut through the inverse tree at 4 applies directly. -/

namespace CollatzDeltaOne.Cylinder

open Filter Topology Inverse

set_option autoImplicit false

theorem layer_in_cylinder (y q : ℕ) :
    ∃ z s : ℕ, 0 < z ∧ z % 3^q = y % 3^q ∧ z ∈ layer s := by
  let m := (3 : ℕ)^q
  let a := y % m + 3*m
  have hm : 0 < m := by unfold m; positivity
  have hr : y % m < m := Nat.mod_lt _ hm
  have ha : a < 9*m := by unfold a; omega
  have hs : (3 : ℕ)^(q+2) = 9*m := by
    unfold m
    rw [pow_add]
    ring
  obtain ⟨z,hz,_,he⟩ :=
    CollatzAP.odd_meets_ternary_residue (q+2) a 1 (by decide)
  rw [hs, Nat.mod_eq_of_lt ha] at he
  have hlarge : 3 ≤ z := by
    have hu := Nat.mod_le z (9*m)
    rw [he] at hu
    unfold a at hu
    omega
  have hres : z % m = y % m := by
    have hd : z = y % m + (3 + 9*(z/(9*m))) * m := by
      calc
        z = z % (9*m) + (9*m) * (z/(9*m)) := (Nat.mod_add_div z _).symm
        _ = _ := by rw [he]; unfold a; ring
    rw [hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have ht : CollatzAP.Terminates z :=
    CollatzAP.terminates_of_meets (CollatzAP.meets_symm hz) ⟨0,rfl⟩
  have hp : CollatzDensity.Predecessor 1 z :=
    ⟨by omega, (CollatzDensity.terminates_iff_ordinary z).mp ht⟩
  rcases (mem_success_iff z).mp hp with h | h | ⟨s,h⟩
  · omega
  · omega
  · exact ⟨z,s,by omega,hres,h⟩

/-- The weight of one residue class on the actual layer at 4. -/
noncomputable def captured (q a s : ℕ) : ℝ :=
  ∑ z ∈ (layer s).filter (fun z => z % 3^q = a % 3^q), factor s z

theorem captured_pos (q a : ℕ) : ∃ s, 0 < captured q a s := by
  obtain ⟨z,s,_,hr,hz⟩ := layer_in_cylinder a q
  refine ⟨s, ?_⟩
  have hp : 0 < factor s z := by unfold factor; positivity
  unfold captured
  exact hp.trans_le (Finset.single_le_sum (f := factor s)
    (fun n _ => factor_nonneg _ _) (Finset.mem_filter.mpr ⟨hz,hr⟩))

def Holds (q a : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y % 3^q = a % 3^q →
    ∀ᶠ k : ℕ in atTop, (1:ℝ)/14 ≤ atNode (2*k) y

private theorem synchronize (S : Finset ℕ) (p : ℕ → ℕ → Prop)
    (h : ∀ n ∈ S, ∀ᶠ k in atTop, p n k) :
    ∀ᶠ k in atTop, ∀ n ∈ S, p n k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    have hs := ih (fun n hn => h n (Finset.mem_insert.mpr (Or.inr hn)))
    have hx := h x (Finset.mem_insert_self _ _)
    filter_upwards [hs,hx] with k hk h'x
    intro n hn
    rcases Finset.mem_insert.mp hn with he | hm
    · subst n; exact h'x
    · exact hk n hm

theorem captured_bound {q a : ℕ} (h : Holds q a) (s : ℕ)
    {A : ℝ} (ha : Tendsto mass atTop (𝓝 A)) :
    captured q a s * (1/14) ≤ 4*A := by
  let S := (layer s).filter (fun z => z % 3^q = a % 3^q)
  have he := synchronize S (fun n k => (1:ℝ)/14 ≤ atNode (2*k) n)
    (fun n hn => h n (layer_positive (Finset.mem_filter.mp hn).1)
      (Finset.mem_filter.mp hn).2)
  apply lower_of_frequent ha
  intro ε hε
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨k,hk,hall⟩ := ((eventually_ge_atTop N).and he).exists
  refine ⟨s+2*k, by omega, (sub_le_self _ hε.le).trans ?_⟩
  rw [cut]
  change (∑ z ∈ S, factor s z) * (1/14) ≤ _
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ z ∈ S, factor s z * atNode (2*k) z :=
      Finset.sum_le_sum (fun z hz =>
        mul_le_mul_of_nonneg_left (hall z hz) (factor_nonneg _ _))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (show S ⊆ layer s from Finset.filter_subset _ _)
      intro n _ _
      apply mul_nonneg (factor_nonneg _ _)
      unfold atNode
      exact Finset.sum_nonneg fun m _ => factor_nonneg _ _

end CollatzDeltaOne.Cylinder
