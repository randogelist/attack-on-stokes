import CollatzUniformPrefixBound.Spine.Energy

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def layer (a b h i : ℕ) :=
  cyclicConv (pMass a b h (h-i)) (sMass a h i (h-i))

theorem conv_mass {α β : Type} {h : ℕ} (S : Finset α) (T : Finset β)
    (f : α → Res h) (g : β → Res h) (x : Res h) :
    cyclicConv (massAt S f) (massAt T g) x =
      ∑ v ∈ T, ∑ u ∈ S, if f u + g v = x then (1:ℝ) else 0 := by
  calc
    _ = ∑ u ∈ S, massAt T g (x - f u) := by
      unfold cyclicConv
      simp only [massAt, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro u _
      rw [sum_eq_single (f u)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    _ = _ := by
      rw [sum_comm (s := T)]
      unfold massAt
      refine sum_congr rfl ?_
      intro u _
      refine sum_congr rfl ?_
      intro v _
      have he : g v = x - f u ↔ f u + g v = x := by
        rw [eq_sub_iff_add_eq, add_comm (g v)]
      by_cases hv : f u + g v = x
      · rw [if_pos (he.mpr hv), if_pos hv]
      · rw [if_neg (mt he.mp hv), if_neg hv]

-- The two sums can supply different decision procedures for the same test.
-- Compare their propositions before doing any arithmetic on the residues.
private theorem same_indicator {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) :
    (if p then (1 : ℝ) else 0) = (if q then (1 : ℝ) else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (e.mp hp)]
  · rw [if_neg hp, if_neg (mt e.mpr hp)]

theorem freq_layers (a b h : ℕ) (x : Res h) :
    (freq (a+b) h x : ℝ) = ∑ i ∈ range (h+1), layer a b h i x := by
  let F (i r : ℕ) := if i = h ∧ (r : Res h) = x then (1:ℝ) else 0
  calc
    _ = ∑ w : Word (a+b), F (wt w) (offset w) := by
      unfold freq F
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ u : Word a, ∑ v : Word b,
        F (wt u + wt v) (2^a * offset v + 3^wt v * offset u) :=
      word_split a b F
    _ = _ := by
      simp only [layer, pMass, sMass, conv_mass, slice, sum_filter]
      rw [sum_comm (s := range (h+1))]
      refine sum_congr rfl ?_
      intro u _
      by_cases hw : wt u ≤ h
      · have hu : wt u ∈ range (h+1) := mem_range.mpr (by omega)
        rw [sum_ite_eq_of_mem (range (h+1)) (wt u) _ hu]
        refine sum_congr rfl ?_
        intro v _
        by_cases hv : wt v = h - wt u
        · have hs : wt u + wt v = h := by omega
          simp only [F, hs, eq_self_iff_true, true_and, if_pos hv]
          refine @same_indicator _ _ _ _ ?_
          have he : ((2^a * offset v + 3^wt v * offset u : ℕ) : Res h) =
              pMap a b h v + sMap a (h - wt u) h u := by
            simp only [pMap, sMap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hv] <;>
              rfl
          exact ⟨fun hx => he.symm.trans hx, fun hx => he.trans hx⟩
        · have hs : wt u + wt v ≠ h := by omega
          simp [F, hs, hv]
      · have hs (v : Word b) : wt u + wt v ≠ h := by omega
        have hu : wt u ∉ range (h+1) := by simpa only [mem_range, Nat.lt_succ_iff] using hw
        rw [sum_ite_eq (range (h+1)) (wt u), if_neg hu]
        refine sum_eq_zero ?_
        intro v _
        simp [F, hs v]

theorem layer_mass (a b h i : ℕ) :
    ∑ x, layer a b h i x =
      ((slice a i).card:ℝ) * (slice b (h-i)).card := by
  simp only [layer, pMass, sMass, conv_mass]
  rw [sum_comm]
  calc
    _ = ∑ _u ∈ slice a i, ((slice b (h-i)).card:ℝ) := by
      refine sum_congr rfl ?_
      intro u _
      rw [sum_comm]
      simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]

def defect (h : ℕ) (p : Res h → ℝ) := ∑ x, |diff h p x|

theorem defect_le (h : ℕ) (p : Res h → ℝ) (hp : ∀ x, 0 ≤ p x) :
    defect h p ≤ 4 * ∑ x, p x := by
  have move (d : Res h) : (∑ x, p (x+d)) = ∑ x, p x :=
    Equiv.sum_comp (Equiv.addRight d) p
  calc
    _ ≤ ∑ x, (2 * p x + p (x+3^h) + p (x+2*3^h)) := by
      apply sum_le_sum
      intro x _
      unfold diff
      rw [abs_le]
      constructor <;> linarith only [hp x, hp (x+3^h), hp (x+2*3^h)]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, move (3^h), move (2*3^h)]
      ring

theorem layer_basic (a b h i : ℕ) :
    defect h (layer a b h i) ≤
      4 * (((slice a i).card:ℝ) * (slice b (h-i)).card) := by
  rw [← layer_mass]
  refine defect_le h _ ?_
  intro x
  unfold layer cyclicConv pMass sMass
  exact sum_nonneg (fun _ _ => mul_nonneg (massAt_nonneg _ _ _) (massAt_nonneg _ _ _))

theorem error_layers (a b : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ h ≤ a+b, ∀ i ≤ h, defect h (layer a b h i) ≤ R) :
    err (a+b) ≤ ((a:ℝ)+b+1)^2 * R := by
  have hs (h : ℕ) (hh : h ≤ a+b) :
      (∑ x : Res h, |diff h (fun y => (freq (a+b) h y : ℝ)) x|) ≤
        ((a:ℝ)+b+1) * R := by
    calc
      _ ≤ ∑ x : Res h, ∑ i ∈ range (h+1), |diff h (layer a b h i) x| := by
        apply sum_le_sum
        intro x _
        simp only [diff, freq_layers, mul_sum, ← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range (h+1), defect h (layer a b h i) := by
        unfold defect
        exact sum_comm
      _ ≤ ∑ _i ∈ range (h+1), R :=
        sum_le_sum (fun i hi => hl h hh i (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ = ((h+1:ℕ):ℝ) * R := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hh) hR
  unfold err
  refine le_trans (sum_le_sum (s := range (a+b+1))
    (fun h hh => hs h (Nat.le_of_lt_succ (mem_range.mp hh)))) ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end CollatzUniformPrefixBound
end
