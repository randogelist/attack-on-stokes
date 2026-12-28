import TheEndOfRH.GL2AdjointMismatchImprovement.Native

/-!
BX06–BX08. One-sided consequences of the Gram matrix. All comparisons
are made on the full row space before any higher powers are removed.
-/
set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement Filter
open scoped Topology Classical

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y t : ι → ℝ} {s : Prop}

/-- Traces squared in either open interval rule out all four exceptional values. -/
def InJ (u : ℝ) : Prop := (0 < u ∧ u < 1) ∨ (2 < u ∧ u < 39/11)

def hit (u : ℝ) : ℝ := if InJ u then 1 else 0

def selector (u : ℝ) : ℝ := u * (u-1) * (u-2) * (39-11*u) / 36

theorem hit_unit (x : ι → ℝ) : InUnit (fun i => hit (x i)) := by
  intro i
  by_cases h : InJ (x i) <;> simp [hit, h]

theorem inJ_excludes {u : ℝ} (h : InJ u) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 4 := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> linarith

theorem selector_identity (u : ℝ) :
    36 * selector u =
      11 + 6 * adj u ^ 2 + 6 * adj u * fourth u - 11 * fourth u ^ 2 := by
  unfold selector adj fourth
  ring

theorem selector_le_one (u : ℝ) : selector u ≤ 1 := by
  have hq : 0 ≤ 11*u^2 - 6*u + 4 := by
    nlinarith only [sq_nonneg (11*u - 3)]
  have he : 36 * (1 - selector u) = (u-3)^2 * (11*u^2 - 6*u + 4) := by
    unfold selector
    ring
  linarith only [he, mul_nonneg (sq_nonneg (u-3)) hq]

theorem selector_le_hit (t : ℝ) (ht : 0 ≤ t) : selector t ≤ hit t := by
  by_cases h : InJ t
  · rw [hit, if_pos h]
    exact selector_le_one t
  rw [hit, if_neg h]
  unfold selector
  rcases ht.eq_or_lt with he | hp
  · subst t
    norm_num
  have h1 : 1 ≤ t := le_of_not_gt fun hlt => h (Or.inl ⟨hp,hlt⟩)
  have hn := mul_nonneg ht (sub_nonneg.mpr h1)
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  rcases le_or_gt t 2 with h2 | h2
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr h2)) (by linarith)
  · have h3 : 39/11 ≤ t := le_of_not_gt fun hlt => h (Or.inr ⟨h2,hlt⟩)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hn (sub_nonneg.mpr h2.le)) (by linarith)

/-- The three labels 1, adj and fourth on a single side. -/
structure Marginal (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (t : ι → ℝ) : Prop where
  mass : Moment M (fun _ => 1) 1
  a : Moment M (fun i => adj (t i)) 0
  w : Moment M (fun i => fourth (t i)) 0
  aa : Moment M (fun i => adj (t i) * adj (t i)) 1
  aw : Moment M (fun i => adj (t i) * fourth (t i)) 0
  ww : Moment M (fun i => fourth (t i) * fourth (t i)) 1

theorem marginal_left (G : GramAt M x y s) : Marginal M x := by
  refine ⟨G.unitMass, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [row, target, coincide] using G.entry .u .one
  · simpa [row, target, coincide] using G.entry .w .one
  · simpa [row, target, coincide] using G.entry .u .u
  · simpa [row, target, coincide] using G.entry .u .w
  · simpa [row, target, coincide] using G.entry .w .w

theorem marginal_right (G : GramAt M x y s) : Marginal M y := by
  refine ⟨G.unitMass, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [row, target, coincide] using G.entry .v .one
  · simpa [row, target, coincide] using G.entry .z .one
  · simpa [row, target, coincide] using G.entry .v .v
  · simpa [row, target, coincide] using G.entry .v .z
  · simpa [row, target, coincide] using G.entry .z .z

/-- Equation (7) for either fourth-lift flag. -/
theorem Marginal.powers (L : Marginal M t) :
    Moment M t 1 ∧ Moment M (fun i => t i ^ 2) 2 ∧
    Moment M (fun i => t i ^ 3) 5 ∧ Moment M (fun i => t i ^ 4) 14 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (L.mass.add L.a).changeRow
    · intro i
      unfold adj
      ring
    · norm_num
  · apply (((L.mass.scale 2).add (L.a.scale 3)).add L.w).changeRow
    · intro i
      unfold adj fourth
      ring
    · norm_num
  · have H := ((L.mass.scale 2).add (L.a.scale 5)).add L.w
    apply ((H.add (L.aa.scale 3)).add L.aw).changeRow
    · intro i
      unfold adj fourth
      ring
    · norm_num
  · have H := ((L.mass.scale 4).add (L.a.scale 12)).add (L.w.scale 4)
    apply (((H.add (L.aa.scale 9)).add (L.aw.scale 6)).add L.ww).changeRow
    · intro i
      unfold adj fourth
      ring
    · norm_num

theorem Marginal.selector_mean (L : Marginal M t) :
    Moment M (fun i => selector (t i)) (1/6) := by
  have H := ((L.mass.scale 11).add (L.aa.scale 6)).add (L.aw.scale 6)
  apply ((H.sub (L.ww.scale 11)).scale (1/36)).changeRow
  · intro i
    unfold selector adj fourth
    ring
  · norm_num

theorem selector_mean_left (G : GramAt M x y s) :
    Moment M (fun i => selector (x i)) (1/6) :=
  (marginal_left G).selector_mean

theorem selector_mean_right (G : GramAt M x y s) :
    Moment M (fun i => selector (y i)) (1/6) :=
  (marginal_right G).selector_mean

/-- The nonnegative square takes value nine at zero. -/
def zeroMajorant (u : ℝ) : ℝ := (1 - adj u + fourth u)^2

theorem Marginal.majorant_mean (L : Marginal M t) :
    Moment M (fun i => zeroMajorant (t i)) 3 := by
  have H := (L.mass.add L.aa).add L.ww
  apply (((H.sub (L.a.scale 2)).add (L.w.scale 2)).sub (L.aw.scale 2)).changeRow
  · intro i
    unfold zeroMajorant
    ring
  · norm_num

/-- A quadratic self-twist would force at least half the rows to have zero
trace. The majorant has mean three and would have to average at least 9/2. -/
theorem Marginal.no_dihedral (L : Marginal M t) (P : PositiveMean M)
    {χ : ι → ℝ} (hχ : Moment M χ 0) (hsign : ∀ i, χ i = 1 ∨ χ i = -1)
    (hzero : ∀ i, χ i = -1 → t i = 0) : False := by
  have low : Moment M (fun i => (9/2) * (1 - χ i)) (9/2) := by
    apply ((L.mass.sub hχ).scale (9/2)).changeRow
    · intro i
      rfl
    · norm_num
  have high := L.majorant_mean
  have point (i : ι) : (9/2) * (1 - χ i) ≤ zeroMajorant (t i) := by
    rcases hsign i with h | h
    · rw [h, sub_self, mul_zero]
      unfold zeroMajorant
      exact sq_nonneg _
    · rw [hzero i h, h]
      norm_num [zeroMajorant, adj, fourth]
  unfold Moment at low high
  have hbound : (9:ℝ)/2 ≤ 3 := by
    apply le_of_tendsto_of_tendsto low high
    filter_upwards [P] with X hX
    exact hX _ _ point
  norm_num at hbound

theorem no_dihedral_left (G : GramAt M x y s) (P : PositiveMean M)
    {χ : ι → ℝ} (hχ : Moment M χ 0) (hsign : ∀ i, χ i = 1 ∨ χ i = -1)
    (hzero : ∀ i, χ i = -1 → x i = 0) : False :=
  (marginal_left G).no_dihedral P hχ hsign hzero

theorem no_dihedral_right (G : GramAt M x y s) (P : PositiveMean M)
    {χ : ι → ℝ} (hχ : Moment M χ 0) (hsign : ∀ i, χ i = 1 ∨ χ i = -1)
    (hzero : ∀ i, χ i = -1 → y i = 0) : False :=
  (marginal_right G).no_dihedral P hχ hsign hzero

/-- No polynomial minorant of degree at most four can give a larger
constant from (7). Evaluate it at 0, 1, 3 with weights 1/3, 1/2, 1/6. -/
theorem selector_optimal (a b c d e : ℝ)
    (minor : ∀ u : ℝ, 0 ≤ u → a + b*u + c*u^2 + d*u^3 + e*u^4 ≤ hit u) :
    a + b + 2*c + 5*d + 14*e ≤ 1/6 := by
  have h0 := minor 0 le_rfl
  have h1 := minor 1 zero_le_one
  have h3 := minor 3 (by norm_num)
  norm_num [hit, InJ] at h0 h1 h3
  linarith only [h0,h1,h3]

end GL2PairingData
end
