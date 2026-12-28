import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Sharp

/-! Linear transport of the Rankin–Selberg pairings. No multiplicativity of averages. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ} {s : Prop}

def Moment (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (f : ι → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun X => M X f) atTop (𝓝 a)

namespace Moment
variable {f g : ι → ℝ} {a b : ℝ}

theorem changeRow (hf : Moment M f a) (e : ∀ i, f i = g i) (h : a = b) :
    Moment M g b := by
  rw [← funext e, ← h]
  exact hf

theorem add (hf : Moment M f a) (hg : Moment M g b) :
    Moment M (fun i => f i + g i) (a+b) := by
  unfold Moment at hf hg ⊢
  change Tendsto (fun X => M X (f + g)) atTop (𝓝 (a+b))
  simp only [map_add]
  exact hf.add hg

theorem sub (hf : Moment M f a) (hg : Moment M g b) :
    Moment M (fun i => f i - g i) (a-b) := by
  unfold Moment at hf hg ⊢
  change Tendsto (fun X => M X (f - g)) atTop (𝓝 (a-b))
  simp only [map_sub]
  exact hf.sub hg

theorem scale (hf : Moment M f a) (c : ℝ) :
    Moment M (fun i => c * f i) (c*a) := by
  unfold Moment at hf ⊢
  change Tendsto (fun X => M X (c • f)) atTop (𝓝 (c*a))
  simp only [map_smul, smul_eq_mul]
  have hl : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  exact hl.mul hf

end Moment

theorem GramAt.entry (G : GramAt M x y s) (i j : Label) :
    Moment M (fun a => row x y i a * row x y j a) (target s i j) :=
  G i j

theorem GramAt.unitMass (G : GramAt M x y s) : Moment M (fun _ => 1) 1 := by
  apply (G.entry .one .one).changeRow
  · intro i
    simp [row]
  · simp [target, coincide]

theorem GramAt.diff (G : GramAt M x y s) : Moment M (fun i => x i - y i) 0 := by
  apply ((G.entry .u .one).sub (G.entry .v .one)).changeRow
  · intro i
    simp only [row, adj]
    ring
  · simp [target, coincide]

theorem GramAt.square (G : GramAt M x y s) :
    Moment M (fun i => (x i - y i)^2) 2 := by
  apply (((G.entry .u .u).add (G.entry .v .v)).sub
    ((G.entry .u .v).scale 2)).changeRow
  · intro i
    simp only [row, adj]
    ring
  · simp [target, coincide] <;> norm_num

/-- The basis of the degree-four symmetric moment problem in (7). -/
structure Table (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (x y : ι → ℝ) : Prop where
  mass : Moment M (fun _ => 1) 1
  a : Moment M (fun i => avg (x i) (y i)) 1
  a2 : Moment M (fun i => avg (x i) (y i) ^ 2) (3/2)
  a3 : Moment M (fun i => avg (x i) (y i) ^ 3) (11/4)
  d : Moment M (fun i => gap (x i) (y i)) (1/2)
  ad : Moment M (fun i => avg (x i) (y i) * gap (x i) (y i)) (3/4)
  a2d : Moment M (fun i => avg (x i) (y i)^2 * gap (x i) (y i)) (5/4)
  p2 : Moment M (fun i => prod (x i) (y i)^2) 4

set_option maxHeartbeats 2600000 in
theorem BX04_table (G : GramAt M x y False) : Table M x y := by
  refine ⟨G.unitMass, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ((((G.entry .v .one).add
      (G.entry .u .one)).add
      ((G.entry .one .one).scale (2))).scale (1/2)).changeRow
    · intro i
      simp only [row, adj, avg]
      <;> ring
    · simp [target, coincide] <;> norm_num
  · apply ((((((((G.entry .u .v).scale (2)).add
      (G.entry .z .one)).add
      (G.entry .w .one)).add
      ((G.entry .v .one).scale (5))).add
      ((G.entry .u .one).scale (5))).add
      ((G.entry .one .one).scale (6))).scale (1/4)).changeRow
    · intro i
      simp only [row, adj, fourth, avg]
      <;> ring
    · simp [target, coincide] <;> norm_num
  · apply ((((((((((((G.entry .u .z).scale (3)).add
      ((G.entry .w .v).scale (3))).add
      (G.entry .v .z)).add
      (G.entry .u .w)).add
      ((G.entry .u .v).scale (18))).add
      ((G.entry .z .one).scale (7))).add
      ((G.entry .w .one).scale (7))).add
      ((G.entry .v .one).scale (23))).add
      ((G.entry .u .one).scale (23))).add
      ((G.entry .one .one).scale (22))).scale (1/8)).changeRow
    · intro i
      simp only [row, adj, fourth, avg]
      <;> ring
    · simp [target, coincide] <;> norm_num
  · apply ((((((((G.entry .u .v).scale (-2)).add
      (G.entry .z .one)).add
      (G.entry .w .one)).add
      (G.entry .v .one)).add
      (G.entry .u .one)).add
      ((G.entry .one .one).scale (2))).scale (1/4)).changeRow
    · intro i
      simp only [row, adj, fourth, avg, prod, gap]
      <;> ring
    · simp [target, coincide] <;> norm_num
  · apply ((((((((((((G.entry .u .z).scale (-1)).add
      ((G.entry .w .v).scale (-1))).add
      (G.entry .v .z)).add
      (G.entry .u .w)).add
      ((G.entry .u .v).scale (-6))).add
      ((G.entry .z .one).scale (3))).add
      ((G.entry .w .one).scale (3))).add
      ((G.entry .v .one).scale (3))).add
      ((G.entry .u .one).scale (3))).add
      ((G.entry .one .one).scale (6))).scale (1/8)).changeRow
    · intro i
      simp only [row, adj, fourth, avg, prod, gap]
      <;> ring
    · simp [target, coincide] <;> norm_num
  · apply (((((((((((((((G.entry .w .z).scale (-2)).add
      (G.entry .z .z)).add
      (G.entry .w .w)).add
      ((G.entry .u .z).scale (-6))).add
      ((G.entry .w .v).scale (-6))).add
      ((G.entry .v .z).scale (6))).add
      ((G.entry .u .w).scale (6))).add
      ((G.entry .u .v).scale (-18))).add
      ((G.entry .z .one).scale (9))).add
      ((G.entry .w .one).scale (9))).add
      ((G.entry .v .one).scale (9))).add
      ((G.entry .u .one).scale (9))).add
      ((G.entry .one .one).scale (18))).scale (1/16)).changeRow
    · intro i
      simp only [row, adj, fourth, avg, prod, gap]
      <;> ring
    · simp [target, coincide] <;> norm_num
  · apply (((((((((G.entry .w .z).add
      ((G.entry .u .z).scale (3))).add
      ((G.entry .w .v).scale (3))).add
      ((G.entry .u .v).scale (9))).add
      ((G.entry .z .one).scale (2))).add
      ((G.entry .w .one).scale (2))).add
      ((G.entry .v .one).scale (6))).add
      ((G.entry .u .one).scale (6))).add
      ((G.entry .one .one).scale (4))).changeRow
    · intro i
      simp only [row, adj, fourth, prod]
      <;> ring
    · simp [target, coincide] <;> norm_num

theorem Table.p (T : Table M x y) :
    Moment M (fun i => prod (x i) (y i)) 1 := by
  apply (T.a2.sub T.d).changeRow
  · intro i
    unfold gap
    ring
  · norm_num

theorem Table.ap (T : Table M x y) :
    Moment M (fun i => avg (x i) (y i) * prod (x i) (y i)) 2 := by
  apply (T.a3.sub T.ad).changeRow
  · intro i
    unfold gap
    ring
  · norm_num

/-- Average the square as a polynomial, with the mixed fourth-lift term in p². -/
theorem Table.penalty (T : Table M x y) (r b c : ℝ) :
    Moment M (fun i => (r * prod (x i) (y i) - b * avg (x i) (y i) + c)^2)
      (4*r^2 + b^2*(3/2) + c^2 - 4*r*b + 2*r*c - 2*b*c) := by
  apply ((((((T.p2.scale (r^2)).add (T.a2.scale (b^2))).add (T.mass.scale (c^2))).sub
    (T.ap.scale (2*r*b))).add (T.p.scale (2*r*c))).sub (T.a.scale (2*b*c))).changeRow
  · intro i
    ring
  · ring

theorem Table.shortMean (T : Table M x y) :
    Moment M (fun i => shortPoly (x i) (y i)) 1098 := by
  apply (((T.d.scale (54*139)).sub (T.ad.scale (54*38))).sub
    (T.penalty 27 68 24)).changeRow
  · intro i
    unfold shortPoly
    ring
  · norm_num

set_option maxHeartbeats 800000 in
theorem Table.sharpAverage (T : Table M x y) :
    Moment M (fun i => sharpPoly (x i) (y i)) sharpMean := by
  apply (((T.d.scale (2*(bigK-bigC))).add (T.ad.scale (2*(bigB-bigH)))).sub
    (T.penalty 1 bigB bigC)).changeRow
  · intro i
    unfold sharpPoly
    ring
  · norm_num [bigK, bigH, bigB, bigC, sharpMean]

end GL2Improvement
end
