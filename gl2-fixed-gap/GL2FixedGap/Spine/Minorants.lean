import GL2FixedGap.Spine.Raw

/-! Exact semantics of a numeric row. A row is a proved bound on the
entire nonnegative quadrant together with its limiting expectation. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement Filter

def TotalProof (t c : ℝ) : Prop :=
  ∃ p₀ p₁ p₂ p₃ b₀ b₁ K : ℝ,
    (p₀ + p₁ + p₂*(3/2) + p₃*(11/4) + b₀ + 2*b₁ - 4*K) / 1000000 = c ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (p₀ + p₁ * avg x y + p₂ * avg x y ^ 2 + p₃ * avg x y ^ 3) +
      (b₀ + b₁ * avg x y) * prod x y - K * prod x y ^ 2 ≤ 1000000 * totalHit t x y

/-- Coefficients of the negative of the directional polynomial, grouped
by descending x degree and ascending y degree within each group. -/
def DirProof (t c : ℝ) : Prop :=
  ∃ A b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ d₃ : ℝ,
    -(5*A + 2*b₀ + 2*b₁ + 4*b₂ + c₀ + c₁ + 2*c₂ + d₀ + d₁ + 2*d₂ + 5*d₃) /
      1000000 = c ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      -(A*x^3 + (b₀+b₁*y+b₂*y^2)*x^2 + (c₀+c₁*y+c₂*y^2)*x +
         (d₀+d₁*y+d₂*y^2+d₃*y^3)) ≤ 1000000 * dirHit t x y

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ} {t c : ℝ}

set_option maxHeartbeats 800000 in
theorem BX03 (h : TotalProof t c) (T : Table M x y) (P : PositiveMean M)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Minor atTop (fun X => M X (fun i => totalHit t (x i) (y i))) c := by
  obtain ⟨p₀,p₁,p₂,p₃,b₀,b₁,K,he,hb⟩ := h
  have a := ((T.mass.scale p₀).add (T.a.scale p₁)).add (T.a2.scale p₂)
  have b := ((a.add (T.a3.scale p₃)).add (T.p.scale b₀)).add (T.ap.scale b₁)
  have m := b.sub (T.p2.scale K)
  refine GL2Improvement.certificate P m (k := 1000000) (by norm_num) ?_ ?_
  · rw [← he]
    ring
  · intro i
    refine le_trans (le_of_eq ?_) (hb _ _ (hx i) (hy i))
    ring

set_option maxHeartbeats 1100000 in
theorem BX04 (h : DirProof t c) (T : Raw M x y)
    (mix : Moment M (fun i => x i ^ 2 * y i ^ 2) 4)
    (P : PositiveMean M) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Minor atTop (fun X => M X (fun i => dirHit t (x i) (y i))) c := by
  obtain ⟨A,b₀,b₁,b₂,c₀,c₁,c₂,d₀,d₁,d₂,d₃,he,hb⟩ := h
  have a := (((T.x3.scale A).add (T.x2.scale b₀)).add (T.x2y.scale b₁)).add (mix.scale b₂)
  have b := ((a.add (T.x1.scale c₀)).add (T.xy.scale c₁)).add (T.xy2.scale c₂)
  have d := (((b.add (T.mass.scale d₀)).add (T.y1.scale d₁)).add
    (T.y2.scale d₂)).add (T.y3.scale d₃)
  refine GL2Improvement.certificate P (d.scale (-1)) (k := 1000000) (by norm_num) ?_ ?_
  · rw [← he]
    ring
  · intro i
    refine le_trans (le_of_eq ?_) (hb _ _ (hx i) (hy i))
    ring

end GL2FixedGap
end
