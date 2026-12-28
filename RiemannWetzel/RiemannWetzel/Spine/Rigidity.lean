import RiemannWetzel.Spine.Construction
import RiemannWetzel.Spine.RationalTail
import RiemannWetzel.Spine.Jumps

/-! BX13–14. The central zero must be retained until normalization at infinity. -/
noncomputable section
namespace RiemannWetzel
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem normalized_ray {f : Fn} (h : Normalized f) :
    Tendsto (fun r : ℝ => f (half + (r : ℂ)) / xi (half + (r : ℂ))) atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => 1/2 + r) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop u] with r hr
    linarith
  unfold Normalized at h
  simpa [Function.comp_def, half] using h.comp ht

theorem line_ne_ray {f : Fn} (h : OnLine f) (r : ℝ) (hr : 0 < r) :
    f (half + (r : ℂ)) ≠ 0 := by
  intro hz
  have he := h _ hz
  norm_num [half] at he
  linarith

theorem remove_central_power {f E : Fn} {k : ℕ} {C : ℂ}
    (hf : Normalized f) (he : Normalized E) (hl : OnLine E) (hn : C ≠ 0)
    (hid : ∀ z : ℂ, f (half + z) = C * z^(2*k) * E (half + z)) : f = E := by
  let R : ℝ → ℂ := fun r => f (half + (r : ℂ)) / E (half + (r : ℂ))
  have hr : Tendsto R atTop (𝓝 1) := by
    have hh := (normalized_ray hf).div (normalized_ray he) (by norm_num)
    rw [div_one] at hh
    apply hh.congr'
    refine Eventually.of_forall fun x => ?_
    have hxi : xi (half + (x : ℂ)) ≠ 0 := by
      simpa [half] using xi_real_nonzero (1/2+x)
    exact div_div_div_cancel_right₀ hxi _ _
  have hi : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hc : Tendsto (fun _ : ℝ => C) atTop (𝓝 ((1 : ℂ) * 0^(2*k))) := by
    apply (hr.mul (hi.pow (2*k))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hne := line_ne_ray hl x hx
    have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
    change (f (half + (x : ℂ)) / E (half + (x : ℂ))) * ((x : ℂ)⁻¹)^(2*k) = C
    rw [hid, mul_div_cancel_right₀ _ hne, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hx'), mul_one]
  have hv : C = 1 * (0 : ℂ)^(2*k) := tendsto_nhds_unique tendsto_const_nhds hc
  have hk : k = 0 := by
    by_contra hk
    exact hn (by simpa [zero_pow (Nat.mul_ne_zero (show 2 ≠ (0 : ℕ) by decide) hk)] using hv)
  subst k
  have hC : C = 1 := by simpa using hv
  funext s
  simpa [hC, show half + (s - half) = s by ring] using hid (s - half)

namespace Spectrum
variable {D : Spectrum} {U : Set ℝ}

/-- The aligned divisor assertion for exact counts, before canceling the exponential.
The exponent at the center remains a free natural number. -/
def ExactExpansion (D : Spectrum) : Prop :=
  ∀ f : Fn, Exact f → ∃ k C,
    AffinePairedExpansion f (fun n => (D.g n : ℂ) * Complex.I) k C

theorem exact_eq_ref (hg : XiRayGrowth) (hx : D.XiExpansion)
    (ha : D.ExactExpansion) {f : Fn} (hf : Exact f) : f = D.ref := by
  have href := ref_exact hg hx
  obtain ⟨k,C,hc⟩ := ha f hf
  obtain ⟨l,A,hA⟩ := ha D.ref href
  have hp := bx02 hf.1.entire hf.1.nonzero hf.1.symmetry hc
  have he := bx02 href.1.entire href.1.nonzero href.1.symmetry hA
  have hl : l = 0 := by
    by_contra hl
    have h₂ : 2 * l ≠ 0 := Nat.mul_ne_zero (by decide) hl
    exact D.bx04_center D.base_box (by
      simpa only [ref, add_zero, zero_pow h₂, mul_zero, zero_mul] using he 0)
  subst l
  apply remove_central_power (k := k) hf.1.normalized href.1.normalized href.1.line
    (div_ne_zero hc.1 hA.1)
  intro z
  rw [hp, he, mul_zero, pow_zero, mul_one]
  rw [← mul_assoc (C / A * z ^ (2 * k)) A,
    mul_right_comm (C / A) (z ^ (2 * k)) A, div_mul_cancel₀ C hA.1]

theorem bx13 (hg : XiRayGrowth) (hx : D.XiExpansion)
    (ha : D.ExactExpansion) : ∃! f, Exact f :=
  ⟨D.ref, ref_exact hg hx, fun _ hf => exact_eq_ref hg hx ha hf⟩

theorem unique_if_empty (hg : XiRayGrowth) (hx : D.XiExpansion)
    (ha : D.ExactExpansion) (h : J U = ∅) : ∃! f, Confined U f := by
  have he := ref_exact hg hx
  exact ⟨D.ref, ⟨he.1, fun t ht _ => he.2 t ht⟩,
    fun _ hf => exact_eq_ref hg hx ha (exact_of_no_windows hf h)⟩

theorem ref_eq_xi_iff (hg : XiRayGrowth) (hx : D.XiExpansion)
    (ha : D.ExactExpansion) : D.ref = xi ↔ OnLine xi := by
  constructor
  · intro h
    rw [← h]
    exact (ref_exact hg hx).1.line
  · intro hl
    have hn : Normalized xi := by
      unfold Normalized
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun r =>
        (div_self (xi_real_nonzero r)).symm)
    have he : Exact xi :=
      ⟨⟨xi_differentiable, xi_ne_zero, xi_orderOne hg, xi_realEven, hl, xi_finiteBands,
          fun _ _ => ⟨le_rfl, Nat.le_succ _⟩, hn⟩, fun _ _ => rfl⟩
    exact (exact_eq_ref hg hx ha he).symm

end Spectrum

/-- Eventual agreement of the jumps, allowing a fixed difference of the counts. -/
def SameTail (f E : Fn) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ s ≥ T, count f s + count E T = count E s + count f T

/-- Prefix polynomials include the central powers. The shared infinite tail
is kept intact. The two affine exponentials have yet to be canceled. -/
def TailAlignment (E : Fn) : Prop :=
  ∀ f : Fn, Admissible f → SameTail f E →
    ∃ (w : ℕ → ℂ) (p q : Polynomial ℂ) (c d : ℂ),
      (∀ z : ℂ, f (half + z) = p.eval (z^2) * pairedFactors w z * Complex.exp (c*z)) ∧
      (∀ z : ℂ, E (half + z) = q.eval (z^2) * pairedFactors w z * Complex.exp (d*z))

theorem cancel_tail {E f : Fn} (he : Admissible E) (hf : Admissible f)
    (ht : TailAlignment E) (ha : SameTail f E) :
    ∃ p q : Polynomial ℂ, ∀ x : ℝ, 0 < x →
      q.eval ((x : ℂ)^2) ≠ 0 ∧ f (half + (x : ℂ)) / E (half + (x : ℂ)) =
        p.eval ((x : ℂ)^2) / q.eval ((x : ℂ)^2) := by
  obtain ⟨w,p,q,c,d,hp,hq⟩ := ht f hf ha
  have hc := affine_exp_cancel f (fun z => p.eval (z^2) * pairedFactors w z) c
    hf.entire.continuous hf.nonzero hf.symmetry.1
    (by intro z; simp only [neg_sq, pairedFactors_neg]) hp
  have hd := affine_exp_cancel E (fun z => q.eval (z^2) * pairedFactors w z) d
    he.entire.continuous he.nonzero he.symmetry.1
    (by intro z; simp only [neg_sq, pairedFactors_neg]) hq
  simp only [hc, hd, zero_mul, Complex.exp_zero, mul_one] at hp hq
  refine ⟨p,q,?_⟩
  intro x hx
  have hn := line_ne_ray he.line x hx
  rw [hq] at hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  refine ⟨h₁, ?_⟩
  rw [hp,hq]
  exact mul_div_mul_right _ _ h₂

theorem bx14_tail {E : Fn} {S : Set Fn} (he : Admissible E) (ht : TailAlignment E)
    (hpc : PC S) (hs : ∀ f ∈ S, Admissible f) (ha : ∀ f ∈ S, SameTail f E) :
    S.Countable :=
  bx14 hpc (fun f hf => (hs f hf).entire) (line_ne_ray he.line)
    (fun f hf => cancel_tail he (hs f hf) ht (ha f hf))

theorem same_tail_of_finite {E f : Fn} {U : Set ℝ} (he : Exact E)
    (hf : Confined U f) (hu : (J U).Finite) : SameTail f E := by
  obtain ⟨T,ht,c,_,hc⟩ := tail_offset_of_finite_windows hf hu
  refine ⟨T,ht,?_⟩
  intro s hs
  rw [he.2 T ht, he.2 s (ht.trans_le hs), hc T le_rfl, hc s hs]
  omega

end RiemannWetzel
end
