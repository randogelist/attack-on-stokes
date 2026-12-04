import Spine.Bridges.O3CrossEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# O3.4: native spatial Holder bridge

The exponents are p=2d/(d-1), q=2d, with 1/p+1/q=1/2.
The actual relative convection is integrable and has the stated bound
on every spatial slice in these Lebesgue classes. The two fractional
Sobolev embeddings into these classes remain separate obligations.
The finite-dimension factor is deliberately not sharp.

Uncompiled candidate.
-/
namespace AttackOnStokes.Bridges.O3SerrinHolder

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace BigOperators
open D3_QFB.EnergyPath

noncomputable section
set_option autoImplicit false

def errorExponent (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*(d:ℝ)/((d:ℝ)-1))

def referenceExponent (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*(d:ℝ))

theorem exponents (d : ℕ) (hd : 2 ≤ d) :
    ENNReal.HolderTriple (errorExponent d) (referenceExponent d) 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < 2*(d:ℝ) := by linarith
  have hp : 0 < 2*(d:ℝ)/((d:ℝ)-1) :=
    div_pos hq (by linarith)
  have he : (2*(d:ℝ)/((d:ℝ)-1))⁻¹ + (2*(d:ℝ))⁻¹ = (2:ℝ)⁻¹ := by
    have hz : (d:ℝ)-1 ≠ 0 := by linarith
    have hd0 : (d:ℝ) ≠ 0 := by linarith
    field_simp [hz,hd0] <;> ring
  constructor
  unfold errorExponent referenceExponent
  rw [← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le),he,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)] <;> norm_num

section Holder
variable {A : Type*} [MeasurableSpace A] (mu : Measure A)
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def N (p : ℝ≥0∞) (f : A → E) : ℝ := (eLpNorm f p mu).toReal

theorem N_nonneg (p : ℝ≥0∞) (f : A → E) : 0 ≤ N mu p f :=
  ENNReal.toReal_nonneg

/-- Two-factor Holder with its finiteness evidence retained. -/
theorem norm_product {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f : A → E} {g : A → F} (hf : MemLp f p mu) (hg : MemLp g q mu) :
    MemLp (fun x => ‖f x‖*‖g x‖) r mu ∧
      N mu r (fun x => ‖f x‖*‖g x‖) ≤ N mu p f*N mu q g := by
  have hm : MemLp (fun x => ‖f x‖*‖g x‖) r mu :=
    hg.norm.mul' hf.norm
  have hb : eLpNorm (fun x => ‖f x‖*‖g x‖) r mu ≤
      eLpNorm f p mu*eLpNorm g q mu := by
    simpa only [ENNReal.coe_one,one_mul,eLpNorm_norm] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p:=p) (q:=q) (r:=r)
        hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
        (fun a b : ℝ => a*b) 1
        (.of_forall fun _ => by simp only [NNReal.coe_one,one_mul,norm_mul]))
  refine ⟨hm,?_⟩
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hb
  simpa only [N,ENNReal.toReal_mul] using ht

theorem norm_one_integral {f : A → ℝ} (hf : Integrable f mu)
    (hn : ∀ x, 0 ≤ f x) : N mu 1 f = ∫ x, f x ∂mu := by
  unfold N
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hf,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg (f x)))]
  apply integral_congr_ae
  filter_upwards with x
  exact Real.norm_of_nonneg (hn x)

theorem integral_product {f : A → E} {g : A → F}
    (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    Integrable (fun x => ‖f x‖*‖g x‖) mu ∧
      (∫ x, ‖f x‖*‖g x‖ ∂mu) ≤ N mu 2 f*N mu 2 g := by
  obtain ⟨hm,hb⟩ := norm_product (p:=2) (q:=2) (r:=1) mu hf hg
  have hi := memLp_one_iff_integrable.mp hm
  exact ⟨hi,(norm_one_integral mu hi (fun _ => by positivity)) ▸ hb⟩

end Holder

section EnergyNorm
variable {A : Type*} [MeasurableSpace A] (mu : Measure A)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_two_sq {f : A → E} (hf : MemLp f 2 mu) :
    N mu 2 f ^ 2 = ∫ x, ‖f x‖^2 ∂mu := by
  let g := hf.toLp f
  calc
    _ = ‖g‖^2 := by simp [g,N,Lp.norm_toLp]
    _ = ∫ x, ⟪g x,g x⟫_ℝ ∂mu := by
      rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hf] with x hx
      rw [show g x = f x from hx,real_inner_self_eq_norm_sq]

end EnergyNorm

section Spatial
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega)

/-- The actual directional convection integrand, with every finite
component retained. -/
def density (w v : Omega → Vec d) (g : Fin d → Omega → Vec d) (x : Omega) : ℝ :=
  ∑ i, w x i * ⟪g i x,v x⟫_ℝ

def gradSq (g : Fin d → Omega → Vec d) : ℝ :=
  ∫ x, ∑ i, ‖g i x‖^2 ∂mu

theorem gradSq_nonneg (g : Fin d → Omega → Vec d) :
    0 ≤ gradSq mu g :=
  integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The homogeneous critical spatial trilinear estimate before the
fractional Sobolev embeddings. This proves integrability of the actual
density, not just a numerical bound for a totalized integral. -/
theorem spatial_holder (hd : 2 ≤ d) (w v : Omega → Vec d)
    (g : Fin d → Omega → Vec d)
    (hw : MemLp w (errorExponent d) mu)
    (hv : MemLp v (referenceExponent d) mu)
    (hg : ∀ i, MemLp (g i) 2 mu) :
    Integrable (density w v g) mu ∧
      |∫ x, density w v g x ∂mu| ≤
        (d:ℝ)*N mu (errorExponent d) w*N mu (referenceExponent d) v*
          Real.sqrt (gradSq mu g) := by
  letI : ENNReal.HolderTriple (errorExponent d) (referenceExponent d) 2 :=
    exponents d hd
  let f : Omega → ℝ := fun x => ‖w x‖*‖v x‖
  obtain ⟨hf,hfv⟩ := norm_product (r:=2) mu hw hv
  change MemLp f 2 mu at hf
  change N mu 2 f ≤ _ at hfv
  have hn (i : Fin d) : N mu 2 (g i) ≤ Real.sqrt (gradSq mu g) := by
    have hi := (hg i).integrable_norm_pow (p:=2) (by decide)
    have ht := integrable_finsetSum Finset.univ (fun j _ =>
      (hg j).integrable_norm_pow (p:=2) (by decide))
    apply (Real.le_sqrt (N_nonneg mu 2 (g i)) (gradSq_nonneg mu g)).mpr
    rw [norm_two_sq mu (hg i)]
    apply integral_mono_ae hi ht
    filter_upwards with x
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖g j x‖) (Finset.mem_univ i)
  let z (i : Fin d) (x : Omega) := w x i * ⟪g i x,v x⟫_ℝ
  have zbound (i : Fin d) (x : Omega) : ‖z i x‖ ≤ ‖f x‖*‖g i x‖ := by
    unfold z f
    rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ ‖w x‖*(‖g i x‖*‖v x‖) := mul_le_mul (PiLp.norm_apply_le (w x) i)
        (norm_inner_le_norm _ _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hz (i : Fin d) : Integrable (z i) mu := by
    apply (integral_product mu hf (hg i)).1.mono'
      (((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
        ((hg i).aestronglyMeasurable.inner hv.aestronglyMeasurable))
    exact .of_forall (zbound i)
  have hzi (i : Fin d) : ‖∫ x, z i x ∂mu‖ ≤
      N mu (errorExponent d) w*N mu (referenceExponent d) v*
        Real.sqrt (gradSq mu g) := by
    calc
      _ ≤ ∫ x, ‖z i x‖ ∂mu := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f x‖*‖g i x‖ ∂mu :=
        integral_mono_ae (hz i).norm (integral_product mu hf (hg i)).1
          (.of_forall (zbound i))
      _ ≤ N mu 2 f*N mu 2 (g i) := (integral_product mu hf (hg i)).2
      _ ≤ _ := mul_le_mul hfv (hn i) (N_nonneg mu 2 (g i))
        (mul_nonneg (N_nonneg mu _ w) (N_nonneg mu _ v))
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hz i),?_⟩
  change |∫ x, ∑ i,z i x ∂mu| ≤ _
  rw [integral_finsetSum Finset.univ (fun i _ => hz i),← Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, ‖∫ x,z i x ∂mu‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, N mu (errorExponent d) w*N mu (referenceExponent d) v*
        Real.sqrt (gradSq mu g) := Finset.sum_le_sum (fun i _ => hzi i)
    _ = _ := by simp [mul_assoc]

/-- Exactly the two remaining Sobolev estimates are sufficient to
produce the physical quartic bound used in the cross-energy theorem.
No arbitrary scalar domination of the convection is supplied. -/
theorem spatial_quartic (hd : 2 ≤ d) (w v : Omega → Vec d)
    (g : Fin d → Omega → Vec d)
    (hw : MemLp w (errorExponent d) mu)
    (hv : MemLp v (referenceExponent d) mu)
    (hg : ∀ i, MemLp (g i) 2 mu)
    {A B F E : ℝ} (hF : 0 ≤ F) (hE : 0 ≤ E)
    (errorSobolev : N mu (errorExponent d) w^4 ≤ A^4*E*gradSq mu g)
    (referenceSobolev : N mu (referenceExponent d) v^4 ≤ B^4*F) :
    Integrable (density w v g) mu ∧
      |∫ x, density w v g x ∂mu|^4 ≤
        ((d:ℝ)*A*B)^4*F*E*(gradSq mu g)^3 := by
  obtain ⟨hi,hb⟩ := spatial_holder mu hd w v g hw hv hg
  have hG := gradSq_nonneg mu g
  have hs : (Real.sqrt (gradSq mu g))^4 = (gradSq mu g)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hG]
  refine ⟨hi,?_⟩
  calc
    _ ≤ ((d:ℝ)*N mu (errorExponent d) w*N mu (referenceExponent d) v*
        Real.sqrt (gradSq mu g))^4 := pow_le_pow_left₀ (abs_nonneg _) hb 4
    _ = (d:ℝ)^4*(N mu (errorExponent d) w^4*N mu (referenceExponent d) v^4)*
        (gradSq mu g)^2 := by simp only [mul_pow,hs]; ring
    _ ≤ (d:ℝ)^4*((A^4*E*gradSq mu g)*(B^4*F))*(gradSq mu g)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul errorSobolev referenceSobolev (by positivity) (by positivity))
          (by positivity)) (by positivity)
    _ = _ := by ring

end Spatial

section Physical
open O3CrossEnergy
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}
variable (h : Witness M nu a U) (v : Witness M nu a V)

/-- The remaining Sobolev obligations concern the exact raw physical
fields at almost every time. F is the native reference midpoint charge
to be identified by the Fourier calibration. The gradient difference
is the one already supplied by the two energy witnesses. -/
def SobolevSlices (A B : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ici 0),
    MemLp (fun x => h.raw r x-v.raw r x) (errorExponent d) M.μ ∧
    MemLp (v.raw r) (referenceExponent d) M.μ ∧
    N M.μ (errorExponent d) (fun x => h.raw r x-v.raw r x)^4 ≤
      A^4*‖U r-V r‖^2*gradientGap M h.grad v.grad r ∧
    N M.μ (referenceExponent d) (v.raw r)^4 ≤ B^4*F r

theorem spatialEstimate_of_sobolev (hd : 2 ≤ d) (A B : ℝ) (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (sob : SobolevSlices M h v A B F) :
    SpatialEstimate M h v ((d:ℝ)*A*B) F := by
  filter_upwards [sob,h.gradient,v.gradient,
    ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))]
    with r hr hg hv ht
  exact spatial_quartic M.μ hd
    (fun x => h.raw r x-v.raw r x) (v.raw r)
    (fun i x => h.grad r i x-v.grad r i x)
    hr.1 hr.2.1 (fun i => (hg.1 i).sub (hv.1 i))
    (Fpos r ht) (sq_nonneg ‖U r-V r‖)
    hr.2.2.1 hr.2.2.2

/-- Original-path weak-strong comparison with the physical Holder
step discharged. This is not a claim that the two fractional
Sobolev embeddings or the compact cross-test limit are yet verified. -/
theorem same_path_of_sobolev [SFinite M.μ] (hd : 2 ≤ d)
    (hnu : 0 < nu) (A B : ℝ) (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (strong : ReferenceEnergy M v)
    (cross : CrossIdentity M h v)
    (sob : SobolevSlices M h v A B F) :
    ∀ t, 0 ≤ t → U t = V t :=
  same_path_of_cross_and_midpoint M h v hnu ((d:ℝ)*A*B) F Fpos Fint
    strong cross (spatialEstimate_of_sobolev M h v hd A B F Fpos sob)

end Physical

#check @same_path_of_sobolev
#check @exponents
#check @spatial_holder
#check @spatial_quartic
end
end AttackOnStokes.Bridges.O3SerrinHolder
