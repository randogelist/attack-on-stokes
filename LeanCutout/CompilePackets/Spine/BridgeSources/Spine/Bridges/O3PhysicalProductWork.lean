import Spine.Bridges.O3SerrinHolder
import Spine.Bridges.O3PeriodicVectorProduct
import Spine.Bridges.O3EuclideanProductReadout

/-!
# O3.4: from physical mixed products to relative convection

The input product is the full physical |w||v|, with w the actual
difference of the original energy and reference velocities.
No fractional L^p Sobolev embedding is required.

The half-order bound is supplied by the actual weak gradient.
The fourth power of the reference midpoint norm is retained as
the time coefficient. This is a shared receiving theorem for
both domains, not yet a compiled or certified O3 endpoint.
-/
namespace AttackOnStokes.Bridges.O3PhysicalProductWork

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace BigOperators
open D3_QFB.EnergyPath
open O3SerrinHolder O3CrossEnergy

noncomputable section
set_option autoImplicit false

section Spatial
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega)

def productEnergy (w v : Omega → Vec d) : ℝ :=
  ∫ x, ‖w x‖^2 * ‖v x‖^2 ∂mu

theorem productEnergy_nonneg (w v : Omega → Vec d) :
    0 ≤ productEnergy mu w v :=
  integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The spatial relative convection is integrable and controlled by
the full physical product and the gradient difference. -/
theorem work_bound (w v : Omega → Vec d) (g : Fin d → Omega → Vec d)
    (hw : AEStronglyMeasurable w mu) (hv : AEStronglyMeasurable v mu)
    (hg : ∀ i, MemLp (g i) 2 mu)
    (hp : MemLp (fun x => ‖w x‖*‖v x‖) 2 mu) :
    Integrable (density w v g) mu ∧
      |∫ x, density w v g x ∂mu|^4 ≤
        (d:ℝ)^4*(productEnergy mu w v)^2*(gradSq mu g)^2 := by
  let f : Omega → ℝ := fun x => ‖w x‖*‖v x‖
  let z (i : Fin d) (x : Omega) := w x i * ⟪g i x,v x⟫_ℝ
  have hn (i : Fin d) : N mu 2 (g i) ≤ Real.sqrt (gradSq mu g) := by
    have hi := (hg i).integrable_norm_pow (p:=2) (by decide)
    have ht := integrable_finsetSum Finset.univ (fun j _ =>
      (hg j).integrable_norm_pow (p:=2) (by decide))
    apply (Real.le_sqrt (N_nonneg mu 2 (g i)) (gradSq_nonneg mu g)).mpr
    rw [norm_two_sq mu (hg i)]
    apply integral_mono_ae hi ht
    filter_upwards with x
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖g j x‖) (Finset.mem_univ i)
  have zbound (i : Fin d) (x : Omega) : ‖z i x‖ ≤ ‖f x‖*‖g i x‖ := by
    unfold z f
    rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ ‖w x‖*(‖g i x‖*‖v x‖) := mul_le_mul (PiLp.norm_apply_le (w x) i)
        (norm_inner_le_norm _ _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hz (i : Fin d) : Integrable (z i) mu := by
    apply (integral_product mu hp (hg i)).1.mono'
      (((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hw).mul
        ((hg i).aestronglyMeasurable.inner hv))
    exact .of_forall (zbound i)
  have hzi (i : Fin d) : ‖∫ x,z i x ∂mu‖ ≤ N mu 2 f*Real.sqrt (gradSq mu g) := by
    calc
      _ ≤ ∫ x, ‖z i x‖ ∂mu := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f x‖*‖g i x‖ ∂mu :=
        integral_mono_ae (hz i).norm (integral_product mu hp (hg i)).1
          (.of_forall (zbound i))
      _ ≤ N mu 2 f*N mu 2 (g i) := (integral_product mu hp (hg i)).2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn i) (N_nonneg mu 2 f)
  have hb : |∫ x,density w v g x ∂mu| ≤
      (d:ℝ)*N mu 2 f*Real.sqrt (gradSq mu g) := by
    change |∫ x,∑ i,z i x ∂mu| ≤ _
    rw [integral_finsetSum Finset.univ (fun i _ => hz i),← Real.norm_eq_abs]
    calc
      _ ≤ ∑ i, ‖∫ x,z i x ∂mu‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, N mu 2 f*Real.sqrt (gradSq mu g) :=
        Finset.sum_le_sum (fun i _ => hzi i)
      _ = _ := by simp [mul_assoc]
  have hf : N mu 2 f^2 = productEnergy mu w v := by
    rw [norm_two_sq mu hp]
    simp only [productEnergy,f,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),mul_pow]
  have hG := gradSq_nonneg mu g
  have hs : (Real.sqrt (gradSq mu g))^4 = (gradSq mu g)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hG]
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hz i),?_⟩
  calc
    _ ≤ ((d:ℝ)*N mu 2 f*Real.sqrt (gradSq mu g))^4 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 4
    _ = _ := by
      simp only [mul_pow,hs,show (4:ℕ)=2*2 by decide,pow_mul,hf]
      ring

/-- Scalar calibration for squared homogeneous charges A and B.
The half-order error inequality is A² ≤ E G and the reference
midpoint action is F = B². -/
theorem charge_absorption {P A B E G F K : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (product : P ≤ K*A*B) (half : A^2 ≤ E*G) (mid : B^2 = F) :
    P^2*G^2 ≤ K^2*F*E*G^3 := by
  calc
    _ ≤ (K*A*B)^2*G^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hP product 2) (sq_nonneg _)
    _ = K^2*B^2*A^2*G^2 := by ring
    _ ≤ K^2*B^2*(E*G)*G^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left half (by positivity)) (sq_nonneg _)
    _ = _ := by rw [mid]; ring

/-- Relative work with the same physical product and homogeneous
charges. The factor d*sqrt K is a nonsharp comparison constant. -/
theorem work_of_charges (w v : Omega → Vec d) (g : Fin d → Omega → Vec d)
    (hw : AEStronglyMeasurable w mu) (hv : AEStronglyMeasurable v mu)
    (hg : ∀ i, MemLp (g i) 2 mu)
    (hp : MemLp (fun x => ‖w x‖*‖v x‖) 2 mu)
    {A B E F K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hK : 0 ≤ K)
    (product : productEnergy mu w v ≤ K*A*B)
    (half : A^2 ≤ E*gradSq mu g) (mid : B^2 = F) :
    Integrable (density w v g) mu ∧
      |∫ x,density w v g x ∂mu|^4 ≤
        ((d:ℝ)*Real.sqrt K)^4*F*E*(gradSq mu g)^3 := by
  obtain ⟨hi,hb⟩ := work_bound mu w v g hw hv hg hp
  have hc := charge_absorption (productEnergy_nonneg mu w v) hA hB hE
    (gradSq_nonneg mu g) hK product half mid
  have hs : (Real.sqrt K)^4 = K^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hK]
  refine ⟨hi,hb.trans ?_⟩
  calc
    _ = (d:ℝ)^4*((productEnergy mu w v)^2*(gradSq mu g)^2) := by ring
    _ ≤ (d:ℝ)^4*(K^2*F*E*(gradSq mu g)^3) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [mul_pow,hs]; ring

end Spatial

section Physical
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}
variable (h : Witness M nu a U) (v : Witness M nu a V)

/-- A domain supplies two finite squared homogeneous charges and
their actual physical product bound. No equality of trajectories
and no relative-energy inequality are included in these inputs. -/
def ProductSlices (K : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ici 0),
    let w := fun x => h.raw r x-v.raw r x
    let b := v.raw r
    MemLp (fun x => ‖w x‖*‖b x‖) 2 M.μ ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        productEnergy M.μ w b ≤ K*A*B ∧
        A^2 ≤ ‖U r-V r‖^2*gradientGap M h.grad v.grad r ∧
        B^2 = F r

theorem spatialEstimate_of_products (K : ℝ) (hK : 0 ≤ K) (F : ℝ → ℝ)
    (prod : ProductSlices M h v K F) :
    SpatialEstimate M h v ((d:ℝ)*Real.sqrt K) F := by
  filter_upwards [prod,h.gradient,v.gradient,
    ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))]
    with r hr hg hv ht
  obtain ⟨hp,A,B,hA,hB,hprod,hhalf,hmid⟩ := hr
  have hu : AEStronglyMeasurable (h.raw r) M.μ :=
    (Lp.memLp (U r)).aestronglyMeasurable.congr (h.represents r ht)
  have hb : AEStronglyMeasurable (v.raw r) M.μ :=
    (Lp.memLp (V r)).aestronglyMeasurable.congr (v.represents r ht)
  exact work_of_charges M.μ
    (fun x => h.raw r x-v.raw r x) (v.raw r)
    (fun i x => h.grad r i x-v.grad r i x)
    (hu.sub hb) hb (fun i => (hg.1 i).sub (hv.1 i)) hp
    hA hB (sq_nonneg _) hK hprod hhalf hmid

theorem same_path_of_products [SFinite M.μ] (hnu : 0 < nu)
    (K : ℝ) (hK : 0 ≤ K) (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (strong : ReferenceEnergy M v) (cross : CrossIdentity M h v)
    (prod : ProductSlices M h v K F) :
    ∀ t, 0 ≤ t → U t = V t :=
  same_path_of_cross_and_midpoint M h v hnu ((d:ℝ)*Real.sqrt K) F
    Fpos Fint strong cross (spatialEstimate_of_products M h v K hK F prod)

end Physical

#check @work_of_charges
#check @spatialEstimate_of_products
#check @same_path_of_products
end
end AttackOnStokes.Bridges.O3PhysicalProductWork
