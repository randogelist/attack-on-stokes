import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockLevels
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03ClassCoefficients

/-!
# WX-03. Recovering the trace input of the joint URH applications

Start with a successful literal list of whole objects. On this list
the classification forces fullness. Summing the lifted characters in
each block gives its trace. The common linear map recovers every local
coefficient, and the original continuation identifies the field log.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH

namespace ClassCoefficients

variable {n k : ℕ} [NeZero n] {K : Type} [Field K] [NumberField K]

private theorem unit_log : EulerLog 0 (fun _ => 1) :=
  ⟨rfl, fun _ _ => ⟨LSeriesSummable_zero, by simp [LSeries_zero]⟩⟩

def system (r : Fin k → (ZMod n)ˣ → ℂ) (v : Fin k → ℂ → ℂ)
    (hr : ∀ i, DifferentiableOn ℂ (v i) ({1}ᶜ : Set ℂ))
    (hl : ∀ i, EulerLog (coeff n (r i)) (v i))
    (he : ∀ s : ℂ, 1 < s.re → (∏ i, v i s) = NumberField.dedekindZeta K s) :
    TraceList k (NumberField.dedekindZeta K) where
  Classes := (ZMod n)ˣ
  finite_classes := inferInstance
  coeff := coeff n
  trace := r
  fixed := ∑ i, r i
  primitive := v
  regular := hr
  correction := fun _ _ => 1
  entire := fun _ => differentiable_const _
  deletion := fun _ => Or.inl (fun _ => rfl)
  error := fun _ => 0
  factor_log := hl
  correction_log := fun _ => unit_log
  field_log := by
    have h := EulerLog.prod (u := fun i => coeff n (r i)) (v := v) hl
    rw [map_sum]
    refine ⟨h.unit_coeff, fun s hs => ⟨(h.right s hs).1, ?_⟩⟩
    exact (he s hs).symm.trans (h.right s hs).2
  good_prime := by
    intro u
    obtain ⟨p, hp, heval⟩ := prime_for u
    exact ⟨p, hp, heval, fun _ => rfl⟩

/-- The class function on the field side agrees with the actual
number of norm-p places at every prime in that unit class. -/
theorem field_count {r : (ZMod n)ˣ → ℂ}
    (hl : EulerLog (coeff n r) (NumberField.dedekindZeta K))
    (p : Nat.Primes) (u : (ZMod n)ˣ) (hu : (p.val : ZMod n) = u.val) :
    r u = (Descent.primeCount K p : ℂ) := by
  have he := hl.coeff_eq (Descent.field_log K) (fun _ _ => rfl) p.property.ne_zero
  rw [at_prime r p.property u hu, WX01.PlaceLog.coeff_prime _ p.property] at he
  simpa [WX01.PlaceLog.traceOne, Descent.primeCount] using he

end ClassCoefficients

namespace BlockModel

open ClassCoefficients

variable {H : StripLFamily} (M : BlockModel H) {k : ℕ} (L : H.Object)

include M in
theorem trace_of_length (h : AtLength H L k) : TraceAt H L := by
  obtain ⟨d, f, hf, he⟩ := h
  have ht := (M.test f).mp ⟨d, he⟩
  have hfull (i : Fin k) (j : Fin (M.width (f i))) : (M.labels (f i) j).Full := by
    have hu := ht.2.1 ((M.orderSlots f).symm ⟨i, j⟩)
    unfold flat at hu
    rwa [Equiv.apply_symm_apply] at hu
  let n := ∏ i, Descent.level (M.labels (f i))
  let _ : NeZero n := ⟨Finset.prod_ne_zero_iff.mpr fun i _ =>
    (Descent.level_neZero (M.labels (f i))).out⟩
  have hd (i : Fin k) (j : Fin (M.width (f i))) : (M.labels (f i) j).q ∣ n :=
    (Descent.divides_level (M.labels (f i)) j).trans
      (Finset.dvd_prod_of_mem (fun l => Descent.level (M.labels (f l))) (Finset.mem_univ i))
  let r := fun i => ∑ j, onUnits ((M.labels (f i) j).raise (hd i j))
  let v := fun i (s : ℂ) => ∏ j, (M.labels (f i) j).value s
  have hr (i : Fin k) : DifferentiableOn ℂ (v i) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.fun_finsetProd fun j _ => (M.labels (f i) j).regular
  have hl (i : Fin k) : EulerLog (coeff n (r i)) (v i) := by
    unfold r v
    rw [map_sum]
    exact EulerLog.prod (u := fun j => coeff n (onUnits ((M.labels (f i) j).raise (hd i j))))
      (v := fun j => (M.labels (f i) j).value) fun j => full_log _ (hd i j) (hfull i j)
  obtain ⟨K, fk, nf, D, heq⟩ := d.property
  let _ : Field K := fk
  let _ : NumberField K := nf
  have hm : Descent.Matches (M.flat f) D.value := fun s hs =>
    ((he s hs).trans (M.product_eq f hs)).symm.trans (congrFun heq s).symm
  have hz (s : ℂ) (hs : 1 < s.re) : (∏ i, v i s) = NumberField.dedekindZeta K s :=
    (M.flatten_product f s).trans (Descent.on_right _ D hm s hs)
  let T := ClassCoefficients.system (K := K) r v hr hl hz
  refine ⟨k, f, hf, K, fk, nf, T, ⟨rfl, fun _ _ => rfl⟩, fun i => match_of_strip ?_⟩
  intro s hs
  change H.value (f i) s = v i s * 1
  rw [mul_one]
  exact M.value (f i) hs

include M in
theorem trace_iff : TraceAt H L ↔ LiteralList H L := by
  constructor
  · exact TraceAt.literalList
  · rintro ⟨d, k, f, hf, he⟩
    exact M.trace_of_length L (k := k) ⟨d, f, hf, he⟩

theorem mixed_iff : MixedSupply H ↔ M.Supply := by
  constructor
  · exact fun h => M.literal_iff.mp ((literalProduct_iff_residual H).mpr (residual_of_mixed h))
  · intro h A _
    exact Or.inr (M.trace_of_length A (M.minimum_spec h A))

theorem mixed_iff_stages : MixedSupply H ↔ M.Stages :=
  M.mixed_iff.trans M.stages_iff.symm

end BlockModel

theorem DirichletModel.mixed_iff {H : StripLFamily} (M : DirichletModel H) :
    MixedSupply H ↔ ∀ L, M.PowerReady L :=
  M.asBlocks.mixed_iff.trans (M.asBlocks.literal_iff.symm.trans M.literal_iff_ready)

end Secondgen.Admission.OddURH.WX03

end
