-- Adapted for the Lean 4.33.0 and Mathlib source port.
import New.Selmer.LabelledColumns
import RHRed.AHVRSeven.Spine.A05
import New.Selmer.RowBalanced
import New.Selmer.TateTwistSteps
import Lib.Cyclotomic.OddSha.OddShaBound

/-!
A04, aggregation of local losses. The local-to-global argument adapts
New/Selmer/RibetElement.lean from Levent Alpöge with Claude, compact
Lean 4.33.0 port, copyright 2026 Anthropic, PBC. See the compact project's
NOTICE and LICENSE (Apache 2.0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace RHRed.AHVRSeven

open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField
  Polynomial Matrix.Module

/-- At one common cutoff each block chooses its own largest loss.
We require no monotonicity of the loss in the modulus. -/
noncomputable def blockMax (g : ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  (Finset.range (N + 1)).sup g

theorem blockMax_attained (g : ℕ → ℝ≥0∞) (N : ℕ) :
    ∃ m : ℕ, blockMax g N = g m := by
  obtain ⟨m, hm, h⟩ := Finset.exists_max_image (Finset.range (N + 1)) g
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  exact ⟨m, le_antisymm (Finset.sup_le h) (Finset.le_sup (f := g) hm)⟩

theorem le_blockMax (g : ℕ → ℝ≥0∞) {m N : ℕ} (hm : m ≤ N) : g m ≤ blockMax g N :=
  Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- The common-cutoff test is equivalent to the full family of vector tests. -/
theorem blockMax_iff {I : Type*} [Fintype I] (g : I → ℕ → ℝ≥0∞) (B : ℝ≥0∞) :
    (∀ N : ℕ, (∑ i, blockMax (g i) N) ≤ B) ↔
      (∀ M : I → ℕ, (∑ i, g i (M i)) ≤ B) := by
  constructor
  · intro h M
    refine (Finset.sum_le_sum ?_).trans (h (Finset.univ.sup M))
    intro i hi
    exact le_blockMax _ (Finset.le_sup (f := M) hi)
  · intro h N
    choose M hM using fun i => blockMax_attained (g i) N
    exact (Finset.sum_congr rfl fun i _ => hM i).trans_le (h M)

section

attribute [-instance] NormedAlgebra.toAlgebra Subalgebra.isScalarTower_left
attribute [-simp] IsUnit.dvd length_eq_zero

variable {ℓ} [ThePrime ℓ] {P} {D : Data P} {Y n r : Type} [Fintype n] [Fintype r] {t : ℕ}
variable [Fintype Y] [PadicIso ℓ] {V : AuxPair D.E r n} {c ϑ} (hc : IsApt V c ϑ)

/-- One common natural cutoff suffices, even with unrelated moduli across blocks. -/
theorem A04_cut (hc : IsApt V c ϑ) {τ τ' S R} {R' : Y → _} (hT : IsRow D t τ R)
    (hC : ∀ x, IsLabelledColumn V t τ' (twistedLabel V c · * (X - 1) ^ t) S (R' x)) (ϵ :
  Sigma (@RowBlockIndex r t) ≃ n) π : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ T {T₀} (u : Y → _ →* Matrix n n
  O) (N : ℕ), (∀ g, u π g = reindex ϵ ϵ (blockDiagonal' (blockRep T · g))) →
  (∀ x, IsLatticeIn (R' x) (u x)) → IsLatticeIn R T₀ → (∀ v : placesDividing D.E ℓ,
  T.comp (decompGroup _ (placeOver v.1)).subtype = T₀.comp (Subgroup.subtype _)) →
  (∑ i : Option (Fin t), blockMax (fun m ↦ O.normLength (blockLoss (blockRep T i) u m)) N) ≤
    4 * card r * D.f * loss D ℓ := by
  have he v := (localChart ℓ D.E v).inducesPlace.2
  filter_upwards [Eventually.all (A05 hT.2 <| he ·)] with O h T _ u N hπ Z Y H
  let g (i : Option (Fin t)) (m : ℕ) := O.normLength (blockLoss (blockRep T i) u m)
  choose M hM using fun i => blockMax_attained (g i) N
  calc
    _ = ∑ i, g i (M i) := Finset.sum_congr rfl fun i _ => hM i
    _ ≤ _ := by
      dsimp only [g]
      simp_rw [blockLoss, obeying_crysRels]
      let L H i := matrixLattice ((blockRep (t := t) T i).comp (Subgroup.subtype H))
      let f := .funCongrLeft O O ϵ ≪≫ₗ .piCurry _ fun _ _ ↦ _
      have hf H i g x : f (u π g.1 *ᵥ x) i = (L H i).ρ g (f x i) := by simp +zetaDelta [funext_iff,
        hπ, mulVec_apply_eq_sum, reindex_equiv ϵ, Fintype.sum_sigma, blockDiagonal'_apply', Sigma.curry]
      have hu v x := inClass_of_isLatticeIn v (hC x).1 (hC x) (Z x)
      have S v i :=
        InClass.of_jointly_injective (fun _ ↦ (hu v π).2) (fun () ↦ f.symm ∘ₗ .single _ (L _ ·) i)
        (by simp [f.symm_apply_eq, funext_iff, hf, (Pi.apply_single fun i ↦ (L _ i).ρ ·)]) (by simp)
      grw (transparency := default) [relLength_iInf_le, (map_sum ..).le,
        relLength_obeyingCocycles_le (he _).1
        (hu _ · |>.2) _ (S ..), fun v i ↦ h v ((em (v.1 ∈ placesAboveG D)).imp (·.imp fun k b ↦ by
        cases (v.1.charP_quotient b).eq _ (v.1.charP_quotient v.2)
        use rfl, fun s w ↦ ((exists_inertia_eigenvalues n hc b v.1.isPlaceOver_placeOver
          _).choose_spec.2 _ ((localChart ..).isWeilPair_zero_iff.1 w)).elim fun μ H ↦
          isTameType_of_roots (by grw [H.1, hc.rank_le.1, hT.t_le]) (H.2.1 · · |>.2.2) fun _ _ ↦
          ⟨⟨k, b⟩, fun _ N ↦ ⟨_, (H.2.2 N).1, by simpa [eval_multiset_prod]⟩⟩) (by simp [·,
        funext_iff])) (fun g a this ↦ exists_jump_of_jointly_injective (S v · |>.isPotCrys) (.proj · ∘ₗ
        f.1) (hf _) (by simp [← funext_iff, ← Pi.zero_def]) (surjInv_eq coeffEmb_surjective g ▸
        ((hu v π).1 ..).trans_ne (by simpa))) (Option.rec (H v ▸ inClass_of_isLatticeIn v hT.1 hT Y).1
        fun c _ _ ↦ by rw [hasJumps_of_cyclotomicGp_zpow _ (tateTwist_smul _), finrank_pi]; simp!)
        (finrank_pi _) i (S ..)]
      simp! [L, (he _).index_eq_card_range, ← sum_mul]; simp_rw [Finset.card_eq_sum_ones]; norm_cast
      grw [sum_complexEmbOf_le, hT.t_le.trans (le_mul_of_one_le_left' hT.rank_mem.1)]
      have := D.t_odd.pos.ne'
      simp [Embeddings.card, finrank_eq_two_mul_card_infinitePlace, field]; linarith

/-- A04 with the original independently chosen modulus for each block. -/
theorem A04 (hc : IsApt V c ϑ) {τ τ' S R} {R' : Y → _} (hT : IsRow D t τ R)
    (hC : ∀ x, IsLabelledColumn V t τ' (twistedLabel V c · * (X - 1) ^ t) S (R' x)) (ϵ :
  Sigma (@RowBlockIndex r t) ≃ n) π : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ T {T₀} (u : Y → _ →* Matrix n n
  O) (M : Option (Fin t) → ℕ), (∀ g, u π g = reindex ϵ ϵ (blockDiagonal' (blockRep T · g))) →
  (∀ x, IsLatticeIn (R' x) (u x)) → IsLatticeIn R T₀ → (∀ v : placesDividing D.E ℓ,
  T.comp (decompGroup _ (placeOver v.1)).subtype = T₀.comp (Subgroup.subtype _)) →
  ∑ i, O.normLength (blockLoss (blockRep T i) u (M i)) ≤ 4 * card r * D.f * loss D ℓ := by
  filter_upwards [A04_cut hc hT hC ϵ π] with O h T T₀ u M hπ Z Y H
  exact (blockMax_iff (fun (i : Option (Fin t)) m ↦ O.normLength (blockLoss (blockRep T i) u m))
    _).mp (fun N => h T u N hπ Z Y H) M

end

end RHRed.AHVRSeven
