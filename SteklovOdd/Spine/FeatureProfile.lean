import Spine.FeatureTrial
import Spine.FeatureDominance
import Spine.FeatureNormalize
import Spine.FoldConcavity

namespace SteklovOdd

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure FeatureModel (X : C(ℝ, E)) (K : ℝ → ℝ → ℝ) : Prop where
  good : ∀ t ∈ Ioo (0 : ℝ) 1, GoodFold (K t)
  repr : ∀ t ∈ Ioo (0 : ℝ) 1, RepresentsFold (featureA (dilateFeature X t)) (K t)

variable {X : C(ℝ, E)} {K : ℝ → ℝ → ℝ}

theorem FeatureModel.maximizer (M : FeatureModel X K) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ c : E, ‖c‖ = 1 ∧ featureTrial X c t = featureProfile X t ∧
      (∀ d : E, featureTrial X d t ≤ featureProfile X t * ‖d‖ ^ 2) ∧
      ∃ U : FoldEigen (K t), featureProfile X t = t / 2 * U.p ∧
        U.rate = (featureV (dilateFeature X t) c 1) ^ 2 / 2 := by
  let Y := dilateFeature X t
  have hk := M.good t ht
  have ha := M.repr t ht
  obtain ⟨c, p, hc, hp, he, hu, hn⟩ := feature_maximum Y (hk.map ha) (hk.row ha)
  obtain ⟨hu1, hbound⟩ := feature_dominance Y hk ha hp he hu hn
  obtain ⟨U, hU, hrate⟩ := feature_normalize Y ha hp he hu hn hu1
  have htrial : featureTrial X c t = t / 2 * p := by
    rw [featureTrial_eq X c ht.1, inner_featureH, hn]
  have hle (d : E) : featureTrial X d t ≤ t / 2 * p * ‖d‖ ^ 2 := by
    rw [featureTrial_eq X d ht.1, mul_assoc (t / 2) p]
    exact mul_le_mul_of_nonneg_left (hbound d) (half_pos ht.1).le
  have hs : featureProfile X t = t / 2 * p := by
    refine IsGreatest.csSup_eq ?_
    constructor
    · exact ⟨c, hc, htrial.symm⟩
    · rintro z ⟨d, hd, rfl⟩
      simpa only [hd, one_pow, mul_one] using hle d
  exact ⟨c, hc, htrial.trans hs.symm, by rw [hs]; exact hle, U, by rw [hs, hU], hrate⟩

theorem FeatureModel.trial_le (M : FeatureModel X K) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (d : E) : featureTrial X d t ≤ featureProfile X t * ‖d‖ ^ 2 := by
  obtain ⟨_, _, _, h, _⟩ := M.maximizer ht
  exact h d

theorem FeatureModel.unit_le (M : FeatureModel X K) {t : ℝ} (ht : t ∈ Ioo 0 1)
    {d : E} (hd : ‖d‖ = 1) : featureTrial X d t ≤ featureProfile X t := by
  simpa only [hd, one_pow, mul_one] using M.trial_le ht d

theorem FeatureModel.monotone (M : FeatureModel X K) :
    MonotoneOn (featureProfile X) (Ioo (0 : ℝ) 1) := by
  intro t ht u hu htu
  obtain ⟨c, hc, he, _⟩ := M.maximizer ht
  rw [← he]
  exact (featureTrial_mono X c htu).trans (M.unit_le hu hc)

theorem FeatureModel.contact (M : FeatureModel X K) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    Nonempty (FoldContact (K t) (featureProfile X) t) := by
  obtain ⟨c, hc, he, _, U, hU, hr⟩ := M.maximizer ht
  refine ⟨⟨U, hU, featureTrial X c, ?_, he, fun x hx => M.unit_le hx hc⟩⟩
  rw [hr]
  exact featureTrial_deriv X c t

end SteklovOdd
