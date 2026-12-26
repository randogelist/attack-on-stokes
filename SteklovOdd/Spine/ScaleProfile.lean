import Spine.FeatureProfile
import Spine.ScaleFeature

/-! The finite profiles are concave on every fixed interior range
once the degree of the polynomial kernel is sufficiently high. -/

namespace SteklovOdd

open Set Filter

noncomputable def scaleProfile (N : ℕ) := featureProfile (scaleFeature N)

theorem scaleFeature_model {N : ℕ} (hN : 0 < N) :
    FeatureModel (scaleFeature N) (scaleFold N) := by
  constructor
  · intro t ht
    exact ⟨continuous_scaleFold N t, antitoneOn_scaleFold N ht, scaleFold_pos N hN ht⟩
  · intro t _
    exact featureA_fold _ _ (fun x _ y _ => scaleFeature_gram N t x y)

theorem scaleProfile_pos {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < scaleProfile N t := by
  obtain ⟨_, _, _, _, U, hU, _⟩ := (scaleFeature_model hN).maximizer ht
  unfold scaleProfile
  rw [hU]
  exact mul_pos (half_pos ht.1) U.hp

theorem eventually_concaveOn_scaleProfile {b : ℝ} (hb : b ∈ Ioo 0 1) :
    ∀ᶠ N : ℕ in atTop, ConcaveOn ℝ (Ioo 0 b) (scaleProfile N) := by
  filter_upwards [eventually_gt_atTop 0, eventually_scaleFold_gap hb] with N hN hg
  have hm := scaleFeature_model hN
  exact concaveOn_of_fold_contacts hb.2.le hm.good
    (fun _ ht _ hu htu _ hs => scaleFold_le N ht hu htu hs) hg hm.monotone hm.contact

end SteklovOdd
