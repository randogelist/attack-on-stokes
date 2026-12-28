import CanonicalURH.M149Transfer.Spine.Terminal

/-! A residue bound can be applied before minimizing over the vectors.
All the vectors in a block are tested at the same grid point. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
open Filter

namespace Blocks
variable {L : ℕ} (B : Blocks L)

/-- Consequence of pole isolation near a fixed off-line zero in BX42 and BX45.
The exponential lower bound on the short interval is still analytic work. -/
def LocalLoss : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ J : ℕ in atTop, ∃ z : ℂ,
    Grid J z ∧ a ≤ margin z ∧ ∀ q : Coeff L,
      (J : ℝ)^2 * ‖peval q z‖^2 ≤ C * B.cost J q

theorem score_of_localLoss (h : B.LocalLoss) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, c * (J : ℝ)^2 ≤ B.score J := by
  obtain ⟨a,C,ha,hC,h⟩ := h
  refine ⟨a^(2*L)/C,by positivity,?_⟩
  filter_upwards [h] with J hJ
  obtain ⟨z,hz,hm,hq⟩ := hJ
  have hp : (J : ℝ)^2 / C ≤ B.price J z := by
    unfold price
    apply le_csInf
    · exact ⟨B.cost J (unitPoly L),unitPoly L,eval_unitPoly L z,rfl⟩
    · rintro _ ⟨q,he,rfl⟩
      have hh := hq q
      rw [he, norm_one, one_pow, mul_one, mul_comm C] at hh
      exact (div_le_iff₀ hC).mpr hh
  calc
    _ = a^(2*L) * ((J : ℝ)^2 / C) := by ring
    _ ≤ margin z^(2*L) * B.price J z :=
      mul_le_mul (pow_le_pow_left₀ ha.le hm _) hp (by positivity)
        (pow_nonneg (ha.le.trans hm) _)
    _ ≤ B.score J := B.at_most_score hz

end Blocks

def Seed (W : Window) : Prop :=
  ∃ L, Allowed L ∧ PolyCap (W L).mu ∧ (W L).LateSmall

def Loss (W : Window) : Prop := ∀ L, Allowed L → (W L).LocalLoss

theorem seed_of_spectral {W : Window} (h : W.Spectral) : Seed W := by
  obtain ⟨L,hl,hp,ho⟩ := h
  exact ⟨L,hl,hp,(W L).lateSmall_of_often ho⟩

theorem loss_excluded {W : Window} (h : W.Small86) (hb : Loss W) : False :=
  Window.reject h fun L hL => (W L).score_of_localLoss (hb L hL)

end UniversalRHTransfer
end
