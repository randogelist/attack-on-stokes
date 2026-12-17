import OZDI.main

noncomputable section
namespace BKQRHDualHB

def displacement (e : ℝ) : ℝ := e / (1 + e) / 32

theorem displacement_pos {e : ℝ} (he : 0 < e) :
    0 < displacement e := by
  unfold displacement
  positivity

theorem displacement_lt {e : ℝ} (he : 0 ≤ e) :
    displacement e < 1 / 32 := by
  unfold displacement
  have hd : 0 < 1 + e := by linarith
  have h : e / (1 + e) < 1 := (div_lt_iff₀ hd).2 (by linarith)
  linarith

theorem energy_exclusion (U : OZDI.ZeroFamily) (hu : OZDI.URH U)
    (e : ℝ) (he : 0 ≤ e)
    (hc : 0 < e → ∃ L : U.Object,
      U.zero L ((1 / 2 : ℂ) + (displacement e : ℂ))) :
    e = 0 := by
  by_contra hn
  have hp : 0 < e := lt_of_le_of_ne he (Ne.symm hn)
  obtain ⟨L, hz⟩ := hc hp
  have hline := hu L _ hz
  simp [Complex.add_re, Complex.ofReal_re] at hline
  have hpos := displacement_pos hp
  linarith

end BKQRHDualHB
#print axioms BKQRHDualHB.energy_exclusion
