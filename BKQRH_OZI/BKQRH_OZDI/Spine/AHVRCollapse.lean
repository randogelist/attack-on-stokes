import BKQRH_OZDI.Spine.TwoCXAdmission
open Filter Topology
namespace BKQRH_OZDI.AHVR
open FourierCertificate

theorem collapse_receiver (R : ℕ → ℂ) (e : ℕ → ℝ)
    (hBound : ∀ n, ‖R n - 1‖ ≤ e n)
    (hError : Tendsto e atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) hBound hError

def StrictDeficit (D : ℕ → ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ N : ℕ, ∃ n ≥ N, e ≤ D n

theorem deficit_nonvanishing (D : ℕ → ℝ) (a : ℂ)
    (hCollapse : a = 0 → Tendsto D atTop (𝓝 0))
    (hDeficit : StrictDeficit D) : a ≠ 0 := by
  intro ha
  obtain ⟨e, he, hw⟩ := hDeficit
  have ht := hCollapse ha
  have hev : ∀ᶠ n in atTop, D n < e :=
    ht.eventually (gt_mem_nhds he)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn, hd⟩ := hw N
  exact (not_lt_of_ge hd) (hN n hn)

def ArithmeticSeparation (GR RH_AHVR : Prop)
    (D : Probe → ℕ → ℝ) : Prop :=
  GR → RH_AHVR → ∀ P : Probe, P ≠ 0 → StrictDeficit (D P)

theorem conditional_OZDI (GR RH_AHVR : Prop)
    (D : Probe → ℕ → ℝ)
    (hGR : GR) (hRH : RH_AHVR)
    (hCollapse : ∀ P : Probe, value P = 0 → Tendsto (D P) atTop (𝓝 0))
    (hSeparation : ArithmeticSeparation GR RH_AHVR D) :
    OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q h
  by_contra hn
  have hz : value (P - Q) = 0 := by
    unfold value
    rw [map_sub, h, sub_self]
  exact deficit_nonvanishing (D (P - Q)) (value (P - Q))
    (hCollapse (P - Q)) (hSeparation hGR hRH (P - Q) (sub_ne_zero.mpr hn)) hz

end BKQRH_OZDI.AHVR
#print axioms BKQRH_OZDI.AHVR.conditional_OZDI
