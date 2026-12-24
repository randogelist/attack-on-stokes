import Spine.BondConcreteFK

namespace IsingMatching

noncomputable def bondF (R : ℕ) (v : ℝ) : ℝ :=
  ((R : ℝ) + 1) * bondC R v - bondZ R v

theorem BOND_FINITE_ROOT_EXISTS (n : ℕ)
    (hzero : bondW (n+1) 0 = 0) (hone : bondW (n+1) 1 = 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, bondW (n+1) r = IsingCriticality.rootLevel n :=
  IsingCriticality.finiteRoot_exists (bondW (n+1)) n
    (BOND_OBSERVABLE_CONTINUOUS (n+1)).continuousOn hzero hone

theorem BOND_FINITE_ROOT_UNIQUE (n : ℕ)
    (hm : StrictMonoOn (bondW (n+1)) (Set.Icc 0 1))
    {r s : ℝ} (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1)
    (hrf : bondW (n+1) r = IsingCriticality.rootLevel n)
    (hsf : bondW (n+1) s = IsingCriticality.rootLevel n) : r = s :=
  IsingCriticality.finiteRoot_unique (bondW (n+1)) n hm hr hs hrf hsf

theorem BOND_ACTIVITY_ROOT (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hroot : bondW (n+1) r = IsingCriticality.rootLevel n) :
    bondF (n+1) (IsingCriticality.activityOfProbability r) = 0 := by
  let v := IsingCriticality.activityOfProbability r
  have hv : 0 ≤ v := by
    dsimp [v, IsingCriticality.activityOfProbability]
    exact div_nonneg hr0 (by linarith)
  have hc := BOND_ACTIVITY_COORDINATE (n+1) v hv
  have hi : IsingCriticality.probabilityOfActivity v = r :=
    IsingCriticality.probability_activity_inverse hr1
  rw [hi, hroot] at hc
  have hz := BOND_PARTITION_POS (n+1) v hv
  unfold IsingCriticality.rootLevel at hc
  have hh := (div_eq_div_iff (by positivity : (n : ℝ)+2 ≠ 0) (ne_of_gt hz)).mp hc
  change bondF (n+1) v = 0
  unfold bondF
  push_cast
  linarith

end IsingMatching
