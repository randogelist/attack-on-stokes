import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeDegree

/-!
# WX-01. One finite comparison for the whole strip

Fix the standards, auxiliary factor and Grand labels before choosing a
zero. A bound on the degrees at the good primes turns a bounded number
of trace identities into Euler lifts at every larger cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter Newton LanglandsAssembly TheEndOfRH

variable {F : LanglandsFamily} {f : ℂ → ℂ} {B C : EulerBranch}
    {d e : ℕ} {K : Type} [Field K] [NumberField K]

theorem LocalTraces.match_initial (t : LocalTraces B) (u : LocalTraces C) (r : ℕ)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m → m ≤ r →
      traceSeq B.coeff p m = traceSeq C.coeff p m) :
    PrimeMatch B.coeff C.coeff (r + 1) := by
  constructor
  · intro n hn
    by_contra h
    exact hn ((t.vanish n h).trans (u.vanish n h).symm)
  · filter_upwards [he] with p hp
    intro h m hm hlt
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
      (hp h m hm (Nat.lt_succ_iff.mp hlt))
  · refine ⟨t.bound + u.bound, add_nonneg t.nonneg u.nonneg, fun p hp m _ => ?_⟩
    have hn := pow_ne_zero m hp.ne_zero
    exact (norm_sub_le _ _).trans (add_le_add (t.estimate _ hn) (u.estimate _ hn))

/-- The two degrees are totals on the two sides. In particular the
auxiliary factor is counted on the source side. -/
def NewtonImage (F : LanglandsFamily) (f : ℂ → ℂ) : Prop :=
  ∃ (d e : ℕ) (M : EulerLift F f (max d e + 1)),
    DegreeBound (M.source.mul M.aux).coeff d ∧
    DegreeBound (EulerBranch.prod M.targets.term).coeff e

theorem NewtonImage.cofinal (h : NewtonImage F f) : CofinalEuler F f := by
  obtain ⟨d, e, M, hl, hr⟩ := h
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (max d e + 1)] with n hn
  exact ⟨⟨M.source, M.omissions, M.aux, M.targets,
    M.matchP.extend hl hr (Nat.lt_succ_self _) hn⟩⟩

theorem NewtonImage.transfer (h : NewtonImage F f) {s : ℂ} (hs : InCriticalStrip s)
    (hz : f s = 0) : ∃ g, F.nontrivialZero g s :=
  h.cofinal.transfer hs hz

/-- Assemble a witness from the two aggregate trace sequences. The
support and size estimates at bad primes are used only in match_initial. -/
theorem NewtonImage.of_traces (ho : OmitsFactors f B.value)
    (t : LocalTraces B) (u : LocalTraces C) (G : GrandEulerList F)
    (v : LocalTraces (EulerBranch.prod G.term))
    (hl : DegreeBound (B.mul C).coeff d) (hr : DegreeBound (EulerBranch.prod G.term).coeff e)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m → m ≤ max d e →
      traceSeq (B.mul C).coeff p m = traceSeq (EulerBranch.prod G.term).coeff p m) :
    NewtonImage F f :=
  ⟨d, e, ⟨B, ho, C, G, (t.mul u).match_initial v _ he⟩, hl, hr⟩

/-- Reuse an existing two-trace test, including its finite exception set.
When both total degrees are at most two it needs no phase information. -/
theorem PlaceTest.newton (M : PlaceTest F f K) {r : Fin M.targets.count → ℕ}
    (ha : DegreeBound M.aux.coeff d)
    (ht : ∀ i, DegreeBound (M.targets.term i).coeff (r i))
    (hs : Module.finrank ℚ K + d ≤ 2) (hg : ∑ i, r i ≤ 2) :
    NewtonImage F f := by
  refine ⟨2, 2, M.lift, ?_, ?_⟩
  · exact ((DegreeBound.standard M.source).add ha).mono hs
  · exact (DegreeBound.sum (c := fun i => (M.targets.term i).coeff) ht).mono hg

theorem PlaceTest.transfer_two (M : PlaceTest F f K) {r : Fin M.targets.count → ℕ}
    (ha : DegreeBound M.aux.coeff d)
    (ht : ∀ i, DegreeBound (M.targets.term i).coeff (r i))
    (hs : Module.finrank ℚ K + d ≤ 2) (hg : ∑ i, r i ≤ 2)
    {s : ℂ} (hstrip : InCriticalStrip s) (hz : f s = 0) : ∃ g, F.nontrivialZero g s :=
  (M.newton ha ht hs hg).transfer hstrip hz

/-- An explicit possible target description for the product of the
labelled standards. Zeros can pad the parameter list at ramified primes. -/
structure LocalParameters (B : EulerBranch) (d : ℕ) where
  param : ℕ → Fin d → ℂ
  bounded : ∀ p : ℕ, p.Prime → ∀ i, ‖param p i‖ ≤ 1
  support : ∀ n : ℕ, ¬IsPrimePow n → B.coeff n = 0
  powers : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
    traceSeq B.coeff p m = ∑ i, param p i ^ m

namespace LocalParameters

variable (Z : LocalParameters B d)

include Z in
theorem degree : DegreeBound B.coeff d :=
  DegreeBound.of_parameters (Eventually.of_forall fun p hp => ⟨Z.param p, Z.powers p hp⟩)

include Z in
theorem estimate (n : ℕ) : ‖B.coeff n‖ ≤ (d : ℝ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have h : ‖(m : ℂ) * B.coeff (p ^ m)‖ ≤ (d : ℝ) := by
      change ‖traceSeq B.coeff p m‖ ≤ _
      rw [Z.powers p hp m hm]
      calc
        _ ≤ ∑ i, ‖Z.param p i ^ m‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (Z.bounded p hp i)
        _ = _ := by simp
    rw [norm_mul, Complex.norm_natCast] at h
    exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hm : (1 : ℝ) ≤ m)).trans h
  · rw [Z.support n hn, norm_zero]
    exact Nat.cast_nonneg _

def traces : LocalTraces B where
  one := fun p => ∑ i, Z.param p i
  two := fun p => ∑ i, Z.param p i ^ 2
  prime := fun p hp => by simpa [traceSeq] using Z.powers p hp 1 (by decide)
  square := fun p hp => by simpa [traceSeq] using Z.powers p hp 2 (by decide)
  vanish := Z.support
  bound := d
  nonneg := Nat.cast_nonneg _
  estimate := fun n _ => Z.estimate n

end LocalParameters

/-- Compare directly with finite power sums of the target parameters.
The source sum uses the individual residue degrees, even at nonsplit p.
There is no auxiliary factor in this specialization. -/
theorem NewtonImage.of_places (S : PlaceStandard K) (ho : OmitsFactors f S.value)
    (G : GrandEulerList F) (Z : LocalParameters (EulerBranch.prod G.term) d)
    (he : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∀ m : ℕ, 0 < m →
      m ≤ max (Module.finrank ℚ K) d →
      PlaceLog.primeTrace (PlaceLog.retain S.deleted S.param) ⟨p, hp⟩ m =
        ∑ i, Z.param p i ^ m) :
    NewtonImage F f := by
  have hl : DegreeBound (S.branch.mul EulerBranch.unit).coeff (Module.finrank ℚ K) :=
    (DegreeBound.standard S).add DegreeBound.unit
  refine NewtonImage.of_traces (B := S.branch) (C := EulerBranch.unit) ho
    (LocalTraces.standard S) LocalTraces.unit G Z.traces hl Z.degree ?_
  filter_upwards [he] with p h
  intro hp m hm hd
  rw [Z.powers p hp m hm]
  have hu : (S.branch.mul EulerBranch.unit).coeff = S.branch.coeff := add_zero _
  rw [hu]
  exact (PlaceLog.trace_formula (PlaceLog.retain S.deleted S.param) ⟨p, hp⟩ m).trans
    (h hp m hm hd)

#print axioms LocalTraces.match_initial
#print axioms NewtonImage.cofinal
#print axioms NewtonImage.transfer
#print axioms PlaceTest.transfer_two
#print axioms LocalParameters.estimate
#print axioms NewtonImage.of_places

end Secondgen.Admission.OddURH.WX01

end
