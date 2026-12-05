import AttackOnCollatz.BalancedPeriodicity
import AttackOnCollatz.Providers.PetojevicTamura.QuantitativeRate
import AttackOnCollatz.Providers.PetojevicTamura.ResidueCorrespondence

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- Literal compatibility: the imported shortcut on positive naturals
has exactly the local iterates after forgetting positivity. -/
theorem provider_iterate_eq (t : ℕ) (a : ℕ+) :
    ((PetojevicTamura.T^[t]) a : ℕ) = iterate t (a : ℕ) := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih]
    rfl

theorem provider_oddCount_eq (t : ℕ) (a : ℕ+) :
    PetojevicTamura.oddCount t a=oddCount t (a : ℕ) := by
  rw [oddCount_eq_sum]
  unfold PetojevicTamura.oddCount
  apply Finset.sum_congr rfl
  intro j hj
  rw [provider_iterate_eq]

theorem provider_balanced_imp_local (t : ℕ) (a b : ℕ+) (d : ℕ)
    (hshift : (b : ℕ)=(a : ℕ)+d)
    (h : PetojevicTamura.Balanced t a b) :
    balancedMerge t d (a : ℕ) := by
  obtain ⟨he,hc⟩ := h
  have hev := congrArg (fun x : ℕ+ => (x : ℕ)) he
  rw [provider_iterate_eq,provider_iterate_eq,hshift] at hev
  rw [provider_oddCount_eq,provider_oddCount_eq,hshift] at hc
  exact ⟨t,le_rfl,hev,hc⟩

/-- Inject local bad residues into the imported signed-chain exceptional
set. The zero residue is represented by the strictly positive q+r. -/
theorem badResidues_card_le_provider (t d : ℕ) :
    (badCoalescenceResidues t d).card ≤
      (PetojevicTamura.ResidueCorrespondence.exceptionalResidues t (d : ℤ)).card := by
  classical
  let q : ℕ := 2^t
  have hq : 0<q := by dsimp [q]; positivity
  let f : ℕ → Fin (2^t) := fun r =>
    PetojevicTamura.ResidueCorrespondence.residueOf t ((q+r : ℕ) : ℤ)
  have hfval : ∀ r<q, (f r).val=r := by
    intro r hr
    change ((((q+r : ℕ) : ℤ)%(2 : ℤ)^t).toNat)=r
    rw [← Int.natCast_pow,← Int.natCast_emod,Int.toNat_natCast]
    change (q+r)%q=r
    calc
      _=r%q := by simp
      _=_ := Nat.mod_eq_of_lt hr
  apply Finset.card_le_card_of_injOn f
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hrl : r<q := Finset.mem_range.mp hr'.1
    let a : ℕ+ := ⟨q+r,by omega⟩
    let b : ℕ+ := ⟨q+r+d,by omega⟩
    have hs : ((b : ℕ) : ℤ)=(a : ℕ)+(d : ℤ) := by
      dsimp [a,b]
      push_cast
      ring
    have hshift : (b : ℕ)=(a : ℕ)+d := rfl
    have hnot : ¬ PetojevicTamura.Balanced t a b := by
      intro hb
      have hm := provider_balanced_imp_local t a b d hshift hb
      have hm' : balancedMerge t d (2^t*1+r) := by
        simpa [a,q] using hm
      exact hr'.2 ((balancedMerge_add_pow t d 1 r).mp hm')
    exact (PetojevicTamura.ResidueCorrespondence.mem_exceptionalResidues_iff
      t (d : ℤ) a b hs).mpr hnot
  · intro r hr s hs he
    have hr' : r<q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hs' : s<q := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hv := congrArg Fin.val he
    rwa [hfval r hr',hfval s hs'] at hv

theorem badResidues_fraction_le_provider (t d : ℕ) :
    ((badCoalescenceResidues t d).card : ℝ)/(2 : ℝ)^t ≤
      UniformCoalescence.survival t ⟨0,(d : ℤ)⟩ := by
  rw [← PetojevicTamura.ResidueCorrespondence.exceptional_fraction_eq_survival]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast badResidues_card_le_provider t d

/-- Candidate inhabitant of the exact former coalescence input.
The proof consumes the pinned upstream proof source, not a local axiom. -/
theorem native_balancedCoalescenceEstimate : BalancedCoalescenceEstimate := by
  obtain ⟨C,hC,h⟩ := ProviderRate.quantitative_signed_survival
  refine ⟨C,hC,?_⟩
  intro t d ht hd
  exact (badResidues_fraction_le_provider t d).trans (h t d ht hd)

end AttackOnCollatz
