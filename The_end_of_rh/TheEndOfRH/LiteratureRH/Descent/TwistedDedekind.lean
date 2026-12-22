import TheEndOfRH.LiteratureRH.Descent.TwistResidue

/-! A right-half-plane product of unitary Dirichlet twists representing
Dedekind zeta selects one principal character, necessarily untwisted.
For signed quotients only the net principal mass is asserted. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.TwistedDedekind
open Filter PoleBalance ProviderRH08Dirichlet UnitaryTwists TwistBalance
open scoped Topology Classical

theorem nonpositive {f : ℝ → ℂ} {d : ℤ} (h : HasOrder f d)
    (hz : Tendsto (fun x => dx x * f x) (𝓝[>] (1 : ℝ)) (𝓝 0)) : d ≤ 0 := by
  by_contra! hpos
  obtain ⟨c, hc, hl⟩ := h
  let k := (d-1).toNat
  have he : d = (k : ℤ) + 1 := by unfold k; omega
  have hh := (dx_zero.pow k).mul hz
  rw [mul_zero] at hh
  apply hc
  refine tendsto_nhds_unique hl (hh.congr' ?_)
  filter_upwards [dx_ne] with x hx
  rw [he, zpow_add₀ hx, zpow_natCast, zpow_one, mul_assoc]

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem signed (D : Fin n → Label) (t : Fin n → ℝ) (e : Fin n → ℤ)
    (h : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K s =
      ∏ i, value (D i) (shift (t i) s) ^ e i) (u : ℝ) (hu : u ≠ 0) :
    ∑ i, mass (D i) (t i) u * e i ≤ 0 := by
  have hv (r : ℝ) (x : ℂ) : shift r (shift (-u) x) = shift (r-u) x := by
    simp only [shift, Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  have he : (fun x : ℝ => NumberField.dedekindZeta K (shift (-u) x)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun x => ∏ i, value (D i) (shift (t i-u) x) ^ e i) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [hv] using h (shift (-u) x) (by simpa using (show 1 < x from hx))
  have ho := product (fun i (x : ℝ) => value (D i) (shift (t i-u) x))
    (fun i => mass (D i) (t i) u) e (fun i => single (D i) (t i) u) Finset.univ
  exact nonpositive (ho.congr he.symm) (TwistResidue.off_axis K (-u) (neg_ne_zero.mpr hu))

def Euler (K : Type) [Field K] [NumberField K] (D : Fin n → Label) (t : Fin n → ℝ) : Prop :=
  ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K s = ∏ i, value (D i) (shift (t i) s)

variable {D : Fin n → Label} {t : Fin n → ℝ}

theorem mass_nonneg (L : Label) (t u : ℝ) : 0 ≤ mass L t u := by
  unfold mass DirichletBalance.pole
  split_ifs <;> norm_num

theorem balance (h : Euler K D t) :
    ∑ i, mass (D i) (t i) 0 = 1 := by
  have he : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), NumberField.dedekindZeta K x =
      ∏ i, value (D i) (shift (t i) x) ^ (1 : ℤ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [zpow_one] using h x (show 1 < (x : ℂ).re from hx)
  simpa only [mul_one] using TwistBalance.dedekind (K := K) D t (fun _ => 1) he

theorem unshifted (h : Euler K D t) (i : Fin n) (hi : (D i).χ = 1) : t i = 0 := by
  by_contra hn
  have he : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K s =
      ∏ j, value (D j) (shift (t j) s) ^ (1 : ℤ) := by
    simpa only [zpow_one] using (show ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K s = ∏ j, value (D j) (shift (t j) s) from h)
  have hnpos : ∑ j, mass (D j) (t j) (t i) ≤ 0 := by
    simpa only [mul_one] using signed (K := K) D t (fun _ => 1) he (t i) hn
  have hb : mass (D i) (t i) (t i) ≤ 0 :=
    (Finset.single_le_sum (f := fun j => mass (D j) (t j) (t i))
      (fun _ _ => mass_nonneg _ _ _) (Finset.mem_univ i)).trans hnpos
  simp [mass, DirichletBalance.pole, hi] at hb

theorem unique (h : Euler K D t) : ∃! i, (D i).χ = 1 := by
  have hs := balance h
  have hex : ∃ i, (D i).χ = 1 := by
    by_contra! hn
    have hzero : ∑ i, mass (D i) (t i) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [mass, DirichletBalance.pole, hn i]
    exact zero_ne_one (hzero.symm.trans hs)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => mass (D k) (t k) 0) (Finset.mem_univ i)
  have hj' : j ∈ (Finset.univ : Finset (Fin n)).erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hb := Finset.single_le_sum (f := fun k => mass (D k) (t k) 0)
    (fun _ _ => mass_nonneg _ _ _) hj'
  have hi1 : mass (D i) (t i) 0 = 1 := by simp [mass, DirichletBalance.pole, unshifted h i hi, hi]
  have hj1 : mass (D j) (t j) 0 = 1 := by simp [mass, DirichletBalance.pole, unshifted h j hj, hj]
  rw [hi1, hs] at he
  rw [hj1] at hb
  omega

def continuation (h : Euler K D t) : DedekindContinuation K where
  value := fun s => ∏ i, value (D i) (shift (t i) s)
  holomorphic := by
    refine DifferentiableOn.fun_finsetProd (fun i _ => ?_)
    intro s hs
    letI := (D i).positive
    have hr : shift (t i) s ≠ 1 ∨ (D i).χ ≠ 1 := by
      by_cases hi : (D i).χ = 1
      · left
        simpa [shift, unshifted h i hi] using (show s ≠ 1 from hs)
      · exact Or.inr hi
    have hd : DifferentiableAt ℂ (shift (t i)) s := by unfold shift; fun_prop
    exact ((DirichletCharacter.differentiableAt_LFunction (D i).χ _ hr).comp s hd).differentiableWithinAt
  euler_agreement := fun s hs => (h s hs).symm

/-- No cancellation is possible in the open strip. Each factor is read at
its original argument after undoing the unitary translation. -/
theorem factor_iff (h : Euler K D t) :
    DedekindFieldRH K ↔ ∀ i (s : ℂ), InCriticalStrip s →
      value (D i) s = 0 → s.re = (1 : ℝ) / 2 := by
  constructor
  · intro hd i s hs hz
    let x := s - (t i : ℂ) * Complex.I
    have he : shift (t i) x = s := sub_add_cancel _ _
    have hx : InCriticalStrip x := (strip_shift (t i) x).mp (by rw [he]; exact hs)
    have hv : (continuation h).value x = 0 := by
      change ∏ j, value (D j) (shift (t j) x) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he, hz])
    rw [← he, re_shift]
    exact hd.2 (continuation h) x hx hv
  · intro hf
    refine ⟨⟨continuation h⟩, ?_⟩
    intro f s hs hz
    rw [f.eq_of_strip (continuation h) hs] at hz
    change ∏ j, value (D j) (shift (t j) s) = 0 at hz
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    simpa only [re_shift] using hf i _ ((strip_shift (t i) s).mpr hs) hi

theorem of_dirichlet (h : Euler K D t) (hd : CX_RH02) : DedekindFieldRH K := by
  apply (factor_iff h).mpr
  intro i s hs hz
  exact (DirichletProductTransfer.levels_iff.mpr hd).2 (D i) s ⟨hs, hz⟩

theorem field (h : Euler K D t) (F : RHFamilyData) (hu : UNIVERSAL_RH (CanonicalProviders.root F)) :
    DedekindFieldRH K :=
  (ProviderRH03.field_iff F hu).mpr ⟨continuation h⟩

#print axioms signed
#print axioms unshifted
#print axioms unique
#print axioms continuation
#print axioms factor_iff
#print axioms of_dirichlet
#print axioms field
end TheEndOfRH.LiteratureRH.Descent.TwistedDedekind
