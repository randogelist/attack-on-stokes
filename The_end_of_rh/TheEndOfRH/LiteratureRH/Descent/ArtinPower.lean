import TheEndOfRH.LiteratureRH.Descent.ArtinJoint

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinPower
open ProviderRH07Euler ProviderRH08

theorem regularPower {f g : ℂ → ℂ} {m : ℤ} (hm : 0 < m)
    (hf : MeromorphicOn f Set.univ) (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → f s ^ m = g s) (s : ℂ) :
    0 ≤ meromorphicOrderAt f s := by
  have ha : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hp : MeromorphicOn (f ^ m) Set.univ := fun z hz => (hf z hz).zpow m
  have h := (ha s (Set.mem_univ s)).meromorphicOrderAt_nonneg
  have eq := germs hp (fun z hz => (ha z hz).meromorphicAt) he s
  rw [← meromorphicOrderAt_congr eq, meromorphicOrderAt_zpow (hf s (Set.mem_univ s))] at h
  by_cases ho : meromorphicOrderAt f s = ⊤
  · rw [ho]
    exact le_top
  rw [← WithTop.coe_untop₀_of_ne_top ho, ← WithTop.coe_mul,
    ← WithTop.coe_zero, WithTop.coe_le_coe] at h
  rw [← WithTop.coe_untop₀_of_ne_top ho, ← WithTop.coe_zero, WithTop.coe_le_coe]
  by_contra! hneg
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hm hneg)

structure Data (a : ℂ → ℂ) where
  f : ℂ → ℂ
  meromorphic : MeromorphicOn f Set.univ
  right : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ f s = a s
  m : ℤ
  positive : 0 < m
  g : ℂ → ℂ
  entire : Differentiable ℂ g
  power : ∀ s : ℂ, 1 < s.re → a s ^ m = g s

theorem continuation {a : ℂ → ℂ} (P : Data a) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = a s := by
  refine ⟨toMeromorphicNFOn P.f Set.univ, ?_, ?_⟩
  · intro s
    apply regular P.meromorphic
    apply regularPower P.positive P.meromorphic P.entire
    intro z hz
    rw [(P.right z hz).2]
    exact P.power z hz
  · intro s hs
    exact (preserve P.meromorphic s (P.right s hs).1).trans (P.right s hs).2

theorem literal {A : ArtinHolomorphyData} (w : ∃ L, A.irreducibleNontrivial L)
    (p : ∀ L, A.irreducibleNontrivial L → Nonempty (Data (A.eulerValue L))) :
    CX_RH08 A := by
  refine ⟨w, ?_⟩
  intro L hL
  obtain ⟨P⟩ := p L hL
  exact continuation P

theorem power_iff {a f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hr : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ f s = a s)
    (n : ℕ) (hn : 0 < n) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = a s) ↔
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = a s ^ n) := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨fun s => g s ^ n, by fun_prop, fun s hs => congrArg (fun z : ℂ => z ^ n) (he s hs)⟩
  · rintro ⟨g, hg, he⟩
    refine continuation ⟨f, hf, hr, (n : ℤ), by exact_mod_cast hn, g, hg, ?_⟩
    intro s hs
    rw [zpow_natCast, he s hs]

#print axioms power_iff
#print axioms regularPower
#print axioms literal
end TheEndOfRH.LiteratureRH.Descent.ArtinPower
