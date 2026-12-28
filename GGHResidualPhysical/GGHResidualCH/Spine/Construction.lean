import GGHResidualCH.Spine.Budget
import GGHResidualCH.Spine.Elementary
import GGHResidualCH.Spine.Action

/-! Sharp threshold and a coherent family of arbitrarily small residuals. -/
noncomputable section
namespace GGHResidualCH
open Set RiemannWetzel
set_option autoImplicit false

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def FiniteJets (E : Set ℝ) (Γ : Set (ℝ → Z)) : Prop :=
  ∀ t ∈ E, ∀ m : ℕ,
    ((fun r : ℝ → Z => fun i : Fin (m+1) => iteratedDeriv i.val r t) '' Γ).Countable

def ContainsProfile (P : (ℝ → Z) → Prop) (h l q : Z) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ f : Fn, Seed f → P (force h l q c f)

def Profile (h l q : Z) (r : ℝ → Z) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ f : Fn, Seed f ∧ r = force h l q c f

structure Strong (P : (ℝ → Z) → Prop) (h l q : Z) (E : Set ℝ)
    (Γ : Set (ℝ → Z)) : Prop extends Family P E Γ where
  profile : ∀ r ∈ Γ, Profile h l q r
  jets : FiniteJets E Γ

def GWplus (P : (ℝ → Z) → Prop) (h l q : Z) (E : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Γ : Set (ℝ → Z), ¬ Γ.Countable ∧ Strong P h l q E Γ ∧
    ∀ r ∈ Γ, budget r < ε

def ScalarSource (E : Set ℝ) : Prop :=
  ∃ S : Set Fn, ¬ S.Countable ∧ (∀ f ∈ S, Seed f) ∧
    ∀ t ∈ E, {f | f ∈ S ∧ ¬ GoodAt f (t : ℂ)}.Countable

theorem bx04_source (E : Set ℝ) (he : Cardinal.mk E ≤ Cardinal.aleph 1) :
    ScalarSource E := by
  obtain ⟨S, hu, hs, hj⟩ := scalarFamily E he
  exact ⟨S, hu, fun f hf => seed_of_admissible (hs f hf), hj⟩

theorem bx09_source (E : Set ℝ) (he : Cardinal.mk E ≤ Cardinal.aleph 1) :
    ScalarSource E := by
  obtain ⟨S, hu, hs, hj⟩ := Elementary.bx09 E he
  exact ⟨S, hu, fun f hf => ⟨(hs f hf).1, (hs f hf).2.1, (hs f hf).2.2⟩, hj⟩

theorem Profile.analytic {r : ℝ → Z} {h l q : Z} (hr : Profile h l q r) :
    AnalyticOnNhd ℝ r univ := by
  obtain ⟨c, _, f, hf, rfl⟩ := hr
  exact force_analytic h l q c hf

theorem bx05_transfer {P : (ℝ → Z) → Prop} {h l q : Z} (hh : h ≠ 0)
    (hp : ContainsProfile P h l q) {E : Set ℝ} (src : ScalarSource E) :
    GWplus P h l q E := by
  obtain ⟨S, hu, hs, hj⟩ := src
  intro ε hε
  obtain ⟨c, hc, U, hU, hunc, hsmall⟩ := bx06 h l q hu hs ε hε
  let F := force h l q c
  have hass (f : Fn) (hf : f ∈ U) : Seed f := hs f (hU hf)
  have hi : InjOn F U := fun _ hf _ hg he =>
    bx02_recover hh l q hc (hass _ hf) (hass _ hg) he
  have hu' : ¬ (F '' U).Countable := fun hcnt =>
    hunc (countable_of_injective_of_countable_image hi hcnt)
  have pr : ∀ r ∈ F '' U, Profile h l q r := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨c, hc, f, hass f hf, rfl⟩
  have counts : PointCount E (F '' U) := by
    intro t ht
    have hc0 := jets_countable h l q c hs t (hj t ht) 0
    simp only [iteratedDeriv_zero] at hc0
    apply hc0.mono
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hU hf, rfl⟩
  have jets : FiniteJets E (F '' U) := by
    intro t ht m
    apply (finite_jets_countable h l q c hs t (hj t ht) m).mono
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hU hf, rfl⟩
  refine ⟨F '' U, hu', ⟨⟨?_, ?_, ?_, ?_, counts⟩, pr, jets⟩, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hp c hc f (hass f hf)
  · intro r hr t _
    exact (pr r hr).analytic t (mem_univ t)
  · rintro _ ⟨f, hf, rfl⟩
    exact bx02_budget hh l q hc (hass f hf)
  · exact fun r hr s hs' => eq_of_real_interval (pr r hr).analytic (pr s hs').analytic
  · rintro _ ⟨f, hf, rfl⟩
    exact hsmall f hf

theorem forget_profile {P : (ℝ → Z) → Prop} {h l q : Z} {E : Set ℝ}
    (hw : GWplus P h l q E) : GW P E := by
  intro ε hε
  obtain ⟨Γ, hΓ, h, hcost⟩ := hw ε hε
  exact ⟨Γ, hΓ, h.toFamily, hcost⟩

theorem bx07 {P : (ℝ → Z) → Prop} {h l q : Z} (hh : h ≠ 0)
    (hp : ContainsProfile P h l q) {E : Set ℝ} (hE : E ⊆ unitTimes) :
    (GWplus P h l q E ↔ GW P E) ∧ (GW P E ↔ Cardinal.mk E ≤ Cardinal.aleph 1) := by
  have go : Cardinal.mk E ≤ Cardinal.aleph 1 → GWplus P h l q E :=
    fun he => bx05_transfer hh hp (bx04_source E he)
  exact ⟨⟨forget_profile, fun h => go (bx03 hE h)⟩,
    ⟨bx03 hE, fun he => forget_profile (go he)⟩⟩

theorem bx08 {P : (ℝ → Z) → Prop} {h l q : Z} (hh : h ≠ 0)
    (hp : ContainsProfile P h l q) : CH ↔ GW P unitTimes :=
  intervalCH.symm.trans (bx07 hh hp (E := unitTimes) (Subset.refl _)).2.symm

theorem bx09_independent {P : (ℝ → Z) → Prop} {h l q : Z} (hh : h ≠ 0)
    (hp : ContainsProfile P h l q) : CH ↔ GW P unitTimes :=
  ⟨fun hc => forget_profile (bx05_transfer hh hp (bx09_source _ (intervalCH.mpr hc))),
    fun hw => intervalCH.mp (bx03 (Subset.refl _) hw)⟩

def Coherent (P : (ℝ → Z) → Prop) (Γ : Set (ℝ → Z)) : Prop :=
  Family P unitTimes Γ ∧ Window.Tails budget Γ

theorem Coherent.ch {P : (ℝ → Z) → Prop} {Γ : Set (ℝ → Z)}
    (hw : Coherent P Γ) : CH := by
  apply intervalCH.mp
  apply bx03_upper (Subset.refl _) hw.1
  intro hc
  exact hw.2 1 one_pos (hc.mono fun _ hr => hr.1)

theorem coherent_of_plus {P : (ℝ → Z) → Prop} {h l q : Z}
    (hw : GWplus P h l q unitTimes) :
    ∃ Γ : Set (ℝ → Z), Coherent P Γ ∧ Strong P h l q unitTimes Γ := by
  classical
  have pick (n : ℕ) := hw (1 / ((n:ℝ) + 1)) (by positivity)
  choose U hu hs hb using pick
  let Γ := ⋃ n, U n
  have allU (A : (ℝ → Z) → Prop) (hA : ∀ n, ∀ r ∈ U n, A r) :
      ∀ r ∈ Γ, A r := by
    intro r hr
    obtain ⟨n, hn⟩ := mem_iUnion.mp hr
    exact hA n r hn
  have pc : PointCount unitTimes Γ := by
    intro t ht
    unfold Γ
    rw [Set.image_iUnion]
    exact countable_iUnion fun n => (hs n).counts t ht
  have hj : FiniteJets unitTimes Γ := by
    intro t ht m
    unfold Γ
    rw [Set.image_iUnion]
    exact countable_iUnion fun n => (hs n).jets t ht m
  have pr : ∀ r ∈ Γ, Profile h l q r := allU _ fun n => (hs n).profile
  have hf : Family P unitTimes Γ :=
    ⟨allU _ (fun n => (hs n).realizes), allU _ (fun n => (hs n).analytic),
     allU _ (fun n => (hs n).positive),
     fun r hr s hv => eq_of_real_interval (pr r hr).analytic (pr s hv).analytic, pc⟩
  refine ⟨Γ, ⟨hf, ?_⟩, ⟨hf, pr, hj⟩⟩
  intro ε hε hc
  obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
  have he : 1 / ((n:ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (by linarith)
  apply hu n
  apply hc.mono
  intro r hr
  change r ∈ Γ ∧ budget r < ε
  exact ⟨mem_iUnion.mpr ⟨n, hr⟩, (hb n r hr).trans he⟩

theorem ch_iff_coherent {P : (ℝ → Z) → Prop} {h l q : Z} (hh : h ≠ 0)
    (hp : ContainsProfile P h l q) :
    CH ↔ ∃ Γ : Set (ℝ → Z), Coherent P Γ := by
  constructor
  · intro hc
    obtain ⟨Γ, hw, _⟩ := coherent_of_plus (bx05_transfer hh hp
      (bx04_source unitTimes (intervalCH.mpr hc)))
    exact ⟨Γ, hw⟩
  · rintro ⟨Γ, hw⟩
    exact hw.ch

end GGHResidualCH
end
