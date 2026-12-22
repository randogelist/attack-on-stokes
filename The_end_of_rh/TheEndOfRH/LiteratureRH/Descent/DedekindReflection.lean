import TheEndOfRH.LiteratureRH.Descent.DedekindResidual

/-! Reflection reduces the open-left-half-plane order checks to the
right half of the critical strip. The factor at zero is included explicitly. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindReflection
open Filter PoleBalance DedekindEdge
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}

theorem order_one (e : Agrees K f) (hm : MeromorphicAt f 1) :
    meromorphicOrderAt f 1 = -1 := by
  have hp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨PoleBalance.right, ?_⟩
    filter_upwards [dx_ne] with x hx
    exact sub_ne_zero.mp hx
  have hd : HasOrder (fun x : ℝ => f x) 1 := by
    refine (PoleBalance.dedekind K).congr ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (e x (show 1 < (x : ℂ).re from hx)).symm
  cases ho : meromorphicOrderAt f 1 with
  | top =>
    have hz := hp.eventually (meromorphicOrderAt_eq_top_iff.mp ho)
    obtain ⟨c, hc, hl⟩ := hd
    exfalso
    apply hc
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
    filter_upwards [hz] with x hx
    change (0 : ℂ) = dx x ^ (1 : ℤ) * f x
    rw [hx, mul_zero]
  | coe n =>
    obtain ⟨g, hg, hn, he⟩ := (meromorphicOrderAt_eq_int_iff hm).mp ho
    have hg' : HasOrder (fun x : ℝ => f x) (-n) := by
      refine ⟨g 1, hn, (hg.continuousAt.tendsto.comp PoleBalance.right).congr' ?_⟩
      filter_upwards [dx_ne, hp.eventually he] with x hx hxe
      change g x = dx x ^ (-n) * f x
      rw [hxe, smul_eq_mul, ← mul_assoc]
      change g x = dx x ^ (-n) * dx x ^ n * g x
      rw [← zpow_add₀ hx, neg_add_cancel, zpow_zero, one_mul]
    have hn' := hg'.unique hd
    have hv : n = -1 := by omega
    rw [hv]
    norm_num

def flip (z : ℂ) : ℂ := 1 - z

/-- Only the germs on the left are required. The multiplier may vanish,
so higher-order trivial zeros are allowed. -/
def Reflects (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s.re < 1 / 2 → ∃ w : ℂ → ℂ, AnalyticAt ℂ w s ∧
    f =ᶠ[𝓝[≠] s] w * (id * (f ∘ flip))

def Half (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 ≤ meromorphicOrderAt f s

theorem reflected (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s)
    (hr : Reflects f) (hh : Half f) (s : ℂ) (hs : s.re < 1 / 2) :
    0 ≤ meromorphicOrderAt f s := by
  obtain ⟨w, hw, he⟩ := hr s hs
  have ha : AnalyticAt ℂ flip s := by unfold flip; fun_prop
  have hd : deriv flip s ≠ 0 := by
    have ht : HasDerivAt flip (-1) s := (hasDerivAt_id' s).const_sub 1
    rw [ht.deriv]
    norm_num
  have hc := (hm (flip s)).comp_analyticAt ha
  have hi : MeromorphicAt (id : ℂ → ℂ) s := analyticAt_id.meromorphicAt
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul hw.meromorphicAt (hi.mul hc),
    meromorphicOrderAt_mul hi hc, meromorphicOrderAt_comp_of_deriv_ne_zero ha hd]
  refine add_nonneg hw.meromorphicOrderAt_nonneg ?_
  by_cases hz : s = 0
  · subst s
    rw [meromorphicOrderAt_id, show flip 0 = 1 by simp [flip], order_one e (hm 1)]
    simp
  refine add_nonneg analyticAt_id.meromorphicOrderAt_nonneg ?_
  have hfl : (flip s).re = 1 - s.re := by simp [flip]
  rcases lt_trichotomy (flip s).re 1 with h | h | h
  · exact hh _ (by linarith) h
  · exact boundary e h (by simpa [flip] using hz) (hm (flip s))
  · exact (right_analytic e h).meromorphicOrderAt_nonneg

def continuation (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s)
    (hr : Reflects f) (hh : Half f) : DedekindContinuation K :=
  DedekindResidual.continuation f e (fun s _ => hm s)
    (fun s hs => (lt_or_ge s.re (1/2)).elim (reflected e hm hr hh s) (fun h => hh s h hs))

theorem field (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s)
    (hr : Reflects f) (hh : Half f) (F : RHFamilyData)
    (hu : UNIVERSAL_RH (CanonicalProviders.root F)) : DedekindFieldRH K :=
  (ProviderRH03.field_iff F hu).mpr ⟨continuation e hm hr hh⟩

#print axioms order_one
#print axioms reflected
#print axioms continuation
#print axioms field
end TheEndOfRH.LiteratureRH.Descent.DedekindReflection
