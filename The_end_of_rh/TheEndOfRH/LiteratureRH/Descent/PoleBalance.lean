import TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.PoleBalance
open Filter
open scoped Topology

def dx (x : ℝ) : ℂ := (x : ℂ) - 1

def HasOrder (f : ℝ → ℂ) (d : ℤ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun x => dx x ^ d * f x) (𝓝[>] (1 : ℝ)) (𝓝 c)

theorem right : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.continuousWithinAt :
    ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Set.Ioi 1) 1).tendsto

theorem dx_zero : Tendsto dx (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have h := PoleBalance.right.sub_const (1 : ℂ)
  rw [sub_self] at h
  exact h

theorem dx_ne : ∀ᶠ x in 𝓝[>] (1 : ℝ), dx x ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  intro he
  have he' : (x : ℂ) = 1 := sub_eq_zero.mp he
  have h : x = 1 := by exact_mod_cast he'
  exact (show 1 < x from hx).ne' h

variable {f g : ℝ → ℂ} {a b : ℤ}

theorem HasOrder.not_lt (ha : HasOrder f a) (hb : HasOrder f b) : ¬ a < b := by
  intro h
  obtain ⟨u, _, hu⟩ := ha
  obtain ⟨v, hv, ht⟩ := hb
  let k := (b - a).toNat
  have hk : k ≠ 0 := by unfold k; omega
  have he : b = (k : ℤ) + a := by unfold k; omega
  have hz : Tendsto (fun x => dx x ^ b * f x) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc := (dx_zero.pow k).mul hu
    rw [zero_pow hk, zero_mul] at hc
    refine hc.congr' ?_
    filter_upwards [dx_ne] with x hx
    rw [he, zpow_add₀ hx, zpow_natCast, mul_assoc]
  exact hv (tendsto_nhds_unique ht hz)

theorem HasOrder.unique (ha : HasOrder f a) (hb : HasOrder f b) : a = b :=
  le_antisymm (le_of_not_gt (hb.not_lt ha)) (le_of_not_gt (ha.not_lt hb))

theorem HasOrder.congr (ha : HasOrder f a) (he : f =ᶠ[𝓝[>] (1 : ℝ)] g) : HasOrder g a := by
  obtain ⟨c, hc, ht⟩ := ha
  refine ⟨c, hc, ht.congr' ?_⟩
  filter_upwards [he] with x hx
  rw [hx]

theorem HasOrder.mul (ha : HasOrder f a) (hb : HasOrder g b) :
    HasOrder (fun x => f x * g x) (a + b) := by
  obtain ⟨u, hu, ht⟩ := ha
  obtain ⟨v, hv, hs⟩ := hb
  refine ⟨u * v, mul_ne_zero hu hv, (ht.mul hs).congr' ?_⟩
  filter_upwards [dx_ne] with x hx
  rw [zpow_add₀ hx]
  ring

theorem HasOrder.zpow (ha : HasOrder f a) (e : ℤ) :
    HasOrder (fun x => f x ^ e) (a * e) := by
  obtain ⟨u, hu, ht⟩ := ha
  refine ⟨u ^ e, zpow_ne_zero _ hu, (ht.zpow₀ e (.inl hu)).congr' ?_⟩
  filter_upwards with x
  rw [mul_zpow, zpow_mul]

theorem product {n : ℕ} (f : Fin n → ℝ → ℂ) (d e : Fin n → ℤ)
    (h : ∀ i, HasOrder (f i) (d i)) (S : Finset (Fin n)) :
    HasOrder (fun x => ∏ i ∈ S, f i x ^ e i) (∑ i ∈ S, d i * e i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp only [Finset.sum_empty, Finset.prod_empty, zpow_zero, one_mul]
    exact tendsto_const_nhds
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ((h i).zpow (e i)).mul ih

theorem dedekind (K : Type) [Field K] [NumberField K] :
    HasOrder (fun x : ℝ => NumberField.dedekindZeta K x) 1 := by
  refine ⟨(NumberField.dedekindZeta_residue K : ℂ), ?_, ?_⟩
  · exact_mod_cast NumberField.dedekindZeta_residue_ne_zero K
  · simpa only [dx, zpow_one] using NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K

theorem balance {K : Type} [Field K] [NumberField K] {n : ℕ}
    (f : Fin n → ℝ → ℂ) (d e : Fin n → ℤ)
    (h : ∀ i, HasOrder (f i) (d i))
    (he : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), NumberField.dedekindZeta K x = ∏ i, f i x ^ e i) :
    ∑ i, d i * e i = 1 :=
  (product f d e h Finset.univ).unique ((dedekind K).congr he)

#print axioms HasOrder.unique
#print axioms product
#print axioms balance
end TheEndOfRH.LiteratureRH.Descent.PoleBalance
