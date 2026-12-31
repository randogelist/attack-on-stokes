import CollatzMonks.R5.main

/-! The R5 deadline is fixed. Only one sufficiently large shell per precision is needed. -/
noncomputable section
namespace CollatzMonks.R5.Certificate
open Filter Topology
set_option autoImplicit false

def misses (m : ℕ) : ℝ := frac m (clock m)

private theorem count_interval (T a b : ℕ) (h : a ≤ b) :
    B T b + a ≤ B T a + b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [B]
    split <;> omega

theorem misses_mem (m : ℕ) : misses m ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < q m := by unfold q; positivity
  have hj : J m (clock m) ≤ 3 * q m := by
    have := count_interval (clock m) (q m) (4 * q m) (by omega)
    unfold J
    omega
  unfold misses frac
  refine ⟨by positivity, (div_le_one (by positivity : 0 < 3 * (q m : ℝ))).mpr ?_⟩
  exact_mod_cast hj

/-- No sequence convergence or exchange of two limits is required. -/
theorem liminf_iff : liminf misses atTop = 0 ↔
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, misses m < ε := by
  have lo : IsBoundedUnder (· ≥ ·) atTop misses :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun m => (misses_mem m).1)
  have hi : IsBoundedUnder (· ≤ ·) atTop misses :=
    isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun m => (misses_mem m).2)
  constructor
  · intro h ε he N
    by_contra! hbad
    have hb : ∀ᶠ m in atTop, ε ≤ misses m := eventually_atTop.mpr ⟨N, hbad⟩
    exact he.not_ge ((le_liminf_of_le hi.isCoboundedUnder_ge hb).trans_eq h)
  · intro h
    refine le_antisymm (liminf_le_of_le lo ?_)
      (le_liminf_of_le hi.isCoboundedUnder_ge (Eventually.of_forall fun m => (misses_mem m).1))
    intro b hb
    by_contra! hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp hb
    obtain ⟨m,hm,hlt⟩ := h b hp N
    exact hlt.not_ge (hN m hm)

/-- Integer comparison at one scale per precision, with the original R5 clock. -/
def SmallShells : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m ≥ k, k * J m (clock m) < 3 * q m

private theorem scale_iff (m k : ℕ) (hk : 0 < k) :
    misses m < 1 / (k : ℝ) ↔ k * J m (clock m) < 3 * q m := by
  have hn : 0 < q m := by unfold q; positivity
  unfold misses frac
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (J m (clock m) : ℝ)]
  norm_cast

theorem smallShells_iff : SmallShells ↔ liminf misses atTop = 0 := by
  rw [liminf_iff]
  constructor
  · intro h ε he N
    obtain ⟨k,hk⟩ := exists_nat_gt (max (N:ℝ) (1/ε))
    obtain ⟨hn,hb⟩ := max_lt_iff.mp hk
    have hn' : N < k := by exact_mod_cast hn
    have hp : 0 < k := by omega
    obtain ⟨m,hm,hj⟩ := h k hp
    refine ⟨m, hn'.le.trans hm, ((scale_iff m k hp).mpr hj).trans ?_⟩
    rw [div_lt_iff₀ (by positivity : 0 < (k : ℝ)), mul_comm]
    exact (div_lt_iff₀ he).mp hb
  · intro h k hk
    obtain ⟨m,hm,hj⟩ := h (1 / (k : ℝ)) (by positivity) k
    exact ⟨m,hm,(scale_iff m k hk).mp hj⟩

theorem liminf_of_CX_0 (h : CX_0) : liminf misses atTop = 0 := by
  apply liminf_iff.mpr
  intro ε he N
  have ht : Tendsto misses atTop (𝓝 0) := h
  exact ((eventually_ge_atTop N).and ((tendsto_order.mp ht).2 ε he)).exists

theorem collatz_of_liminf (h : liminf misses atTop = 0) : Collatz := by
  obtain ⟨D,hD,amp⟩ := linear_amplification
  intro n hn
  by_contra hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (amp n hn hf)
  have hc : 0 < (D:ℝ)*n := by positivity
  obtain ⟨m,hm,hl⟩ := liminf_iff.mp h (1 / ((D:ℝ)*n)) (by positivity) N
  have hu := (lt_div_iff₀ hc).mp hl
  rw [mul_comm] at hu
  exact (hN m hm (clock m)).not_ge hu.le

theorem ordinary_of_liminf (h : liminf misses atTop = 0) :
    CollatzDensity.OrdinaryCollatz := by
  intro n hn
  obtain ⟨t,ht⟩ := collatz_of_liminf h n hn
  exact ⟨t, by rw [R3.orbit_eq]; exact ht⟩

end CollatzMonks.R5.Certificate
end
