import PrimeHarness.Spine.Search

/-! No monotonicity of the Boolean outcomes in the modulus or the level is used. -/
set_option autoImplicit false

namespace PrimeHarness

def OnePrime (C : Test) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue C p d

def PrimeEach (C : Test) : Prop :=
  ∀ d : ℕ, ∃ p : ℕ, Nat.Prime p ∧ C d p = true

def Cofinal (C : Test) : Prop :=
  ∀ D : ℕ, ∃ d M : ℕ, D ≤ d ∧ C d M = true

/-- A one-argument test guards primality before using the supplied schedule. -/
def functional (C : Test) (depth : ℕ → ℕ) (p : ℕ) : Bool :=
  if Nat.Prime p then C (depth p) p else false

def Rich (depth : ℕ → ℕ) : Prop :=
  ∀ d B : ℕ, ∃ p : ℕ, Nat.Prime p ∧ B ≤ p ∧ depth p = d

def PrimePasses (C : Test) (depth : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, ∃ p : ℕ, D ≤ depth p ∧ functional C depth p = true

theorem functional_iff (C : Test) (depth : ℕ → ℕ) (p : ℕ) :
    functional C depth p = true ↔ Nat.Prime p ∧ C (depth p) p = true := by
  by_cases hp : Nat.Prime p <;> simp [functional, hp]

theorem primePasses_cofinal {C : Test} {depth : ℕ → ℕ}
    (h : PrimePasses C depth) : Cofinal C := by
  intro D
  obtain ⟨p, hp, htest⟩ := h D
  exact ⟨depth p, p, hp, ((functional_iff C depth p).mp htest).2⟩

namespace Harness
variable (H : Harness)

def AllValid : Prop := ∀ d : ℕ, H.Valid d

/-- This condition is only needed to pass from cofinal levels to all levels. -/
def Nested : Prop := ∀ d e : ℕ, d ≤ e → H.Valid e → H.Valid d

private theorem base_grows {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : n+1 ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hp
    omega

theorem valid_iff_halts {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    H.Valid d ↔ HaltsTrue H.check p d := by
  rw [halts_iff]
  constructor
  · intro hv
    obtain ⟨B, hB⟩ := H.eventual d hv
    refine ⟨B+1, Nat.succ_pos _, hB _ ?_⟩
    exact le_trans (by omega : B ≤ B+1+1) (base_grows hp (B+1))
  · rintro ⟨k, _, h⟩
    exact H.sound d _ h

theorem fixed_base_iff {p : ℕ} (hp : 2 ≤ p) :
    (∀ d, HaltsTrue H.check p d) ↔ H.AllValid :=
  forall_congr' fun d => (H.valid_iff_halts hp d).symm

theorem one_prime_iff : OnePrime H.check ↔ H.AllValid := by
  constructor
  · rintro ⟨p, hp, ht⟩
    exact (H.fixed_base_iff hp.two_le).mp ht
  · intro h
    exact ⟨2, Nat.prime_two, (H.fixed_base_iff (p := 2) le_rfl).mpr h⟩

theorem prime_each_iff : PrimeEach H.check ↔ H.AllValid := by
  constructor
  · intro h d
    obtain ⟨p, _, ht⟩ := h d
    exact H.sound d p ht
  · intro h d
    obtain ⟨B, hB⟩ := H.eventual d (h d)
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes B
    exact ⟨p, hp, hB p hlarge⟩

theorem cofinal_iff (hn : H.Nested) : Cofinal H.check ↔ H.AllValid := by
  constructor
  · intro h d
    obtain ⟨e, M, hde, ht⟩ := h d
    exact hn d e hde (H.sound e M ht)
  · intro h D
    obtain ⟨B, hB⟩ := H.eventual D (h D)
    exact ⟨D, B, le_rfl, hB B le_rfl⟩

theorem scheduled_of_all {depth : ℕ → ℕ} (hr : Rich depth) (h : H.AllValid) :
    PrimePasses H.check depth := by
  intro D
  obtain ⟨B, hB⟩ := H.eventual D (h D)
  obtain ⟨p, hp, hge, hd⟩ := hr D B
  refine ⟨p, hd.ge, (functional_iff H.check depth p).mpr ⟨hp, ?_⟩⟩
  rw [hd]
  exact hB p hge

theorem scheduled_iff {depth : ℕ → ℕ} (hn : H.Nested) (hr : Rich depth) :
    PrimePasses H.check depth ↔ H.AllValid :=
  ⟨fun h => (H.cofinal_iff hn).mp (primePasses_cofinal h), H.scheduled_of_all hr⟩

end Harness
end PrimeHarness
