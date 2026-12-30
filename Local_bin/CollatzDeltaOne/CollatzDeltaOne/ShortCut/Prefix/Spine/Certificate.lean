import CollatzDeltaOne.ShortCut.Prefix.Spine.Window
import CollatzDeltaOne.ShortCut.Prefix.Spine.Log

/-! Clear both denominators before specializing the scale. The finite
test contains only natural arithmetic. The limit theorems use reals. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Counter := ℕ → ℕ → ℕ

/-- A lower count which is exact at some finite time for each prefix. -/
def Represents (c : Counter) (f : ℕ → ℝ) : Prop :=
  (∀ X T : ℕ, (c X T : ℝ) / X ≤ f X) ∧
  ∀ X : ℕ, ∃ T : ℕ, (c X T : ℝ) / X = f X

/-- The arithmetic part of a supplied tuple. The slack is 1/(d+1).
The count is y and the denominator of its empirical proportion is X. -/
def Test (A B d X y b k : ℕ) : Prop :=
  LogCert b k ∧
  A * ((b+1) * ((d+1)*X)) < k * ((d+1)*y + X) * B

instance testDecidable (A B d X y b k : ℕ) :
    Decidable (Test A B d X y b k) := by
  unfold Test
  infer_instance

def checkTuple (A B : ℕ) (c : Counter) (d j T b k : ℕ) : Bool :=
  decide (d ≤ j ∧ Test A B d (2^j) (c (2^j) T) b k)

theorem checkTuple_iff (A B : ℕ) (c : Counter) (d j T b k : ℕ) :
    checkTuple A B c d j T b k = true ↔ d ≤ j ∧ Test A B d (2^j) (c (2^j) T) b k := by
  simp only [checkTuple, decide_eq_true_eq]

/-- Every precision requires its own finite witness. -/
def Tests (A B : ℕ) (c : Counter) : Prop :=
  ∀ d : ℕ, ∃ j T b k : ℕ, checkTuple A B c d j T b k = true

private theorem clear_test {B X : ℕ} (hB : 0 < B) (hx : 0 < X)
    (A d y b k : ℕ) :
    Test A B d X y b k ↔ LogCert b k ∧
      (A:ℝ)/B < (k:ℝ)/((b:ℝ)+1) * ((y:ℝ)/X + 1/((d:ℝ)+1)) := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hX : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have he : (k:ℝ)/((b:ℝ)+1) * ((y:ℝ)/X + 1/((d:ℝ)+1)) =
      (k:ℝ) * (((d:ℝ)+1)*y + X) / (((b:ℝ)+1) * (((d:ℝ)+1)*X)) := by
    field_simp
    <;> ring
  unfold Test
  rw [he, div_lt_div_iff₀ hp (by positivity :
    (0:ℝ) < ((b:ℝ)+1) * (((d:ℝ)+1)*X))]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> exact_mod_cast h

private theorem cert_at_value (r v : ℝ) (hv : 0 < v) :
    r / Real.log (4/3) < v ↔
      ∃ b k : ℕ, LogCert b k ∧ r < (k:ℝ) / ((b:ℝ)+1) * v := by
  have hp : 0 < Real.log (4/3) := Real.log_pos (by norm_num : (1:ℝ) < 4/3)
  rw [div_lt_iff₀ hp, mul_comm v]
  constructor
  · intro h
    obtain ⟨b,k,hc,hl⟩ := log_dense ((div_lt_iff₀ hv).mpr h)
    exact ⟨b,k,hc,(div_lt_iff₀ hv).mp hl⟩
  · rintro ⟨b,k,hc,hl⟩
    exact hl.trans_le (mul_le_mul_of_nonneg_right (log_lower hc) hv.le)

theorem test_at_count {B X : ℕ} (hB : 0 < B) (hx : 0 < X) (A d y : ℕ) :
    (A:ℝ)/B / Real.log (4/3) < (y:ℝ)/X + 1/((d:ℝ)+1) ↔
      ∃ b k : ℕ, Test A B d X y b k := by
  have hv : (0:ℝ) < (y:ℝ)/X + 1/((d:ℝ)+1) := by positivity
  rw [cert_at_value _ _ hv]
  exact exists_congr fun b => exists_congr fun k => (clear_test hB hx A d y b k).symm

theorem test_at_prefix {B X : ℕ} (hB : 0 < B) (hx : 0 < X)
    {c : Counter} {f : ℕ → ℝ} (hc : Represents c f) (A d : ℕ) :
    (A:ℝ)/B / Real.log (4/3) < f X + 1/((d:ℝ)+1) ↔
      ∃ T b k : ℕ, Test A B d X (c X T) b k := by
  constructor
  · intro h
    obtain ⟨T,ht⟩ := hc.2 X
    refine ⟨T,(test_at_count hB hx A d (c X T)).mp ?_⟩
    rw [ht]
    exact h
  · rintro ⟨T,ht⟩
    have hu := (test_at_count hB hx A d (c X T)).mpr ht
    exact hu.trans_le (add_le_add (hc.1 X T) le_rfl)

theorem limit_iff_tests {B : ℕ} (hB : 0 < B) {c : Counter} {f : ℕ → ℝ}
    (hc : Represents c f) {δ : ℝ} (hf : Tendsto f atTop (𝓝 δ)) (A : ℕ) :
    (A:ℝ)/B / Real.log (4/3) ≤ δ ↔ Tests A B c := by
  have hd : Tendsto (fun j : ℕ => f (2^j)) atTop (𝓝 δ) := hf.comp dyadic_cofinal
  rw [lower_iff_windows hd]
  constructor
  · intro h d
    obtain ⟨j,hj,hz⟩ := h d
    obtain ⟨T,b,k,ht⟩ := (test_at_prefix hB (pow_pos (by decide : 0 < (2:ℕ)) j)
      hc A d).mp hz
    exact ⟨j,T,b,k,(checkTuple_iff A B c d j T b k).mpr ⟨hj,ht⟩⟩
  · intro h d
    obtain ⟨j,T,b,k,ht⟩ := h d
    obtain ⟨hj,ht'⟩ := (checkTuple_iff A B c d j T b k).mp ht
    exact ⟨j,hj,(test_at_prefix hB (pow_pos (by decide : 0 < (2:ℕ)) j)
      hc A d).mpr ⟨T,b,k,ht'⟩⟩

end CollatzDeltaOne.ShortCut.Prefix
