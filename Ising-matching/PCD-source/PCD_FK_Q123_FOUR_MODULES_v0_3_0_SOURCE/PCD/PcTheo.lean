import PCD.PcInf

/-!
# 2. Theoretical p_c_theo as a limit of exact FK polynomial roots

For R >= 1, set m(R)=R+1 and solve
 (R+1) C_R,d,q(v_R) = Z_R,d,q(v_R),  v_R > 0.
The probability root is p_R=v_R/(1+v_R).
The limit p_c_theo is defined through the unique epsilon-limit when it exists.
No definition identifies p_c_theo with the square-loop approximation.
-/

namespace PCD.FK

noncomputable section

/-- The diagonal m(R)=R+1, not a numerical fit. -/
def mOfRadius (R : ℕ) : ℕ := R + 1

/-- Exact algebraic finite-volume root condition, in odds coordinates. -/
def IsExactRoot {α : Type*} (B : FiniteFK α)
    (d q R : ℕ) (v : ℝ) : Prop :=
  0 < v ∧
    ((mOfRadius R : ℝ) * connection B d R q v =
      partition B d R q v)

/-- The polynomial F_R,m(v), whose positive zero is selected. -/
def rootPolynomial {α : Type*} (B : FiniteFK α)
    (d q R : ℕ) : Polynomial ℤ :=
  (Polynomial.C (mOfRadius R : ℤ)) *
    connectionPolynomial B d R q - partitionPolynomial B d R q

/-- Odds-to-probability logistic map. -/
def oddsToP (v : ℝ) : ℝ := v / (1 + v)

/-- One finite root interpreted as a probability. -/
def finiteRootProbability (vRoots : ℕ → ℕ → ℕ → ℝ)
    (d q R : ℕ) : ℝ := oddsToP (vRoots d q R)

/-- Elementary epsilon-limit of a real sequence. -/
def SequenceLimit (r : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R → |r R - x| < ε

/-- An epsilon-limit is unique; no physical input is used. -/
theorem sequence_limit_unique {r : ℕ → ℝ} {x y : ℝ}
    (hx : SequenceLimit r x) (hy : SequenceLimit r y) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε : ℝ := |x - y| / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Nx, hNx⟩ := hx ε hε
  obtain ⟨Ny, hNy⟩ := hy ε hε
  let R : ℕ := max Nx Ny
  have hxr : |r R - x| < ε := hNx R (Nat.le_max_left _ _)
  have hyr : |r R - y| < ε := hNy R (Nat.le_max_right _ _)
  have htri : |x - y| ≤ |x - r R| + |r R - y| := by
    have heq : x - y = (x - r R) + (r R - y) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hxrev : |x - r R| < ε := by simpa [abs_sub_comm] using hxr
  dsimp [ε] at *
  linarith

/-- p_c_theo(d,q): epsilon-limit of the finite FK probability roots.
When a limit has not been established, we return 0 rather than pretend an
unproved physical value exists; the identification module proves existence
under explicitly supplied FK sharpness consequences. -/
def pcTheo (vRoots : ℕ → ℕ → ℕ → ℝ) (d q : ℕ) : ℝ :=
  if h : ∃ x : ℝ, SequenceLimit (finiteRootProbability vRoots d q) x
  then Classical.choose h
  else 0

/-- If the finite roots converge to x, the definition selects x. -/
theorem pcTheo_eq_of_limit (vRoots : ℕ → ℕ → ℕ → ℝ) (d q : ℕ)
    (x : ℝ) (hx : SequenceLimit (finiteRootProbability vRoots d q) x) :
    pcTheo vRoots d q = x := by
  classical
  unfold pcTheo
  split_ifs with h
  · exact sequence_limit_unique (Classical.choose_spec h) hx
  · exact False.elim (h ⟨x, hx⟩)

/-- General q>1 contracted-partition reduction. The separate combinatorial
cluster-count identity q Z* = Z + (q-1) C is an explicit premise here. -/
theorem contracted_root_equiv
    (q m Z C Zcontract : ℝ)
    (hq : q ≠ 1)
    (hcontract : q * Zcontract = Z + (q - 1) * C) :
    (m * C = Z ↔ q * m * Zcontract = (m + q - 1) * Z) := by
  constructor
  · intro hroot
    calc
      q * m * Zcontract = m * (q * Zcontract) := by ring
      _ = m * (Z + (q - 1) * C) := by rw [hcontract]
      _ = m * Z + (q - 1) * (m * C) := by ring
      _ = m * Z + (q - 1) * Z := by rw [hroot]
      _ = (m + q - 1) * Z := by ring
  · intro hroot
    have hfactor : (q - 1) * (m * C - Z) = 0 := by
      calc
        (q - 1) * (m * C - Z) =
            m * (Z + (q - 1) * C) - (m + q - 1) * Z := by ring
        _ = m * (q * Zcontract) - (q * m * Zcontract) := by
          rw [← hcontract, ← hroot]
        _ = 0 := by ring
    have hneq : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    have hh : m * C - Z = 0 := (mul_eq_zero.mp hfactor).resolve_left hneq
    exact sub_eq_zero.mp hh

end
end PCD.FK
