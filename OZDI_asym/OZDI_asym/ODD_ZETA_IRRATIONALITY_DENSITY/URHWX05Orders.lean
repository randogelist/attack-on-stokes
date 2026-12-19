import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Selected
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Grand

/-!
# WX-I05. Signed orders and the shared Grand image in revision 5

The character calculation starts at orthogonality and the pointwise
bound on the Heilbronn character. These and the arithmetic order
identifications remain inputs. The literal Dedekind field is fixed
before the strip point is chosen.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

/-- Finite data for one virtual character. The signed orders need not
be nonnegative. Only the Dedekind order has that requirement. -/
structure SignedOrders where
  K : literalDedekindFamily.Field
  zeta : ℂ → ℤ
  nonneg : ∀ s ∈ strip, 0 ≤ zeta s
  mark : ∀ s ∈ strip, 0 < zeta s → literalDedekindFamily.nontrivialZero K s
  width : ℕ
  coeff : Fin width → ℤ
  ord : Fin width → ℂ → ℤ
  size : ℕ
  size_pos : 0 < size
  theta : ℂ → Fin size → ℂ
  pointwise : ∀ s ∈ strip, ∀ g, ‖theta s g‖ ≤ (zeta s : ℝ)
  orthogonal : ∀ s ∈ strip,
    (size : ℝ) * ((∑ i, (ord i s)^2 : ℤ) : ℝ) = ∑ g, ‖theta s g‖^2

namespace SignedOrders

variable (A : SignedOrders)

def signed (s : ℂ) : ℤ := ∑ i, A.coeff i * A.ord i s

theorem squares {s : ℂ} (hs : InCriticalStrip s) :
    ∑ i, (A.ord i s)^2 ≤ (A.zeta s)^2 := by
  have hp : (0 : ℝ) < A.size := by exact_mod_cast A.size_pos
  have h : (A.size : ℝ) * ((∑ i, (A.ord i s)^2 : ℤ) : ℝ) ≤
      (A.size : ℝ) * (A.zeta s : ℝ)^2 := by
    rw [A.orthogonal s hs]
    calc
      _ ≤ ∑ _g : Fin A.size, (A.zeta s : ℝ)^2 :=
        Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (A.pointwise s hs g) 2
      _ = _ := by simp
  exact_mod_cast (le_of_mul_le_mul_left h hp)

/-- The squared form of (36.1) works for negative orders as well. -/
theorem signed_sq {s : ℂ} (hs : InCriticalStrip s) :
    (A.signed s)^2 ≤ (∑ i, (A.coeff i)^2) * (A.zeta s)^2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A.coeff (fun i => A.ord i s)).trans ?_
  exact mul_le_mul_of_nonneg_left (A.squares hs) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem detected {s : ℂ} (hs : InCriticalStrip s) (hn : A.signed s ≠ 0) :
    literalDedekindFamily.nontrivialZero A.K s := by
  apply A.mark s hs
  by_contra hp
  have hz := le_antisymm (le_of_not_gt hp) (A.nonneg s hs)
  have he := A.signed_sq hs
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at he
  exact (sq_pos_of_ne_zero hn).not_ge he

theorem grand (C : DownwardProviders selectedFamilies) {s : ℂ}
    (hs : InCriticalStrip s) (hn : A.signed s ≠ 0) :
    ∃ g, selectedFamilies.grand.nontrivialZero g s :=
  C.dedekind_cover A.K s (A.detected hs hn)

def RightDetect (m : Motivic.Object) : Prop :=
  ∀ s, Motivic.marked.nontrivialZero m s → 1/2 < s.re → A.signed s ≠ 0

def OffDetect (m : Motivic.Object) : Prop :=
  ∀ s, Motivic.marked.nontrivialZero m s → s.re ≠ 1/2 → A.signed s ≠ 0

theorem right_image (C : DownwardProviders selectedFamilies) (GI : WX06.GrandImage)
    {m : Motivic.Object} (hd : A.RightDetect m) :
    RightImage (Motivic.marked.nontrivialZero m) GI.model GI.indices := by
  intro s hs hp
  obtain ⟨g, hg⟩ := A.grand C hs.1 (hd s hs hp)
  exact GI.image g s hg hp

/-- With detection on both sides, a hypothetical left mark is excluded
by the Grand line law alone. No motivic conclusion is used here. -/
theorem reflect_of_off (C : DownwardProviders selectedFamilies) (GI : WX06.GrandImage)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    {m : Motivic.Object} (hd : A.OffDetect m) :
    ReflectLeft (Motivic.marked.nontrivialZero m) := by
  intro s hs hl
  obtain ⟨g, hg⟩ := A.grand C hs.1 (hd s hs hl.ne)
  exact (hl.ne (GI.line rhoG g s hg)).elim

end SignedOrders

/-- Right-only detection requires independent reflection. The second
branch uses both sides and can dispense with a functional equation. -/
def OrderCase (m : Motivic.Object) : Prop :=
  ∃ A : SignedOrders, (A.RightDetect m ∧ ReflectLeft (Motivic.marked.nontrivialZero m)) ∨
    A.OffDetect m

/-- P may be positive order or nonzero order. In either case use the
same signed sum at the reflected point of this particular m. -/
theorem orderCase_of_match {m : Motivic.Object} (A : SignedOrders) (P : ℤ → Prop)
    (h0 : ¬ P 0) (symm : ∀ s ∈ strip, A.signed (mirror s) = A.signed s)
    (identify : ∀ s ∈ strip, Motivic.value m s = 0 ↔ P (A.signed s)) : OrderCase m := by
  refine ⟨A, Or.inl ⟨?_, ?_⟩⟩
  · intro s hs _ hz
    exact h0 (hz ▸ (identify s hs.1).mp hs.2)
  · intro s hs _
    have ht := mirror_mem hs.1
    refine ⟨mirror s, ⟨ht, (identify _ ht).mpr ?_⟩, mirror_re s⟩
    rw [symm s hs.1]
    exact (identify s hs.1).mp hs.2

theorem OrderCase.outputs {m : Motivic.Object} (h : OrderCase m)
    (C : DownwardProviders selectedFamilies) (GI : WX06.GrandImage)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g)) :
    ReflectLeft (Motivic.marked.nontrivialZero m) ∧
      RightImage (Motivic.marked.nontrivialZero m) GI.model GI.indices := by
  obtain ⟨A, hm⟩ := h
  rcases hm with ⟨hr, refl⟩ | off
  · exact ⟨refl, A.right_image C GI hr⟩
  · exact ⟨A.reflect_of_off C GI rhoG off,
      A.right_image C GI (fun s hs hp => off s hs hp.ne')⟩

/-- The detect argument of selected_urh_shared_grand_image. No Grand
inputs are needed for this implication to a literal Dedekind zero. -/
theorem selected_detection_of_orders (orders : ∀ m, OrderCase m) :
    ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ d, (dedekindMarked literalDedekindFamily).nontrivialZero d s := by
  intro m s hs hp
  obtain ⟨A, hm⟩ := orders m
  refine ⟨A.K, A.detected hs.1 ?_⟩
  rcases hm with ⟨hr, _⟩ | off
  · exact hr s hs hp
  · exact off s hs hp.ne'

theorem selected_reflection_of_orders (C : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, OrderCase m) :
    ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m) :=
  fun m => ((orders m).outputs C GI rhoG).1

/-- Section 41.2. The same raw Grand image, continuation package and
residual energy estimate occur on both sides. -/
theorem selected_shared_of_orders (C : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX06.selected_urh_with_grand_image (T := GI.model) (J := GI.indices) C rhoG
    (selected_reflection_of_orders C rhoG GI orders) GI
    (fun m => ((orders m).outputs C GI rhoG).2) GI.inputs GI.bounds

end Secondgen.Admission.OddURH.WX05

end
