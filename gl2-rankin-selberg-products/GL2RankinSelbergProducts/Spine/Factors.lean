import GL2RankinSelbergProducts.Spine.Polarize
import GL2RankinSelbergProducts.Spine.Repair

/-! Exact criterion with signed factors. Only the earlier Wiener–Ikehara
theorem is needed to supply the universal Tauberian field. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Boundary GL2PairingData

variable {V : Type*} {R : Places V} {x y : V × ℕ → ℝ} {s : Prop}

def Entry (R : Places V) (x y : V × ℕ → ℝ) (i j : Label) (m : ℕ) : Prop :=
  Nonempty (Factor R (row x y i) (row x y j) m)

theorem Entry.flip {i j : Label} {m : ℕ} (h : Entry R x y i j m) :
    Entry R x y j i m := ⟨flipFactor (Classical.choice h)⟩

structure Full (R : Places V) (x y : V × ℕ → ℝ) (s : Prop) : Prop where
  same : s → row x y .w = row x y .z
  diag : ∀ i, Entry R x y i i 1
  off : ∀ i j, ¬coincide s i j → Entry R x y i j 0

def Full.assemble (F : Full R x y s) : PairingData x y R.mean s :=
  let d : ∀ i, Record R (row x y i) 1 := fun i => Classical.choice (F.diag i)
  let c : ∀ i j, ¬coincide s i j → Factor R (row x y i) (row x y j) 0 :=
    fun i j h => Classical.choice (F.off i j h)
  { wi := GL2WienerIkehara.BX04
    agree := GL2PairingData.BX01 (fun hs a => congrFun (F.same hs) a)
    single := fun i => toSeries (d i)
    pair := fun i j h => toSeries (pairRecord (d i) (d j) (c i j h))
    mixed := fun i j h t _ => ⟨(c i j h).order t, rfl⟩ }

theorem full_of_pairing (P : PairingData x y R.mean s) : Full R x y s where
  same hs := P.agree .w .z (Or.inr ⟨hs, Or.inl ⟨rfl, rfl⟩⟩)
  diag i := by
    obtain ⟨A, _⟩ := repair (P.single i) (P.single_order i)
    exact ⟨A⟩
  off i j h := by
    obtain ⟨A, ha⟩ := repair (P.single i) (P.single_order i)
    obtain ⟨B, hb⟩ := repair (P.single j) (P.single_order j)
    obtain ⟨C, hc⟩ := repair (P.pair i j h) (P.pair_order i j h)
    exact polarize A B C ha hb hc

theorem pairing_iff_full : PD R x y s ↔ Full R x y s :=
  ⟨fun ⟨P⟩ => full_of_pairing P, fun F => ⟨F.assemble⟩⟩

/-- Existing products still suffice. No converse to this map is required. -/
theorem full_of_products (P : Products R x y s)
    (h : s → ∀ i, fourth (x i) = fourth (y i)) : Full R x y s :=
  ⟨fun hs => funext (h hs), fun i => ⟨P.diag i⟩, fun i j hij => ⟨(P.off i j hij).regular⟩⟩

end GL2RankinSelbergProducts
end
