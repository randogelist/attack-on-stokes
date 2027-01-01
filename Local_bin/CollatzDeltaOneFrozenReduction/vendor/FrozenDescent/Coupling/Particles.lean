/- Adapted from Level.Descent.Coupling.Particles by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import Level.FixedTime.Word

/-!
# Simultaneous shortcut histories

A particle records the odd count and the value at the least lift of
the input cylinder. Its state as a function of the remaining lift z
is p.2 + 3^p.1 * z. One extra bit acts on every particle at once.
-/

@[expose] public section

namespace Fuse

open Finset

abbrev Pt := ℕ × ℕ
abbrev SetP := Finset Pt

def short (x : ℕ) : ℕ := if x%2 = 0 then x/2 else (3*x+1)/2

def lift (p : Pt) (b : ℕ) : ℕ := p.2 + 3^p.1*b

def adv (b : ℕ) (p : Pt) : Pt := (p.1 + lift p b % 2, short (lift p b))

def push (A : SetP) (b : ℕ) : SetP := A.image (adv b)

noncomputable def root (a : ℝ) (b : ℕ) : ℝ := (a+b)/2

noncomputable def v (a : ℝ) (p : Pt) : ℝ := (p.2 : ℝ) - 3^p.1*a

def Valid (A : SetP) (a : ℝ) : Prop := ∀ p ∈ A, 0 ≤ v a p

noncomputable def mass (A : SetP) (a : ℝ) : ℝ := ∑ p ∈ A, Real.sqrt (v a p)

def width (A : SetP) : ℕ := (A ×ˢ A).sup fun z => z.2.1 - z.1.1

def Tied (A : SetP) : Prop := ∃ p ∈ A, ∃ q ∈ A, p.1 = q.1 ∧ p ≠ q

def initial (D : ℕ) : SetP := (range D).image fun i => (0,i)

inductive Flight : SetP → ℝ → ℕ → SetP → ℝ → Prop where
  | nil (A : SetP) (a : ℝ) : Flight A a 0 A a
  | cons {A B : SetP} {a z : ℝ} {b n : ℕ} (hb : b < 2)
      (tail : Flight (push A b) (root a b) n B z) : Flight A a (n+1) B z

theorem Flight.one (A : SetP) (a : ℝ) {b : ℕ} (hb : b < 2) :
    Flight A a 1 (push A b) (root a b) := .cons hb (.nil _ _)

theorem Flight.trans {A B C : SetP} {a z w : ℝ} {n m : ℕ}
    (h : Flight A a n B z) (g : Flight B z m C w) : Flight A a (n+m) C w := by
  induction h with
  | nil => simpa using g
  | @cons A B a z b n hb _ ih =>
    rw [Nat.succ_add]
    exact .cons hb (ih g)

theorem adv_level (p : Pt) (b : ℕ) : (adv b p).1 = p.1 + lift p b % 2 := rfl

theorem adv_state (p : Pt) (b : ℕ) :
    2 * (adv b p).2 = 3^(lift p b % 2)*lift p b + lift p b%2 := by
  have hc : lift p b%2 = 0 ∨ lift p b%2 = 1 := by omega
  change 2 * short (lift p b) = _
  rcases hc with h|h
  · simp only [short,h,ite_true,pow_zero,one_mul,add_zero]
    omega
  · simp only [short,h,one_ne_zero,ite_false,pow_one]
    omega

theorem adv_complement (p : Pt) : lift p 0 % 2 + lift p 1 % 2 = 1 := by
  have h : 3^p.1%2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  simp only [lift,mul_zero,add_zero,mul_one]
  omega

theorem mem_push {A : SetP} {p : Pt} (hp : p ∈ A) (b : ℕ) : adv b p ∈ push A b :=
  mem_image_of_mem _ hp

theorem push_card (A : SetP) (b : ℕ) : (push A b).card ≤ A.card := card_image_le

theorem push_ne {A : SetP} (h : A.Nonempty) (b : ℕ) : (push A b).Nonempty :=
  h.image _

theorem le_width {A : SetP} {p q : Pt} (hp : p ∈ A) (hq : q ∈ A) :
    q.1 - p.1 ≤ width A :=
  Finset.le_sup (f := fun z : Pt × Pt => z.2.1 - z.1.1)
    (show (p,q) ∈ A ×ˢ A from mem_product.mpr ⟨hp,hq⟩)

theorem width_le {A : SetP} {n : ℕ} (h : ∀ p ∈ A, ∀ q ∈ A, q.1 - p.1 ≤ n) :
    width A ≤ n := by
  unfold width
  apply Finset.sup_le
  rintro ⟨p,q⟩ hpq
  exact h p (mem_product.mp hpq).1 q (mem_product.mp hpq).2

theorem push_width (A : SetP) (b : ℕ) : width (push A b) ≤ width A + 1 := by
  apply width_le
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  have := le_width hx hy
  rw [adv_level,adv_level]
  omega

theorem Flight.basic {A B : SetP} {a z : ℝ} {n : ℕ} (h : Flight A a n B z) :
    B.card ≤ A.card ∧ (A.Nonempty → B.Nonempty) ∧ width B ≤ width A + n := by
  induction h with
  | nil => simp
  | @cons A B a z b n hb _ ih =>
    have hc := push_card A b
    have hw := push_width A b
    exact ⟨ih.1.trans hc,fun ha => ih.2.1 (push_ne ha b),by omega⟩

end Fuse

end
