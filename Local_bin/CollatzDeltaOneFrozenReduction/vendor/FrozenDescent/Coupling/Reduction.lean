/- Adapted from Level.Descent.Coupling.Reduction by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters
public import FrozenDescent.Coupling.Bins
public import FrozenDescent.Coupling.Recovery
public import FrozenDescent.Coupling.CommonWord

/-!
# Reducing the number of surviving classes

As long as too many particles remain, a short common word merges
many pairs simultaneously. The estimate counts only particles
which merge with a representative outside the set being deleted.
-/

@[expose] public section
namespace Fuse.Linear

private theorem reduce_aux {L a : ℕ} (s : Scale L a) (pair : PairBound)
    (k : ℕ) {m : ℕ} {A : SetP} {x : ℝ}
    (hk : A.card = k) (hv : Valid A x) (hl : Levels A m)
    (hc : A.card ≤ 2^40*L) (hm : mass A x ≤ 2^50*L)
    (hroom : A.card + 2^40 * m ≤ 2^40 * (512*L)) :
    ∃ B z n, m+n ≤ 512*L ∧ Flight A x n B z ∧ Thin L a B z := by
  induction k using Nat.strong_induction_on generalizing m A x with
  | h k ih =>
    have hl' : Levels A (512*L) := fun p hp => (hl p hp).trans (by omega)
    by_cases hsmall : A.card*a ≤ 2^52*L
    · refine ⟨A,x,0,by omega,.nil _ _,hv,hc,hsmall,?_,hm⟩
      exact width_le fun _ _ q hq => (Nat.sub_le q.1 _).trans (hl' q hq)
    have ha : a ≠ 1 := by
      intro e
      rw [e,mul_one] at hsmall
      omega
    obtain ⟨U,hu,hub,hur⟩ := bins s pair hv hl' hm (lt_of_not_ge hsmall)
    obtain ⟨B,y,hf,hcB⟩ := choose_word s ha hu hub hur x
    obtain ⟨C,z,hg,hv',hm'⟩ := cool s hv hc hm hf
    let b := 128*a+2^16*a
    have hfg : Flight A x b C z := hf.trans hg
    have hdel : C.card + 2^40*b ≤ A.card := by
      have := hg.basic.1
      unfold b
      omega
    have hlt : C.card < k := by
      have := s.one
      unfold b at hdel
      omega
    have hcC := hfg.basic.1.trans hc
    have hroom' : C.card+2^40*(m+b) ≤ 2^40*(512*L) := by omega
    obtain ⟨E,y',n,hn,hh,he⟩ :=
      ih C.card hlt rfl hv' (hfg.level hl) hcC hm' hroom'
    exact ⟨_,_,_,by simpa only [Nat.add_assoc] using hn,hfg.trans hh,he⟩

theorem thin {L a D : ℕ} (s : Scale L a) (pair : PairBound)
    (hD : 0 < D) (hd : D ≤ 2^L) :
    ∃ B z n, n ≤ 512*L ∧ Flight (initial D) 0 n B z ∧ B.Nonempty ∧ Thin L a B z := by
  obtain ⟨A,x,hf,hv,hne,hl,hc,hm⟩ := start s.pos hD hd
  obtain ⟨B,z,n,hn,hg,hb⟩ :=
    reduce_aux s pair A.card rfl hv hl hc hm (by omega)
  exact ⟨B,z,_,hn,hf.trans hg,hg.basic.2.1 hne,hb⟩

end Fuse.Linear
end
