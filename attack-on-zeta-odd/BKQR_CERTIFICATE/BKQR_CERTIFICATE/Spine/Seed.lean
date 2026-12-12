import BKQR_CERTIFICATE.Spine.Rows

/-! Binding of the two supplied exact upper fractions at level 16.
The numeral checks concern only the captured data. No equality with the
prime enumeration is assumed silently. -/

namespace BKQ.Certificate
noncomputable section

def captured : Order → ℕ × ℕ
  | .five =>
    (375478006332361638748391173776352021238248474454637562606965304844034695896430514501900855940661514006432502953575114946908609954447360,
     750926707208348171040547317856971052121660974458611096571866052539274965203487695454884927378227005229799192661849565494644072551284736)
  | .seven =>
    (4940575911201109947624864550196912719293806757957625472281595196770400503840094169663114665966370307637175011757920581026025089083113472,
     9880960253937516757586495359119895457277051439394491082855270662382658080569550591681054406890698034193189950655969495848111629311934464)

def Replay16 (s : Order) : Prop := rowData s 16 = captured s

def recordedTick : Order → ℕ
  | .five => 32770
  | .seven => 32769

theorem captured_rounding (s : Order) :
    rounded 16 (captured s) = recordedTick s := by
  cases s <;> decide

theorem captured_threshold (s : Order) : recordedTick s < 36864 := by
  cases s <;> decide

theorem seed_replayed (s : Order) (replay : Replay16 s) :
    h s 16 = recordedTick s := by
  unfold Replay16 at replay
  unfold h
  rw [replay]
  exact captured_rounding s

theorem seed_of_replay (s : Order) (replay : Replay16 s) : h s 16 < 36864 := by
  rw [seed_replayed s replay]
  exact captured_threshold s

/-- It also suffices to bound the actual prime sum. Exact replay of all
digits of the captured pair is optional. -/
def SeedBound (s : Order) : Prop :=
  0 < (rowData s 16).2 ∧
  65536 * (rowData s 16).1 ≤ 36863 * (rowData s 16).2

theorem seed_of_bound (s : Order) (hs : SeedBound s) : h s 16 < 36864 := by
  unfold SeedBound at hs
  unfold h rounded
  generalize rowData s 16 = data at hs ⊢
  obtain ⟨hd,hb⟩ := hs
  rw [if_neg (by omega : ¬ data.2 ≤ data.1)]
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [show (2 : ℕ)^16 = 65536 by decide]
  omega

end
end BKQ.Certificate
