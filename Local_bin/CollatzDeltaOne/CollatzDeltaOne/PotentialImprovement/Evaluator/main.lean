import CollatzDeltaOne.PotentialImprovement.Spine.Point

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def P : ℕ := 10^24
def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4240426567740000,34452295557,4455,16),
   (3954077228910000,58900905229,5967,8),
   (3430082547040000,90651990772,7977,4),
   (3254308586830000,135214522107,10654,2),
   (3561871668920000,209219475168,14225,1)]

def uNum : ℕ := (rows.foldl (fun a r => a * r.1 * 1000000) 1)^33
def uDen (K : ℕ) : ℕ :=
  (rows.foldl (fun a r => a * 10000 * r.2.1 * (1000000 + r.2.2.2*K)) 1)^33
def uFloor (K : ℕ) : ℕ := P*uNum/uDen K

def fNum (K : ℕ) : ℕ :=
  rows.foldl (fun a r => a *
    (525333 * 49999999 * 10^16 * (1000000+r.2.2.2*K))^r.2.2.2)
    (727867648158^32)
def fDen (K : ℕ) : ℕ :=
  rows.foldl (fun a r => a *
    (1000000*(49999999-r.2.2.1)*r.1*r.2.2.2*K)^r.2.2.2)
    (64*(10^12)^32)
def fCeil (K : ℕ) : ℕ := (P*fNum K+fDen K-1)/fDen K

def priceDifference (d : ℕ) : ℕ :=
  if d = 21 then P*933032991536^d/(10^12)^d
  else P*933032991536^d*(10^12-933032991536)/(10^12)^(d+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem regression :
    uFloor 570000 = 25041210765187347233214490371373949 ∧
    uFloor 650000 = 11233190665872811568777036958 ∧
    uFloor 700000 = 2343105780535714148716218 ∧
    uFloor 900000 = 239401586116 ∧
    fCeil 570000 = 4097445991370739988686220 ∧
    fCeil 650000 = 1978660835881602987847786 ∧
    fCeil 700000 = 1352072510137490153677942 ∧
    fCeil 900000 = 430873919359236792711885 := by
  decide

theorem correctedCandidate :
    (363106041247661670699308642 : ℕ) <
      363106041253456299101730746 := by norm_num

end CollatzDeltaOne.PotentialImprovement.Evaluator
