# Zeta(7): exact cofinal residue equivalence

Status: PREPARED_SOURCE. No native work pass for this module. The separate
Zeta7DirectCofinal request zeta7-direct-cofinal-c2281ec7-e07-r1
remains untouched; its terminal state was not inspected here.
Target: +OddZetaConditional.Zeta7ResidueEquivalence:leanArts

## Sharp consequence of an actual failed tail

Let P:PhaseData 3, x=oddZeta 3, alpha_m=a_m/p_m, D_m=2*2^m.
The finite residue check from Zeta7DirectCofinal is exactly
  forall z in Z, |alpha_m-z| >= 1/D_m.
The phase tail at epsilon=1/2 is eventually valid by PhaseData.phaseError.
At m>=1 the existing direct module derives p_m^(-1/2)<1/D_m.

Assume that the phase tail holds at every m>=L, where L>=2,
and every square-index residue check at k*k fails for k>=L.
Then choose b_k in Z with |alpha_(k*k)-b_k|<1/D_(k*k).
Since clearingScale(k*k)=k!, the triangle inequality gives
  |k! x-b_k| <= 2/D_(k*k)=1/2^(k*k).
For k>=2, 4(k+1)<=2^(k*k): use k+1<=2^k and k+2<=k*k.
Therefore
  (k+1)|k! x-b_k| <=1/4 <=3/8.
With e_k=k!x-b_k, the integer
  b_(k+1)-(k+1)b_k=(k+1)e_k-e_(k+1)
has absolute value less than one on the entire tail and hence is zero.
Thus b_k/k! equals b_L/L! for all k>=L. The error bound forces
  x=b_L/L!.
This yields an explicit denominator under the two tail conditions,
not a rationality claim about the actual zeta value without them.

The generic locking proof is copied/adapted from
attack-on-zeta-odd/ZetaOddSoftMaster.lean at c2281ec7c2053a5b648cce4d11bccd04a2af9f7e.
The second lemma now returns the exact rational representation.
The donor source's own compilation status is not inferred.

## Equivalence and freedom of phase selection

Define CofinalSquareResidueCheck P:
  forall N, exists k>=N, residueCheck(a_(k*k),p_(k*k),k*k)=true.
If this fails, obtain a failed tail and enlarge its starting index to
cover the actual phase error threshold. The preceding theorem forces
rationality. Conversely any square-cofinal success implies ordinary
cofinal success because k*k>=k for k>=1.
The existing direct receiving theorem gives irrationality from ordinary
cofinal success. Hence, relative to PhaseData,
  CofinalResidueCheck P <-> Irrational (oddZeta 3)
  CofinalSquareResidueCheck P <-> Irrational (oddZeta 3).
For any P,Q both satisfying PhaseData, their cofinal truth values agree.
This is a nontrivial restriction on the proposed coordinate search:
the permitted prime and rounding choices do not create an inhabitant
of the cofinal certificate merely by being varied.

Public endpoints:
  ZETA7_RATIONAL_OF_SQUARE_TAIL_FAILURE
  ZETA7_RESIDUE_COFINAL_IFF
  ZETA7_SQUARE_RESIDUE_COFINAL_IFF
  ZETA7_RESIDUE_COFINAL_IFF_SQUARE
  ZETA7_RESIDUE_COFINAL_PHASE_INVARIANCE

No new custom axiom, no sorry, no global irrationality assumption,
no new witness of cofinality. Both directions of the equivalence are
conditional on PhaseData, and the equivalence does not settle either
side. The remaining substantive research is an independent proof of
cofinal modular separation (or another genuinely sufficient arithmetic
certificate), not another renaming of the witness condition.

No local Lean/Lake/kernel audit, explicit hashing, goal/pin change,
new worker assignment, or native submission for this module.
