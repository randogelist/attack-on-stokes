# CS08_NATIVE_ADAPTER_STATIC_AUDIT_01

**Target:** CS08_FULL_CARRIER_PERFECT_INDEPENDENCE.lean
**Inspection type:** read-only source audit and source-only corrections.
**No compilation, worker submission, or kernel execution.**

## 1. Corrections applied

### A. Missing code-homeomorphism import

The actual readout calls rcCodeHomeomorph, whose declaration is in
  CS01_KX04_POLYNOMIAL_FIBERS/supplication_02/CodingHomeomorph.lean.

That module was not previously imported transitively by the CS08
ordinary-row donor. The explicit import has now been added.

### B. Missing completeness instance for generic fusion

The reused theorem cs04_countable_fusion requires:
  [MetricSpace X] [CompleteSpace X] [Nonempty X].

The CS08 carrier is the subtype H(b,σ). Nonemptiness alone does not
supply completeness. The source now installs
  CompactSpace {x : ℝ // x∈H(b,σ)}
from the existing theorem
  Frontdoor.compact_H_of_variable_tail b hb σ.

Compactness of a metric space supplies completeness. The compactness
instance is installed inside the generic fusion theorem, not assumed
silently by callers.

The public CS08 endpoint now carries hb : 2≤b to discharge this
compactness theorem.

### C. Avoid duplicated fusion body

The final perfect-independence theorem now calls the single
cs08_full_carrier_fusion wrapper and consumes its relation-avoidance
witness. It no longer duplicates the scheduler/fusion construction.
This reduces elaboration surface and keeps the generic fusion contract
in one declaration.

## 2. Source facts checked

- cs03_perfect_open_uncountable expects a relative open set U : Set Q,
  exactly matching the subtype-open-patch use in CS08.
- cs04_countable_fusion requires a complete metric carrier and a
  nonempty instance; these are now explicitly supplied.
- cs04_cantorCopy_range turns the continuous injective Cantor map
  into the required compact perfect range.
- rcCodeHomeomorph is defined in the CS01 CodingHomeomorph module;
  its explicit import is now present.
- FDSP2 jetValue is a concrete function of residual s:
    iteratedDeriv m (fun w => iteratedDeriv l
      (transform ω A (w+h)) t) s.
  Therefore evaluating at s=0 with h=2k+1 is valid; the shifted
  argument remains in Re>1 near zero.

## 3. Remaining source-level risks (not compiler findings)

The following declarations still require native elaboration:
- MvPolynomial.exists_rename_eq_of_vars_subset_range and the
  evaluation rewrite in cs08_independent_of_finite_block_avoidance;
- the exact Countable instance and exists_surjective_nat use for the
  dependent polynomial-relation type;
- the ordinary-row adapter's proof of injectivity for the dependent
  DirichletLIndex structure;
- the cs08Readout specialization's coercions and Jet field values;
- the full CS08 analytic provider, which is not yet implemented.

These are explicitly UNKNOWN, not passed or failed.

## 4. Evidence boundary

The edits are source-only corrections. They do not establish that the
module compiles. The Lake target remains opt-in. No native worker
request has been submitted, and no existing worker receipt has been
promoted.
