import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Track B: the discriminant term in the averaged Colmez formula

Unconditional sub-lemma about the *statement* of `ERHLiteratureInputs.AveragedColmez`:
the quantity `|disc F| / |disc k|` appearing under the logarithm is a natural number `≥ 1`,
so the term `(1/4) log (|disc F|/|disc k|)` is well defined and non-negative.
This does NOT discharge or weaken any external axiom.
-/

open NumberField

namespace TrackB

variable (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

/-- `|disc k|` divides `|disc F|` (as natural numbers). -/
theorem natAbs_discr_dvd : (discr k).natAbs ∣ (discr F).natAbs :=
  Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr k F)

/-- The ratio in `AveragedColmez` is at least 1. -/
theorem one_le_discr_ratio :
    (1 : ℝ) ≤ ((discr F).natAbs : ℝ) / ((discr k).natAbs : ℝ) := by
  have hk : 0 < (discr k).natAbs := Int.natAbs_pos.mpr (discr_ne_zero k)
  have hF : 0 < (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have hle : (discr k).natAbs ≤ (discr F).natAbs := Nat.le_of_dvd hF (natAbs_discr_dvd k F)
  rw [le_div_iff₀ (by exact_mod_cast hk)]
  simpa using (by exact_mod_cast hle : ((discr k).natAbs : ℝ) ≤ ((discr F).natAbs : ℝ))

/-- The logarithmic discriminant term of the averaged Colmez formula is non-negative. -/
theorem discr_log_term_nonneg :
    0 ≤ (1 / 4 : ℝ) * Real.log (((discr F).natAbs : ℝ) / ((discr k).natAbs : ℝ)) :=
  mul_nonneg (by norm_num) (Real.log_nonneg (one_le_discr_ratio k F))

end TrackB

#print axioms TrackB.natAbs_discr_dvd
#print axioms TrackB.one_le_discr_ratio
#print axioms TrackB.discr_log_term_nonneg
