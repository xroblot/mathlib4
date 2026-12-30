/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Discriminant of a quadratic polynomial

This file relates the factorization of a polynomial of degree `2` over a field to its discriminant.

## Main results

* `Polynomial.irreducible_iff_not_isSquare_discr`: if `2 ≠ 0`, then a polynomial of degree `2` is
  irreducible if and only if its discriminant is not a square.

* `Polynomial.splits_iff_isSquare_discr`: if `2 ≠ 0`, then a polynomial of degree `2` splits if and
  only if its discriminant is a square.

* `Polynomial.eq_mul_of_discr_eq_sq`: the factorization given by the quadratic formula.
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

theorem IsRoot.discr_eq_sq {R : Type*} [CommRing R] {f : R[X]} {x : R} (hx : f.IsRoot x)
    (hf : f.degree = 2) :
    f.discr = (2 * f.coeff 2 * x + f.coeff 1) ^ 2 := by
  rw [IsRoot.def, eq_quadratic_of_degree_le_two hf.le] at hx
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
  rw [discr_of_degree_eq_two hf]
  linear_combination -4 * f.coeff 2 * hx

variable {K : Type*} [Field K] {f : K[X]}

theorem irreducible_of_not_isSquare_discr (hf : f.degree = 2) (h : ¬ IsSquare f.discr) :
    Irreducible f := by
  have hf' : f.natDegree = 2 := natDegree_eq_of_degree_eq_some hf
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hf']) fun x hx ↦ h ?_
  rw [hx.discr_eq_sq hf]
  exact IsSquare.sq _

variable [NeZero (2 : K)] {s : K}

/-- If the discriminant of `f` is the square of `s`, then `f` splits into the two linear factors
given by the quadratic formula. -/
theorem eq_mul_of_discr_eq_sq (hf : f.degree = 2) (h : f.discr = s ^ 2) :
    f = C (f.coeff 2) * (X - C ((-f.coeff 1 + s) / (2 * f.coeff 2))) *
      (X - C ((-f.coeff 1 - s) / (2 * f.coeff 2))) := by
  have h₂ : (2 : K) ≠ 0 := two_ne_zero
  have ha : f.coeff 2 ≠ 0 := coeff_ne_zero_of_eq_degree hf
  rw [discr_of_degree_eq_two hf] at h
  generalize hx : (-f.coeff 1 + s) / (2 * f.coeff 2) = x
  generalize hy : (-f.coeff 1 - s) / (2 * f.coeff 2) = y
  have hb : f.coeff 1 = -f.coeff 2 * (x + y) := by grind
  have hc : f.coeff 0 = f.coeff 2 * (x * y) := by grind
  nth_rw 1 [eq_quadratic_of_degree_le_two hf.le, hb, hc]
  simp only [map_mul, map_add, map_neg]
  ring

theorem irreducible_iff_not_isSquare_discr (hf : f.degree = 2) :
    Irreducible f ↔ ¬ IsSquare f.discr := by
  refine ⟨fun h ⟨s, hs⟩ ↦ ?_, irreducible_of_not_isSquare_discr hf⟩
  have ha : f.coeff 2 ≠ 0 := coeff_ne_zero_of_eq_degree hf
  have := h.isUnit_or_isUnit (eq_mul_of_discr_eq_sq hf (hs.trans (pow_two s).symm))
  simp [isUnit_iff_degree_eq_zero, ha] at this

theorem splits_iff_isSquare_discr (hf : f.degree = 2) : f.Splits ↔ IsSquare f.discr := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h.exists_eval_eq_zero (by simp [hf])
    rw [IsRoot.discr_eq_sq hx hf]
    exact IsSquare.sq _
  · rw [eq_mul_of_discr_eq_sq hf (hs.trans (pow_two s).symm)]
    exact ((Splits.C _).mul (.X_sub_C _)).mul (.X_sub_C _)

theorem normalizedFactors_of_discr_eq_sq [DecidableEq K] (hf : f.degree = 2)
    (h : f.discr = s ^ 2) :
    normalizedFactors f = {X - C ((-f.coeff 1 + s) / (2 * f.coeff 2)),
      X - C ((-f.coeff 1 - s) / (2 * f.coeff 2))} := by
  have ha : IsUnit (C (f.coeff 2)) := isUnit_C.mpr (coeff_ne_zero_of_eq_degree hf).isUnit
  nth_rw 1 [eq_mul_of_discr_eq_sq hf h]
  rw [mul_assoc, normalizedFactors_mul ha.ne_zero (mul_ne_zero (X_sub_C_ne_zero _)
      (X_sub_C_ne_zero _)), normalizedFactors_of_isUnit ha, zero_add,
    normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    normalizedFactors_irreducible (irreducible_X_sub_C _),
    normalizedFactors_irreducible (irreducible_X_sub_C _), (monic_X_sub_C _).normalize_eq_self,
    (monic_X_sub_C _).normalize_eq_self, Multiset.singleton_add, Multiset.insert_eq_cons]

end Polynomial
