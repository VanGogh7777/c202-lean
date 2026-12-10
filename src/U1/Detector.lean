/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import U1.Mass
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace U1
open Finset

def sign (b : Bool) : ℝ := if b then -1 else 1
noncomputable def bsc (δ : ℝ) (b : Bool) := (1+δ*sign b)/2

theorem detector_sum (δ : ℝ) : (∑ b : Bool,bsc δ b)=1 := by
  simp [bsc,sign]; ring

theorem detector_first (δ : ℝ) : (∑ b : Bool,bsc δ b * sign b)=δ := by
  simp [bsc,sign]; ring

/-- Independent detectors on distinct selected sites. No thermal variable appears in this product. -/
theorem detector_monomial (I : Type*) [Fintype I] [DecidableEq I] (δ : ℝ) :
    (∑ e : I → Bool, (∏ i, bsc δ (e i))*(∏ i, sign (e i))) = δ^(Fintype.card I) := by
  classical
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => bsc δ b * sign b)]
  simp only [detector_first, prod_const, card_univ]

end U1
