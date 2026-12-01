import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-volume estimates for products of logarithmic twist costs. -/

noncomputable section
open Finset
open scoped BigOperators
namespace XYOverlap

/-- Finite Hölder, with arbitrary positive upper bounds for the norms.
The factors can coincide and are not assumed to be independent. -/
theorem mixedHolder {X : Type*} [Fintype X] {m : ℕ} (hm : 0 < m)
    (f : Fin m → X → ℝ) (a : Fin m → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (ha : ∀ i, 0 < a i) (hMom : ∀ i, ∑ x, (f i x)^m ≤ (a i)^m) :
    (∑ x, ∏ i, f i x) ≤ ∏ i, a i := by
  let y := fun i x => f i x / a i
  have hy i x : 0 ≤ y i x := div_nonneg (hf i x) (ha i).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnorm i : ∑ x, (y i x)^m ≤ 1 := by
    simp only [y, div_pow, ← Finset.sum_div]
    exact (div_le_one (pow_pos (ha i) _)).mpr (hMom i)
  have hw : ∑ _ : Fin m, (1 / (m : ℝ)) = 1 := by simp [hmR.ne']
  have hpt (x : X) : (∏ i, y i x) ≤ ∑ i, (1/(m : ℝ)) * (y i x)^m := by
    have ha' := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m))
      (fun _ => (1 / (m : ℝ))) (fun i => (y i x)^m)
      (fun _ _ => one_div_nonneg.mpr hmR.le) hw (fun i _ => pow_nonneg (hy i x) _)
    have hroot i : ((y i x)^m) ^ (1 / (m : ℝ)) = y i x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hy i x), mul_one_div_cancel hmR.ne', Real.rpow_one]
    simpa only [hroot] using ha'
  have hs : (∑ x, ∏ i, y i x) ≤ 1 := calc
    _ ≤ ∑ x, ∑ i, (1 / (m : ℝ)) * (y i x)^m := Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ i, (1 / (m : ℝ)) * ∑ x, (y i x)^m := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ _ : Fin m, (1 / (m : ℝ)) := Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm i) (one_div_nonneg.mpr hmR.le)
    _ = 1 := hw
  have heq (x : X) : (∏ i, y i x) * (∏ i, a i) = ∏ i, f i x := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => div_mul_cancel₀ _ (ha i).ne'
  have h := mul_le_mul_of_nonneg_right hs (Finset.prod_nonneg
    (s := (Finset.univ : Finset (Fin m))) fun i _ => (ha i).le)
  simpa only [Finset.sum_mul, heq, one_mul] using h

/-- At fixed displacement the distinguished profile has radius r. The other
profiles can use their full moment bound at separation h. -/
theorem mixedAtJump {X : Type*} [Fintype X] (n : ℕ) {C r h : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hh : 0 < h) (f : Fin (n+1) → X → ℝ)
    (hf : ∀ i x, 0 ≤ f i x)
    (hfirst : ∑ x, (f 0 x)^(n+1) ≤ C*(min r h)^2)
    (hrest : ∀ i : Fin n, ∑ x, (f i.succ x)^(n+1) ≤ C*h^2) :
    ∑ x, ∏ i, f i x ≤ C * (min r h)^(2/(n+1 : ℝ)) * h^(2-2/(n+1 : ℝ)) := by
  let d : ℝ := n + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hcast : ((n+1 : ℕ) : ℝ) = d := by simp [d]
  let s : Fin (n+1) → ℝ := Fin.cases (min r h) (fun _ => h)
  have hs (i) : 0 < s i := Fin.cases (lt_min hr hh) (fun _ => hh) i
  let a := fun i => C^(d⁻¹) * (s i)^(2/d)
  have ha (i) : 0 < a i := mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos (hs i) _)
  have hc : (C^(d⁻¹))^(n+1) = C := by
    simpa only [hcast] using Real.rpow_inv_natCast_pow hC.le (Nat.succ_ne_zero n)
  have hp (u : ℝ) (hu : 0 ≤ u) : (u^(2/d))^(n+1) = u^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, hcast, div_mul_cancel₀ _ hd.ne', Real.rpow_two]
  have hnorm (i) : ∑ x, (f i x)^(n+1) ≤ (a i)^(n+1) := by
    dsimp only [a]
    rw [mul_pow, hc, hp _ (hs i).le]
    exact Fin.cases hfirst hrest i
  apply (mixedHolder (Nat.zero_lt_succ _) f a hf ha hnorm).trans_eq
  have hCprod : C^(d⁻¹) * (C^(d⁻¹))^n = C := by rw [← pow_succ', hc]
  have hexp : (2/d) * (n : ℝ) = 2 - 2/d := by
    field_simp [hd.ne']
    dsimp [d]
    ring
  have htail : (h^(2/d))^n = h^(2-2/d) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, hexp]
  rw [Fin.prod_univ_succ]
  change (C^(d⁻¹) * (min r h)^(2/d)) * (∏ _ : Fin n, (C^(d⁻¹) * h^(2/d))) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  calc
    _ = (C^(d⁻¹) * (C^(d⁻¹))^n) * (min r h)^(2/d) * (h^(2/d))^n := by ring
    _ = _ := by rw [hCprod, htail]

private theorem geomBound {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q^i ≤ 1/(1-q) := by
  rw [le_div_iff₀ (sub_pos.mpr hlt), geom_sum_mul_neg]
  linarith only [pow_nonneg hq n]

/-- Geometric summation of a finite number of dyadic shells, without any
constant depending on that number. Applicable also to the far displacement sum. -/
theorem negativeShellBudget {s : ℝ} (hs : s < 0) (n : ℕ) :
    ∑ j ∈ range n, ((2 : ℝ)^s)^j ≤ 1/(1-(2 : ℝ)^s) := by
  apply geomBound (Real.rpow_nonneg (by norm_num) _)
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs

/-- The two shell exponents in the spatial m-th moment are negative
precisely in the range used for the nine-fold estimate. -/
theorem shellMargins {m : ℕ} (hm : 2 ≤ m) (h9 : m ≤ 9) :
    2*(11/100 : ℝ)*m-2 < 0 ∧ 2-2*(m : ℝ) < 0 ∧ (1/8 : ℝ)-2/m < 0 := by
  have hlo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hhi : (m : ℝ) ≤ 9 := by exact_mod_cast h9
  refine ⟨by linarith, by linarith, sub_neg.mpr ?_⟩
  apply (lt_div_iff (by linarith : 0 < (m : ℝ))).mpr
  linarith

#print axioms mixedHolder
#print axioms mixedAtJump
#print axioms negativeShellBudget
#print axioms shellMargins
end XYOverlap
