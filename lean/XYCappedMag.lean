import XYMarginalTheorem

/-! Pass a capped two-point estimate to the squared magnetization.
For each positive detuning the cap is fixed as the volume grows. The
one-sided small-detuning limit is taken only after this limsup. -/
noncomputable section
open Filter XYResponse XYMagnetization XYMarginal XYMarginalLattice
open scoped Topology
namespace XYCappedMag

/-- A uniformly bounded number of sites per row can lie inside the cap.
Their contribution vanishes by the square-window estimate. -/
theorem order_le_of_capped {K g δ M A α : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (_hα : 0 < α)
    (h : ∀ (n : ℕ) (i j : Square n),
      |expectation (angleMeasure _) (energy n K g δ) 0 (bond i j) 0|
        ≤ A/(min M (base i j))^α) :
    order K g δ ≤ A/M^α := by
  have hM' := zero_le_one.trans hM
  rw [div_eq_mul_inv, ← Real.rpow_neg hM']
  apply orderFromWindow hA hM
  intro n i j hij
  have hh : M ≤ base i j := by
    apply hij.trans
    change max 1 ((squareDistance i j : ℝ)/16) ≤ max (length i j) 1
    exact max_le (le_max_right ..)
      (((div_le_self (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 16)).trans
        (maxDistance_le_length i j)).trans (le_max_left ..))
  refine (le_abs_self _).trans ((h n i j).trans_eq ?_)
  rw [min_eq_left hh, Real.rpow_neg hM', div_eq_mul_inv]

theorem cap_exp {G g δ : ℝ} (hg : 0 < g) (hG : 0 < G) (A α : ℝ) :
    A / ((G/g)^(1/δ))^α = A * Real.exp (-(α/δ) * Real.log (G/g)) := by
  have hp := div_pos hG hg
  rw [← Real.rpow_mul hp.le, Real.rpow_def_of_pos hp, div_eq_mul_inv A, ← Real.exp_neg]
  congr 2
  ring

/-- The nonnegativity follows directly from the squared vector observable. -/
theorem order_nonneg (K g δ : ℝ) : 0 ≤ order K g δ := by
  unfold order
  refine le_limsup_of_le (isBoundedUnder_of ⟨1, ?_⟩) ?_
  · intro n
    simpa using finiteMeanBound (energy n K g δ) (fun _ => ∅) 0 zero_le_one (by simp)
      (fun i j _ => expectation_le_one _ _ _ _ _ (fun _ => Real.cos_le_one _))
  · intro u hu
    obtain ⟨n, hn⟩ := hu.exists
    refine le_trans ?_ hn
    apply expectation_nonneg
    intro θ
    rw [squaredMag_value]
    positivity

/-- For fixed K and 0 < g < G, a common prefactor and exponent give
decay faster than every power as the detuning decreases to zero. -/
theorem flat_of_exp {K g G A α : ℝ} (hg : 0 < g) (hgG : g < G) (hα : 0 < α) (s : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      order K g δ ≤ A * Real.exp (-(α/δ) * Real.log (G/g))) :
    Tendsto (fun δ => order K g δ / δ^s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply flatOnset (A := A) (mul_pos hα (Real.log_pos ((one_lt_div hg).mpr hgG))) s
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with δ hδ hu
  have hu' : δ < 1/8 := hu
  refine ⟨order_nonneg .., (h δ hδ hu'.le).trans_eq ?_⟩
  congr 2
  ring

#print axioms order_le_of_capped
#print axioms cap_exp
#print axioms flat_of_exp

end XYCappedMag
