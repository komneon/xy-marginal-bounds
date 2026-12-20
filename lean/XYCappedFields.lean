import XYMarginalEnergies

/-! Displacements beyond the cap see only the area of the two profiles.
In the first outer moment the prefactor b² is retained. -/
noncomputable section
open Finset XYMagnetization XYMarginalLattice XYMarginalOuter XYMarginalShells XYMarginalEnergies
open scoped BigOperators
namespace XYCappedFields

def farCoef (m : ℕ) : ℝ := 2*(1000*nearFactor m + 100*2^m) + 72000

theorem farCoef_pos (m : ℕ) : 0 ≤ farCoef m := by
  unfold farCoef nearFactor
  positivity

def Far {n : ℕ} (M : ℝ) (a : Field n) (m : ℕ) : Prop :=
  ∀ z : Square n, M < radius z → ∑ x, (cost a (x,x+z))^m ≤ farCoef m*M^2

private theorem farCoef_lower (m : ℕ) : 72000 ≤ farCoef m := by
  unfold farCoef nearFactor
  exact le_add_of_nonneg_left (by positivity)

private theorem liftArea {m : ℕ} {R M x : ℝ} (hR : 1 ≤ R) (hRM : R ≤ M)
    (h : x ≤ farCoef m*R^2) : x ≤ farCoef m*M^2 :=
  h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (zero_le_one.trans hR) hRM _)
    (farCoef_pos m))

private theorem farProbeFirst {n : ℕ} {M R ε : ℝ} (c d z : Square n)
    (hR : 1 ≤ R) (hRM : R ≤ M) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hz : M < radius z) :
    ∑ x, cost (probeTurns R ε c d) (x,x+z) ≤ farCoef 1*R^2 := by
  have hlt := hRM.trans_lt hz
  have single (p : Square n) :
      ∑ x, bondCost R p x (x+z) ≤ farCoef 1*R^2 := by
    have hs := fullFirstMoment R p z hR (radius_one z) (step_le z)
    rw [min_eq_right hlt.le, if_neg (not_le.mpr hlt), add_zero] at hs
    have hc : 0 ≤ nearFactor 1 := by unfold nearFactor; positivity
    refine (hs.trans (div_le_self (by positivity) (one_le_pow_of_one_le (Hone hR) 2))).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold farCoef
    linarith only [hc]
  calc
    _ ≤ ∑ x, ε^2*((bondCost R c x (x+z)+bondCost R d x (x+z))/2) := by
      apply sum_le_sum
      intro x _
      simp only [cost,XYContour.twistCost,XYIteration.squareEnds,probeRadians]
      exact (XYMarginal.costScale hε hε' _).trans
        (mul_le_mul_of_nonneg_left (twoPeakCost ..) (sq_nonneg _))
    _ = ε^2*(((∑ x, bondCost R c x (x+z))+(∑ x, bondCost R d x (x+z)))/2) := by
      rw [← mul_sum, ← sum_div, sum_add_distrib]
    _ ≤ ε^2*(farCoef 1*R^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
      exact (add_le_add (single c) (single d)).trans_eq (by ring)
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (farCoef_pos _) (sq_nonneg _))
      (pow_le_one 2 hε hε')

theorem farProbe {n : ℕ} {M R ε : ℝ} (c d : Square n) (hR : 1 ≤ R) (hRM : R ≤ M)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) {m : ℕ} (hm : 1 ≤ m) : Far M (probeTurns R ε c d) m := by
  intro z hz
  apply liftArea hR hRM
  rcases eq_or_lt_of_le hm with rfl | hm'
  · simpa only [pow_one] using farProbeFirst c d z hR hRM hε hε' hz
  let A := 1000*nearFactor m + 100*2^m
  have hA : 0 ≤ A := by dsimp [A, nearFactor]; positivity
  have hs := contourMoment R ε c d z hR (radius_one z) (step_le z) hε hε' hm'
  rw [min_eq_right (hRM.trans hz.le)] at hs
  have hH := Hpos hR
  have hep : (ε^2)^m ≤ 1 := pow_le_one m (sq_nonneg _) (pow_le_one 2 hε hε')
  calc
    _ ≤ (ε^2)^m*(2*(A*R^2/(H R)^(2*m))) := hs
    _ ≤ 2*(A*R^2/(H R)^(2*m)) := mul_le_of_le_one_left (by positivity) hep
    _ ≤ 2*(A*R^2) := mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (one_le_pow_of_one_le (Hone hR) _)) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 72000))
        (sq_nonneg _)

theorem farOuter {n : ℕ} {M R b : ℝ} (c d : Square n) (hR : 1 ≤ R) (hRM : R ≤ M)
    (hb : 0 ≤ b) (hb' : b ≤ 1/6) {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 3) :
    Far M (outerTurns R b c d) m := by
  intro z hz
  apply liftArea hR hRM
  have hs := outerMoment R b c d z hR (radius_one z) (step_le z) hb hb' hm hm'
  rw [min_eq_right (hRM.trans hz.le)] at hs
  have hk : (6*b)^2 ≤ 1 := pow_le_one 2 (by positivity) (by linarith)
  exact (hs.trans (mul_le_of_le_one_left (by positivity) (pow_le_one m (sq_nonneg _) hk))).trans
    (mul_le_mul_of_nonneg_right (le_trans (by norm_num) (farCoef_lower m)) (sq_nonneg _))

theorem farOuterFirst {n : ℕ} {M R b : ℝ} (c d z : Square n) (hR : 1 ≤ R) (hRM : R ≤ M)
    (hb : 0 ≤ b) (hb' : b ≤ 1/6) (hz : M < radius z) :
    ∑ x, cost (outerTurns R b c d) (x,x+z) ≤ b^2*farCoef 1*M^2 := by
  have hs := outerFirst R b c d z hR (radius_one z) (step_le z) hb hb'
  rw [min_eq_right (hRM.trans hz.le), div_self (zero_lt_one.trans_le hR).ne', Real.log_one,
      zero_div, mul_zero, add_zero] at hs
  rw [mul_assoc (b^2)]
  refine hs.trans ?_
  rw [show (6*b)^2*(2*(1000*R^2)) = b^2*(72000*R^2) by ring]
  exact mul_le_mul_of_nonneg_left
    (liftArea hR hRM (mul_le_mul_of_nonneg_right (farCoef_lower 1) (sq_nonneg _))) (sq_nonneg _)

#print axioms farProbe
#print axioms farOuter
#print axioms farOuterFirst

end XYCappedFields
