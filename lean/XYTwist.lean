import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inequalities for complex rotations at K = 6/5, σ = 15/8. The cutoff
optimizations use the lattice profile estimates in the companion note. -/

noncomputable section
open Finset Filter Set
open scoped BigOperators Topology

namespace XYTwist

theorem twoProfileCost (u v : ℝ) :
    Real.cosh (u - v) - 1 ≤ ((Real.cosh (2 * u) - 1) + (Real.cosh (2 * v) - 1)) / 2 := by
  rw [Real.cosh_sub, Real.cosh_two_mul, Real.cosh_two_mul]
  nlinarith [sq_nonneg (Real.cosh u - Real.cosh v), sq_nonneg (Real.sinh u + Real.sinh v)]

/-- The same majorant is quadratic for short bonds and linear for long ones. -/
theorem logTwistBondCost {u k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hu : |u| ≤ Real.log (1 + h / k)) :
    Real.cosh u - 1 ≤ h ^ 2 / (2 * k * (k + h)) := by
  have hk' : 1 ≤ 1 + h / k := by linarith [div_nonneg hh hk.le]
  have hp : 0 < 1 + h / k := by linarith
  have hkh : k + h ≠ 0 := by linarith
  calc
    Real.cosh u - 1 ≤ Real.cosh (Real.log (1 + h / k)) - 1 := by
      apply sub_le_sub_right
      apply Real.cosh_le_cosh.mpr
      rwa [abs_of_nonneg (Real.log_nonneg hk')]
    _ = h ^ 2 / (2 * k * (k + h)) := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hp]
      field_simp [hk.ne', hp.ne', hkh]
      ring

theorem quadratic_le_cosh (u : ℝ) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  have h : |u / 2| ≤ |Real.sinh (u / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hsq := sq_le_sq.mpr h
  have hdouble := Real.cosh_two_mul (x := u / 2)
  rw [show 2 * (u / 2) = u by ring] at hdouble
  nlinarith [Real.cosh_sq_sub_sinh_sq (u / 2)]

/-- With d a gradient and f a unit flow, finite flow energy bounds the gain
of every bare twist on the graph. Edges are counted once. -/
theorem bareGain_le_flowEnergy {E : Type*} (edges : Finset E) (J d f : E → ℝ)
    (hJ : ∀ e ∈ edges, 0 < J e) :
    (∑ e ∈ edges, f e * d e) - (∑ e ∈ edges, J e * (Real.cosh (d e) - 1)) ≤
      ∑ e ∈ edges, (f e) ^ 2 / (2 * J e) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e he
  have hj := hJ e he
  have hq := mul_le_mul_of_nonneg_left (quadratic_le_cosh (d e)) hj.le
  calc
    _ ≤ f e * d e - J e * ((d e) ^ 2 / 2) := by linarith
    _ ≤ (f e) ^ 2 / (2 * J e) := by
      apply (le_div_iff₀ (by linarith : 0 < 2 * J e)).mpr
      nlinarith [sq_nonneg (J e * d e - f e)]

private lemma innerOctaves {u : ℝ} (hu : 1 < u) (m : ℕ) :
    ∑ n ∈ range (m + 1), u ^ n ≤ (u / (u - 1)) * u ^ m := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hu), geom_sum_mul, pow_succ]
  linarith [mul_comm (u ^ m) u]

private lemma outerOctaves {u : ℝ} (hu : 0 ≤ u) (hu2 : u < 2) (m n : ℕ) :
    2 ^ m * (∑ i ∈ range n, (u / 2) ^ (m + i)) ≤ (1 / (1 - u / 2)) * u ^ m := by
  have hv : 0 < 1 - u / 2 := by linarith
  have hsum : ∑ i ∈ range n, (u / 2) ^ i ≤ 1 / (1 - u / 2) := by
    rw [le_div_iff₀ hv, geom_sum_mul_neg]
    linarith [pow_nonneg (by linarith : 0 ≤ u / 2) n]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, show 2 * (u / 2) = u by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (pow_nonneg hu m)

/-- Count dyadic bond lengths n against dyadic source radii m. After the
two geometric lattice counts, u = 2^(2-σ). N is an arbitrary far-bond
cutoff and does not enter the bound. -/
theorem dyadicTailBudget {u : ℝ} (hu : 1 < u) (hu2 : u < 2) (M N : ℕ) :
    (∑ m ∈ range (M + 1), ((∑ n ∈ range (m + 1), u ^ n) +
      2 ^ m * ∑ j ∈ range N, (u / 2) ^ (m + j))) ≤
      (u / (u - 1) + 1 / (1 - u / 2)) * ((u / (u - 1)) * u ^ M) := by
  have hu0 : 0 < u := by linarith
  let c := u / (u - 1) + 1 / (1 - u / 2)
  have hc : 0 ≤ c := add_nonneg (div_nonneg hu0.le (sub_pos.mpr hu).le)
    (div_nonneg (by norm_num) (by linarith))
  calc
    _ ≤ ∑ m ∈ range (M + 1), c * u ^ m := by
      apply Finset.sum_le_sum
      intro m _
      simpa only [c, add_mul] using add_le_add (innerOctaves hu m) (outerOctaves hu0.le hu2 m N)
    _ = c * ∑ m ∈ range (M + 1), u ^ m := Finset.mul_sum .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (innerOctaves hu M) hc

/-- With a thermal decay factor the dyadic base u = 2^(2-σ-ρ) is below
one. The long-bond cost is then at most linear in the number of near shells. -/
theorem thermalDyadicBudget {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (M N : ℕ) :
    (∑ m ∈ range (M + 1), ((∑ n ∈ range (m + 1), u ^ n) +
      2 ^ m * ∑ j ∈ range N, (u / 2) ^ (m + j))) ≤
      ((M : ℝ) + 1) * (1 / (1 - u) + 1 / (1 - u / 2)) := by
  have hnear (m : ℕ) : ∑ n ∈ range (m + 1), u ^ n ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ (sub_pos.mpr hu1), geom_sum_mul_neg]
    linarith only [pow_nonneg hu (m + 1)]
  have hfar (m : ℕ) := outerOctaves hu (by linarith : u < 2) m N
  calc
    _ ≤ ∑ _ ∈ range (M + 1), (1 / (1 - u) + 1 / (1 - u / 2)) := by
      refine Finset.sum_le_sum fun m _ => add_le_add (hnear m) ((hfar m).trans ?_)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one m hu hu1.le)
        (show (0 : ℝ) ≤ 1 / (1 - u / 2) by apply div_nonneg (by norm_num); linarith)
    _ = _ := by simp [mul_add]

def shortRangePower : ℝ := 5 / (12 * Real.pi)
def magneticPower : ℝ := 10 / (3 * Real.pi)

private lemma piUpper : Real.pi < (16 : ℝ) / 5 :=
  lt_trans Real.pi_lt_d2 (by norm_num)

theorem optimalGain :
    2 * shortRangePower - 2 * Real.pi * (6 / 5 : ℝ) * shortRangePower ^ 2 = shortRangePower := by
  unfold shortRangePower
  field_simp [Real.pi_ne_zero]
  ring

theorem magneticPower_gt_one : 1 < magneticPower := by
  unfold magneticPower
  apply (one_lt_div (by linarith [Real.pi_pos] : 0 < 3 * Real.pi)).mpr
  linarith only [piUpper]

private lemma trialCoshBound : Real.cosh shortRangePower ≤ 72 / 71 := by
  have hπ : 0 < 12 * Real.pi := by linarith [Real.pi_pos]
  have hp : 0 ≤ shortRangePower := div_nonneg (by norm_num) hπ.le
  have hp' : shortRangePower ≤ 1 / 6 := by
    unfold shortRangePower
    apply (div_le_iff₀ hπ).mpr
    linarith [Real.pi_gt_three]
  have hs : shortRangePower ^ 2 / 2 ≤ 1 / 72 := by
    nlinarith [mul_self_le_mul_self hp hp']
  have he : Real.exp (1 / 72 : ℝ) ≤ 72 / 71 := by
    convert Real.exp_bound_div_one_sub_of_interval (x := 1 / 72) (by norm_num) (by norm_num) using 1
    norm_num
  exact (Real.cosh_le_exp_half_sq shortRangePower).trans ((Real.exp_le_exp.mpr hs).trans he)

def tiltedPower : ℝ := 1 / (2 * Real.pi * ((6 / 5) * Real.cosh shortRangePower))
def innerGain : ℝ := tiltedPower / (1 / 8 + 2 * shortRangePower)
def secondCutoffPower : ℝ := 8 * (1 + innerGain)
def improvedMagneticPower : ℝ := shortRangePower * secondCutoffPower

private lemma tiltedPower_gt : (13 / 100 : ℝ) < tiltedPower := by
  have hπ : Real.pi ≤ 63 / 20 := Real.pi_lt_d2.le.trans (by norm_num)
  have hprod := mul_le_mul hπ trialCoshBound (Real.cosh_pos _).le (by norm_num)
  unfold tiltedPower
  apply (lt_div_iff (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) (Real.cosh_pos _)))).mpr
  nlinarith only [hprod]

/-- Even after the nearest-neighbour couplings have been enhanced, the
short-range exponent exceeds the summability threshold 1/8. -/
theorem tiltedShortRangeMargin :
    (1 / 8 : ℝ) < 1 / (2 * Real.pi * ((6 / 5) * Real.cosh shortRangePower)) :=
  lt_trans (by norm_num : (1 / 8 : ℝ) < 13 / 100) tiltedPower_gt

private lemma trialPowerBounds :
    (33 / 250 : ℝ) < shortRangePower ∧ shortRangePower < (2 / 15 : ℝ) := by
  unfold shortRangePower
  have hπ : 0 < 12 * Real.pi := by linarith [Real.pi_pos]
  have hπu : Real.pi ≤ 63 / 20 := Real.pi_lt_d2.le.trans (by norm_num)
  have hπl : 157 / 50 ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_d2.le
  exact ⟨(lt_div_iff hπ).mpr (by linarith only [hπu]),
    (div_lt_iff hπ).mpr (by linarith only [hπl])⟩

private lemma innerGain_gt : (33 / 100 : ℝ) < innerGain := by
  have h := trialPowerBounds
  unfold innerGain
  apply (lt_div_iff (by linarith [h.1] : 0 < (1 / 8 : ℝ) + 2 * shortRangePower)).mpr
  linarith only [h.2, tiltedPower_gt]

theorem improvedMagneticPower_gt : (7 / 5 : ℝ) < improvedMagneticPower := by
  have h := mul_le_mul trialPowerBounds.1.le (le_of_lt (show (8 : ℝ) * (1 + 33 / 100)
      < secondCutoffPower by unfold secondCutoffPower; linarith only [innerGain_gt]))
      (by norm_num) (by linarith [trialPowerBounds.1])
  unfold improvedMagneticPower
  linarith only [h]

/-- A two-peak logarithmic difference can increase the power of a long bond
by at most a in every interpolated measure, uniformly in the peak radius. -/
theorem tiltedBondFactor {h d t a : ℝ} (hh : 1 ≤ h) (ha : 0 ≤ a) (ht : t ≤ 1)
    (hd : |d| ≤ a * Real.log (1 + h)) :
    1 + t * (Real.cosh d - 1) ≤ 2 ^ a * h ^ a := by
  have hc := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (Real.one_le_cosh d))
  have he (x : ℝ) (hx : x ≤ |d|) : Real.exp x ≤ Real.exp (a * Real.log (1 + h)) :=
    Real.exp_le_exp.mpr (hx.trans hd)
  calc
    _ ≤ Real.cosh d := by linarith
    _ ≤ Real.exp (a * Real.log (1 + h)) := by
      rw [Real.cosh_eq]
      linarith only [he d (le_abs_self _), he (-d) (neg_le_abs _)]
    _ = (1 + h) ^ a := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    _ ≤ (2 * h) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha
    _ = _ := Real.mul_rpow (by norm_num) (by linarith)

/-- Use the smaller of the endpoint separation H and the inner-scale cutoff.
The resulting plateau estimate is uniform in the outer trial radius. -/
theorem innerCutoffBound {c A H g δ ρ : ℝ} (hA : 0 ≤ A) (hH : 1 ≤ H)
    (hg : 0 < g) (hg1 : g ≤ 1) (hδ : 0 < δ)
    (htrial : ∀ r : ℝ, 1 ≤ r → r ≤ H → g * r ^ δ ≤ 1 → c ≤ A * r ^ (-ρ)) :
    c ≤ A * (H ^ (-ρ) + g ^ (ρ / δ)) := by
  let r := g ^ (-(1 / δ))
  have hr : 1 ≤ r := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1
    (neg_nonpos.mpr (one_div_nonneg.mpr hδ.le))
  have hb : g * r ^ δ = 1 := by
    dsimp [r]
    rw [← Real.rpow_mul hg.le, show -(1 / δ) * δ = -1 by field_simp,
      Real.rpow_neg_one, mul_inv_cancel₀ hg.ne']
  rcases le_total H r with hh | hh
  · have hw := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hh hδ.le) hg.le
    rw [hb] at hw
    exact (htrial H hH le_rfl hw).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hg.le _)) hA)
  · have hw := htrial r hr hh hb.le
    rw [show r ^ (-ρ) = g ^ (ρ / δ) by dsimp [r]; rw [← Real.rpow_mul hg.le]; congr 1; ring] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith : 0 ≤ H) _)) hA)

/-- Optimize the length scale R once the thermodynamic envelope for every
truncation radius R >= 1 has been established. -/
theorem weakTailBound_of_cutoff {m₂ g A D : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hcut : ∀ R : ℝ, 1 ≤ R →
      m₂ ≤ A * R ^ (-shortRangePower) * Real.exp (D * g * R ^ (1 / 8 : ℝ))) :
    m₂ ≤ A * Real.exp D * g ^ magneticPower := by
  have hR := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num : (-8 : ℝ) ≤ 0)
  have h := hcut (g ^ (-8 : ℝ)) hR
  rw [← Real.rpow_mul hg.le, ← Real.rpow_mul hg.le,
    show (-8 : ℝ) * (1 / 8) = -1 by norm_num, Real.rpow_neg_one] at h
  have hp : -8 * (-shortRangePower) = magneticPower := by
    unfold shortRangePower magneticPower
    ring
  rw [hp, mul_assoc D g g⁻¹, mul_inv_cancel₀ hg.ne', mul_one] at h
  calc
    m₂ ≤ A * g ^ magneticPower * Real.exp D := h
    _ = _ := by ring

/-- Optimize the outer radius after a second rotation in the tilted Gibbs
measure yields a long-bond cost of B*g*(1+log R) + D*g^(1+innerGain)*R^(1/8). -/
theorem improvedBound_of_cutoff {m g A B D : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcut : ∀ R : ℝ, 1 ≤ R → m ≤ A * R ^ (-shortRangePower) *
      Real.exp (B * (g * (1 + Real.log R)) + D * (g ^ (1 + innerGain) * R ^ (1 / 8 : ℝ)))) :
    m ≤ A * Real.exp (B * (1 + secondCutoffPower) + D) * g ^ improvedMagneticPower := by
  have hp : 0 ≤ secondCutoffPower := by unfold secondCutoffPower; linarith only [innerGain_gt]
  have hR := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr hp)
  have h := hcut (g ^ (-secondCutoffPower)) hR
  have hlog : g * -Real.log g ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hg)) hg.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hg.ne', mul_one] at h'
    linarith
  have hthermal : g * (1 + -secondCutoffPower * Real.log g) ≤ 1 + secondCutoffPower := by
    calc
      _ = g + secondCutoffPower * (g * -Real.log g) := by ring
      _ ≤ 1 + secondCutoffPower * 1 := add_le_add hg1 (mul_le_mul_of_nonneg_left hlog hp)
      _ = _ := by ring
  rw [← Real.rpow_mul hg.le, ← Real.rpow_mul hg.le, Real.log_rpow hg,
    show -secondCutoffPower * -shortRangePower = improvedMagneticPower by unfold improvedMagneticPower; ring,
    show -secondCutoffPower * (1 / 8) = -(1 + innerGain) by unfold secondCutoffPower; ring,
    Real.rpow_neg hg.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hg _).ne', mul_one] at h
  calc
    m ≤ _ := h
    _ ≤ A * g ^ improvedMagneticPower * Real.exp (B * (1 + secondCutoffPower) + D) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add_right (mul_le_mul_of_nonneg_left hthermal hB) D))
        (mul_nonneg hA (Real.rpow_nonneg hg.le _))
    _ = _ := by ring

theorem ratio_of_powerBound (m₂ : ℝ → ℝ) (A : ℝ) {p q : ℝ} (hqp : q < p)
    (hm : ∀ g ∈ Ioc (0 : ℝ) 1, 0 ≤ m₂ g ∧ m₂ g ≤ A * g ^ p) :
    Tendsto (fun g => m₂ g / g ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : 0 < p - q := sub_pos.mpr hqp
  have hn : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsWithin_Ioi' (by norm_num)
  apply squeeze_zero' (Filter.mem_of_superset hn fun g hg =>
    div_nonneg (hm g hg).1 (Real.rpow_nonneg hg.1.le _)) (g := fun g : ℝ => A * g ^ (p - q))
  · filter_upwards [hn] with g hg
    rw [Real.rpow_sub hg.1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm g hg).2 (Real.rpow_nonneg hg.1.le _)
  · have hc := ((continuous_const (y := A)).mul (Real.continuous_rpow_const hp.le)).continuousAt
      (x := (0 : ℝ))
    have hlim : Tendsto (fun g : ℝ => A * g ^ (p - q)) (𝓝[>] (0 : ℝ))
        (𝓝 (A * (0 : ℝ) ^ (p - q))) := hc.continuousWithinAt
    simpa only [Real.zero_rpow hp.ne', mul_zero] using hlim

/-- A superlinear upper bound forces zero right slope, even if m₂(g) > 0
at every positive g. -/
theorem zeroSlope_of_powerBound (m₂ : ℝ → ℝ) (A : ℝ)
    (hm : ∀ g ∈ Ioc (0 : ℝ) 1, 0 ≤ m₂ g ∧ m₂ g ≤ A * g ^ magneticPower) :
    Tendsto (fun g => m₂ g / g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Real.rpow_one] using ratio_of_powerBound m₂ A magneticPower_gt_one hm

#print axioms logTwistBondCost
#print axioms bareGain_le_flowEnergy
#print axioms dyadicTailBudget
#print axioms thermalDyadicBudget
#print axioms tiltedShortRangeMargin
#print axioms improvedMagneticPower_gt
#print axioms tiltedBondFactor
#print axioms innerCutoffBound
#print axioms improvedBound_of_cutoff
#print axioms weakTailBound_of_cutoff
#print axioms zeroSlope_of_powerBound

end XYTwist
