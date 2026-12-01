import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact differentiation of a finite-volume compact XY Gibbs integral.
The reference spins below are independent, uniform continuous angles.
The mean-value bound explicitly assumes a response bound along the whole
coupling interval. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology BoundedContinuousFunction

namespace XYResponse

section Gibbs

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

private def integrand (H V A : Ω →ᵇ ℝ) (t : ℝ) (x : Ω) : ℝ :=
  A x * Real.exp (H x + t * V x)

def moment (H V A : Ω →ᵇ ℝ) (t : ℝ) : ℝ := ∫ x, integrand H V A t x ∂μ

def expectation (H V A : Ω →ᵇ ℝ) (t : ℝ) : ℝ :=
  moment μ H V A t / moment μ H V 1 t

def covariance (H V A : Ω →ᵇ ℝ) (t : ℝ) : ℝ :=
  expectation μ H V (A * V) t - expectation μ H V A t * expectation μ H V V t

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma integrand_continuous (H V A : Ω →ᵇ ℝ) (t : ℝ) :
    Continuous (integrand H V A t) :=
  A.continuous.mul (Real.continuous_exp.comp
    (H.continuous.add (continuous_const.mul V.continuous)))

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma integrand_bound (H V A : Ω →ᵇ ℝ) (x : Ω) {t b : ℝ} (ht : |t| ≤ b) :
    ‖integrand H V A t x‖ ≤ ‖A‖ * Real.exp (‖H‖ + b * ‖V‖) := by
  have hH : H x ≤ ‖H‖ := (le_abs_self _).trans (H.norm_coe_le_norm x)
  have hV : t * V x ≤ b * ‖V‖ := calc
    t * V x ≤ |t * V x| := le_abs_self _
    _ = |t| * |V x| := abs_mul _ _
    _ ≤ b * ‖V‖ := mul_le_mul ht (V.norm_coe_le_norm x) (abs_nonneg _)
      ((abs_nonneg _).trans ht)
  unfold integrand
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (A.norm_coe_le_norm x) (Real.exp_le_exp.mpr (add_le_add hH hV))
    (Real.exp_pos _).le (norm_nonneg _)

private lemma integrand_integrable (H V A : Ω →ᵇ ℝ) (t : ℝ) :
    Integrable (integrand H V A t) μ :=
  (integrable_const (μ := μ) (‖A‖ * Real.exp (‖H‖ + |t| * ‖V‖))).mono'
    (integrand_continuous H V A t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => integrand_bound H V A x (le_refl |t|))

theorem momentHasDerivAt (H V A : Ω →ᵇ ℝ) (t : ℝ) :
    HasDerivAt (moment μ H V A) (moment μ H V (A * V) t) t := by
  let bound := ‖A * V‖ * Real.exp (‖H‖ + (|t| + 1) * ‖V‖)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand H V A) (F' := integrand H V (A * V)) (bound := fun _ => bound)
    (μ := μ) (by norm_num : (0 : ℝ) < 1)
    (Filter.Eventually.of_forall fun s => (integrand_continuous H V A s).aestronglyMeasurable)
    (integrand_integrable μ H V A t) (integrand_continuous H V (A * V) t).aestronglyMeasurable
    ?_ (integrable_const bound) ?_).2
  · apply Filter.Eventually.of_forall
    intro x s hs
    apply integrand_bound
    rw [Metric.mem_ball, Real.dist_eq] at hs
    calc
      |s| = |(s - t) + t| := by rw [sub_add_cancel]
      _ ≤ |s - t| + |t| := abs_add _ _
      _ ≤ |t| + 1 := by linarith
  · apply Filter.Eventually.of_forall
    intro x s _
    have h := (((hasDerivAt_const s (H x)).add
      ((hasDerivAt_id s).mul_const (V x))).exp).const_mul (A x)
    convert h using 1
    simp [integrand, BoundedContinuousFunction.mul_apply]
    ring

variable [NeZero μ]

theorem partition_pos (H V : Ω →ᵇ ℝ) (t : ℝ) : 0 < moment μ H V 1 t := by
  have hi := integrand_integrable μ H V (1 : Ω →ᵇ ℝ) t
  change Integrable (fun x => (1 : ℝ) * Real.exp (H x + t * V x)) μ at hi
  change 0 < ∫ x, (1 : ℝ) * Real.exp (H x + t * V x) ∂μ
  simp only [one_mul] at hi ⊢
  exact integral_exp_pos hi

omit [NeZero μ] in
theorem expectation_sum {ι : Type*} (s : Finset ι) (A : ι → Ω →ᵇ ℝ)
    (H V : Ω →ᵇ ℝ) (t : ℝ) :
    expectation μ H V (∑ i ∈ s, A i) t = ∑ i ∈ s, expectation μ H V (A i) t := by
  have hm : moment μ H V (∑ i ∈ s, A i) t = ∑ i ∈ s, moment μ H V (A i) t := calc
    _ = ∫ x, ∑ i ∈ s, integrand H V (A i) t x ∂μ := by
      simp only [moment, integrand, BoundedContinuousFunction.sum_apply, Finset.sum_mul]
    _ = _ := integral_finset_sum s (fun i _ => integrand_integrable μ H V (A i) t)
  simp only [expectation, hm, Finset.sum_div]

omit [NeZero μ] [IsFiniteMeasure μ] [OpensMeasurableSpace Ω] in
theorem expectation_smul (c : ℝ) (H V A : Ω →ᵇ ℝ) (t : ℝ) :
    expectation μ H V (c • A) t = c * expectation μ H V A t := by
  simp only [expectation, moment, integrand, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    mul_assoc, integral_mul_left, mul_div_assoc]

theorem expectation_le_one (H V A : Ω →ᵇ ℝ) (t : ℝ) (hA : ∀ x, A x ≤ 1) :
    expectation μ H V A t ≤ 1 := by
  apply (div_le_one (partition_pos μ H V t)).mpr
  apply integral_mono (integrand_integrable μ H V A t) (integrand_integrable μ H V 1 t)
  intro x
  exact mul_le_mul_of_nonneg_right (hA x) (Real.exp_pos _).le

theorem expectation_nonneg (H V A : Ω →ᵇ ℝ) (t : ℝ) (hA : ∀ x, 0 ≤ A x) :
    0 ≤ expectation μ H V A t :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (hA x) (Real.exp_pos _).le)
    (partition_pos μ H V t).le

theorem logPartitionHasDerivAt (H V : Ω →ᵇ ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (moment μ H V 1 s)) (expectation μ H V V t) t := by
  simpa [expectation] using ((momentHasDerivAt μ H V 1 t).log (partition_pos μ H V t).ne')

theorem logPartitionGain_le (H V : Ω →ᵇ ℝ) {b : ℝ}
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, expectation μ H V V t ≤ b) :
    Real.log (moment μ H V 1 1) - Real.log (moment μ H V 1 0) ≤ b := by
  have hd := logPartitionHasDerivAt μ H V
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun s => Real.log (moment μ H V 1 s))
    (expectation μ H V V) (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  simpa only [h, sub_zero, div_one] using hb t ht

theorem expectationHasDerivAt (H V A : Ω →ᵇ ℝ) (t : ℝ) :
    HasDerivAt (expectation μ H V A) (covariance μ H V A t) t := by
  have hz := (partition_pos μ H V t).ne'
  have h := (momentHasDerivAt μ H V A t).div (momentHasDerivAt μ H V 1 t) hz
  convert h using 1
  simp only [covariance, expectation, one_mul]
  field_simp
  ring

theorem logExpectationHasDerivAt (H V A : Ω →ᵇ ℝ) (t : ℝ)
    (hne : expectation μ H V A t ≠ 0) :
    HasDerivAt (fun s => Real.log (expectation μ H V A s))
      (covariance μ H V A t / expectation μ H V A t) t :=
  (expectationHasDerivAt μ H V A t).log hne

/-- Control of a thermal observable at positive coupling from a bound on
its covariance with the perturbation on the intervening interval. -/
theorem expectation_le_of_covariance (H V A : Ω →ᵇ ℝ) {g b : ℝ} (hg : 0 ≤ g)
    (hb : ∀ t ∈ Ioo 0 g, covariance μ H V A t ≤ b) :
    expectation μ H V A g ≤ expectation μ H V A 0 + b * g := by
  rcases hg.eq_or_lt with heq | hg'
  · simp [← heq]
  have hd := expectationHasDerivAt μ H V A
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (expectation μ H V A)
    (covariance μ H V A) hg' (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => hd t)
  have hle := hb t ht
  rw [h, sub_zero, div_le_iff₀ hg'] at hle
  linarith

/-- Exact finite-coupling consequence of a uniform logarithmic-response bound. -/
theorem expectation_le_of_response (H V A : Ω →ᵇ ℝ) {g b : ℝ} (hg : 0 ≤ g)
    (hpos : ∀ t ∈ Icc 0 g, 0 < expectation μ H V A t)
    (hresp : ∀ t ∈ Ioo 0 g, covariance μ H V A t / expectation μ H V A t ≤ b) :
    expectation μ H V A g ≤ expectation μ H V A 0 * Real.exp (b * g) := by
  rcases hg.eq_or_lt with heq | hg'
  · simp [← heq]
  let f := fun t => Real.log (expectation μ H V A t)
  let d := fun t => covariance μ H V A t / expectation μ H V A t
  have hd (t) (ht : t ∈ Icc 0 g) : HasDerivAt f (d t) t :=
    logExpectationHasDerivAt μ H V A t (hpos _ ht).ne'
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f d hg'
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  have hle := hresp t ht
  change d t ≤ b at hle
  rw [h, sub_zero, div_le_iff₀ hg'] at hle
  have hlog : f g ≤ f 0 + b * g := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  simpa only [f, Real.exp_add, Real.exp_log (hpos g ⟨hg, le_rfl⟩),
    Real.exp_log (hpos 0 ⟨le_rfl, hg⟩)] using hexp

end Gibbs

section Angles

variable {S E : Type*} [Fintype S] [Fintype E]

def unitInterval : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitInterval :=
  ⟨by simp [unitInterval, Real.volume_Icc]⟩

def angleMeasure (S : Type*) [Fintype S] : Measure (S → ℝ) :=
  Measure.pi fun _ : S => unitInterval

instance : IsProbabilityMeasure (angleMeasure S) := by unfold angleMeasure; infer_instance

def bond (i j : S) : (S → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun θ => Real.cos (2 * Real.pi * (θ i - θ j)))
    (Real.continuous_cos.comp (continuous_const.mul ((continuous_apply i).sub (continuous_apply j))))
    1 (fun _ => Real.abs_cos_le_one _)

/-- Each edge is supplied once. The base and perturbation can have different weights. -/
def bondSum (ends : E → S × S) (w : E → ℝ) : (S → ℝ) →ᵇ ℝ :=
  ∑ e, w e • bond (ends e).1 (ends e).2

theorem compactXYResponse (ends : E → S × S) (J w : E → ℝ) (i j : S) (g : ℝ) :
    HasDerivAt (expectation (angleMeasure S) (bondSum ends J) (bondSum ends w) (bond i j))
      (covariance (angleMeasure S) (bondSum ends J) (bondSum ends w) (bond i j) g) g :=
  expectationHasDerivAt _ _ _ _ _

/-- Per-edge upper bounds on the actual correlations throughout the
interpolation control the logarithmic cost of changing the couplings. -/
theorem logGain_of_bondBounds (ends : E → S × S) (J d q : E → ℝ) (hd : ∀ e, 0 ≤ d e)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e,
      expectation (angleMeasure S) (bondSum ends J) (bondSum ends d)
        (bond (ends e).1 (ends e).2) t ≤ q e) :
    Real.log (moment (angleMeasure S) (bondSum ends J) (bondSum ends d) 1 1) -
      Real.log (moment (angleMeasure S) (bondSum ends J) (bondSum ends d) 1 0) ≤ ∑ e, d e * q e := by
  apply logPartitionGain_le
  intro t ht
  let H := bondSum ends J
  let V := bondSum ends d
  change expectation _ H V (∑ e, d e • bond (ends e).1 (ends e).2) t ≤ _
  simp only [expectation_sum, expectation_smul]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hC t ht e) (hd e)

end Angles

#print axioms compactXYResponse
#print axioms logPartitionHasDerivAt
#print axioms logGain_of_bondBounds
#print axioms expectation_le_of_response
#print axioms expectation_le_of_covariance

end XYResponse
