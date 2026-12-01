import XYResponse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.Data.Finset.Piecewise

/-! Imaginary contour shifts of finite products of uniform continuous
angles, expressed in turns (real period one). -/

noncomputable section
open MeasureTheory Set Complex
open scoped Interval BigOperators BoundedContinuousFunction

namespace XYContour
open XYResponse

private def horizontal (F : ℂ → ℂ) (b : ℝ) : ℂ :=
  ∫ t : ℝ, F (t + (b : ℂ) * I) ∂unitInterval

private theorem horizontal_eq (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hp : Function.Periodic F 1) (b c : ℝ) : horizontal F b = horizontal F c := by
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((b : ℂ) * I) (1 + (c : ℂ) * I) hf.differentiableOn
  have side : (fun y : ℝ => F (1 + (y : ℂ) * I)) = (fun y : ℝ => F ((y : ℂ) * I)) := by
    funext y
    simpa [add_comm] using hp ((y : ℂ) * I)
  simp [side] at rect
  have h (a : ℝ) : horizontal F a = ∫ t : ℝ in (0 : ℝ)..1, F (t + (a : ℂ) * I) := by
    rw [horizontal, XYResponse.unitInterval, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]
  rw [h, h]
  exact sub_eq_zero.mp rect

def shift {S : Type*} (b θ : S → ℝ) (i : S) : ℂ := θ i + (b i : ℂ) * I

def shiftedIntegral {S : Type*} [Fintype S] (F : (S → ℂ) → ℂ) (b : S → ℝ) : ℂ :=
  ∫ θ, F (shift b θ) ∂angleMeasure S

variable {n : ℕ}

theorem integrateAngle {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → G)
    (hf : Integrable f (angleMeasure _)) :
    (∫ θ, f θ ∂angleMeasure _) =
      ∫ y : Fin n → ℝ, (∫ t : ℝ, f (i.insertNth t y) ∂unitInterval) ∂angleMeasure _ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e.symm (unitInterval.prod (angleMeasure (Fin n)))
      (angleMeasure (Fin (n + 1))) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitInterval) i).symm
  calc
    _ = ∫ p, f (e.symm p) ∂unitInterval.prod (angleMeasure (Fin n)) :=
      (he.integral_comp' f).symm
    _ = _ := integral_prod_symm _ ((he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf)

private theorem shift_insert (i : Fin (n + 1)) (b : Fin (n + 1) → ℝ)
    (t : ℝ) (y : Fin n → ℝ) :
    shift b (i.insertNth t y) =
      i.insertNth ((t : ℂ) + (b i : ℂ) * I) (shift (fun j => b (i.succAbove j)) y) := by
  apply Fin.eq_insertNth_iff.mpr
  constructor
  · simp [shift]
  · funext j
    simp [shift, Fin.removeNth]

private theorem shift_one (F : (Fin (n + 1) → ℂ) → ℂ)
    (ha : ∀ (i : Fin (n + 1)) (y : Fin n → ℂ), Differentiable ℂ (fun z => F (i.insertNth z y)))
    (hp : ∀ (i : Fin (n + 1)) (y : Fin n → ℂ), Function.Periodic (fun z => F (i.insertNth z y)) 1)
    (hi : ∀ b, Integrable (fun θ => F (shift b θ)) (angleMeasure _))
    (i : Fin (n + 1)) (b c : Fin (n + 1) → ℝ) (hbc : ∀ j, j ≠ i → b j = c j) :
    shiftedIntegral F b = shiftedIntegral F c := by
  unfold shiftedIntegral
  rw [integrateAngle i _ (hi b), integrateAngle i _ (hi c)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hrest : (fun j => b (i.succAbove j)) = (fun j => c (i.succAbove j)) :=
    funext fun j => hbc _ (Fin.succAbove_ne _ _)
  simp_rw [shift_insert, hrest]
  exact horizontal_eq _ (ha _ _) (hp _ _) _ _

/-- Shifting all contours preserves the integral. Hypotheses cover entire
coordinate slices, period one, and integrability on each translated surface. -/
theorem productShift (F : (Fin (n + 1) → ℂ) → ℂ)
    (ha : ∀ (i : Fin (n + 1)) (y : Fin n → ℂ), Differentiable ℂ (fun z => F (i.insertNth z y)))
    (hp : ∀ (i : Fin (n + 1)) (y : Fin n → ℂ), Function.Periodic (fun z => F (i.insertNth z y)) 1)
    (hi : ∀ b, Integrable (fun θ => F (shift b θ)) (angleMeasure _))
    (b c : Fin (n + 1) → ℝ) : shiftedIntegral F b = shiftedIntegral F c := by
  classical
  have aux (s : Finset (Fin (n + 1))) : shiftedIntegral F (s.piecewise b c) = shiftedIntegral F c := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ hs =>
      refine (shift_one F ha hp hi i _ _ ?_).trans hs
      intro j hji
      by_cases hj : j ∈ s <;> simp [Finset.piecewise, hji, hj]
  simpa using aux Finset.univ

#print axioms productShift

section Rotator

abbrev Sites (n : ℕ) := Fin (n + 1)

private def cosTurn (z : ℂ) := Complex.cos (2 * Real.pi * z)
private def expTurn (z : ℂ) := Complex.exp ((2 * Real.pi * z) * I)

private lemma cosTurn_period : Function.Periodic cosTurn 1 := by
  intro z
  simpa [cosTurn, mul_add] using Complex.cos_add_two_pi (2 * Real.pi * z)

private lemma expTurn_period : Function.Periodic expTurn 1 := by
  intro z
  simpa [expTurn, mul_add, add_mul] using Complex.exp_periodic (2 * Real.pi * z * I)

private lemma period_difference {F : ℂ → ℂ} (hf : Function.Periodic F 1) (i a b : Sites n)
    (y : Fin n → ℂ) : Function.Periodic
      (fun z : ℂ => F (i.insertNth (α := fun _ => ℂ) z y a -
        i.insertNth (α := fun _ => ℂ) z y b)) 1 := by
  intro z
  have step : ∀ j : Sites n, i.insertNth (α := fun _ => ℂ) (z + 1) y j =
      i.insertNth (α := fun _ => ℂ) z y j + (if j = i then 1 else 0) := by
    rw [Fin.forall_iff_succAbove i]
    exact ⟨by simp, fun j => by simp [Fin.succAbove_ne]⟩
  simp only [step]
  by_cases ha : a = i <;> by_cases hb : b = i
  · simp [ha, hb]
  · simpa [ha, hb, add_sub_right_comm] using hf (i.insertNth (α := fun _ => ℂ) z y a - i.insertNth (α := fun _ => ℂ) z y b)
  · simpa [ha, hb, sub_add_eq_sub_sub] using hf.sub_eq (i.insertNth (α := fun _ => ℂ) z y a - i.insertNth (α := fun _ => ℂ) z y b)
  · simp [ha, hb]

private lemma insert_entire (i : Sites n) (y : Fin n → ℂ) :
    Differentiable ℂ (fun z : ℂ => i.insertNth (α := fun _ => ℂ) z y) := by
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove i]
  exact ⟨by simp,
    fun j => by simp [differentiable_const]⟩

lemma continuous_integrable_angles {S G : Type*} [Fintype S] [NormedAddCommGroup G]
    {f : (S → ℝ) → G} (hf : Continuous f) : Integrable f (angleMeasure S) := by
  let cube := Set.univ.pi fun _ : S => Icc (0 : ℝ) 1
  have hc : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨c, hbound⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const (μ := angleMeasure S) c).mono' hf.aestronglyMeasurable
  have h1 : ∀ᵐ t : ℝ ∂XYResponse.unitInterval, t ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hcube : ∀ᵐ θ ∂angleMeasure S, ∀ i : S, θ i ∈ Icc (0 : ℝ) 1 :=
    Filter.eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : S => XYResponse.unitInterval) (i := i)).eventually h1
  exact hcube.mono fun θ hθ => hbound θ (fun i _ => hθ i)

variable {E : Type*} [Fintype E]

/-- e^(i(theta_i-theta_j)) times the unnormalized compact XY density.
The complex argument at each site is measured in turns. -/
def chargedWeight (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n)
    (z : Sites n → ℂ) : ℂ :=
  expTurn (z i - z j) * Complex.exp (∑ e, (J e : ℂ) * cosTurn (z (ends e).1 - z (ends e).2))

private lemma charged_entire (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n) :
    Differentiable ℂ (chargedWeight ends J i j) := by
  unfold chargedWeight expTurn cosTurn
  apply Differentiable.mul
  · apply Differentiable.cexp
    fun_prop
  · apply Differentiable.cexp
    apply Differentiable.sum
    intro e _
    apply Differentiable.const_mul
    apply Differentiable.ccos
    fun_prop

private lemma continuous_shift (b : Sites n → ℝ) : Continuous (shift b) := by
  exact continuous_pi fun i => ((Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const)

private lemma charged_periodic (ends : E → Sites n × Sites n) (J : E → ℝ) (i j k : Sites n)
    (y : Fin n → ℂ) : Function.Periodic (fun z : ℂ => chargedWeight ends J i j (k.insertNth z y)) 1 := by
  intro z
  unfold chargedWeight
  refine congrArg₂ (· * ·) (period_difference expTurn_period k i j y z) (congrArg Complex.exp ?_)
  exact Finset.sum_congr rfl fun e _ => congrArg (fun c : ℂ => (J e : ℂ) * c)
    (period_difference cosTurn_period k (ends e).1 (ends e).2 y z)

theorem compactXYShift (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n)
    (b c : Sites n → ℝ) :
    shiftedIntegral (chargedWeight ends J i j) b = shiftedIntegral (chargedWeight ends J i j) c := by
  apply productShift
  · intro k y
    exact (charged_entire ends J i j).comp (insert_entire k y)
  · exact charged_periodic ends J i j
  · intro a
    exact continuous_integrable_angles ((charged_entire ends J i j).continuous.comp (continuous_shift a))

def radians {S : Type*} (b : S → ℝ) (i j : S) : ℝ := 2 * Real.pi * (b i - b j)

private lemma shift_argument (θ b : Sites n → ℝ) (i j : Sites n) :
    (2 : ℂ) * Real.pi * (shift b θ i - shift b θ j) =
      (radians θ i j : ℂ) + (radians b i j : ℂ) * I := by
  simp [shift, radians]
  ring

private lemma norm_charge (θ b : Sites n → ℝ) (i j : Sites n) :
    ‖expTurn (shift b θ i - shift b θ j)‖ = Real.exp (-radians b i j) := by
  rw [expTurn, shift_argument, Complex.norm_eq_abs, Complex.abs_exp]
  simp [Complex.mul_re, Complex.mul_im]

private lemma re_bond (θ b : Sites n → ℝ) (i j : Sites n) :
    (cosTurn (shift b θ i - shift b θ j)).re =
      Real.cos (radians θ i j) * Real.cosh (radians b i j) := by
  rw [cosTurn, shift_argument, Complex.cos_add_mul_I]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re]

private lemma norm_shiftedWeight (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n)
    (b θ : Sites n → ℝ) : ‖chargedWeight ends J i j (shift b θ)‖ = Real.exp (-radians b i j) *
    Real.exp (∑ e, (J e * Real.cosh (radians b (ends e).1 (ends e).2)) *
      Real.cos (radians θ (ends e).1 (ends e).2)) := by
  rw [chargedWeight, norm_mul, norm_charge, Complex.norm_eq_abs, Complex.abs_exp, Complex.re_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  simp [Complex.mul_re, re_bond]
  ring

/-- A finite graph inequality retaining the partition function of the
inhomogeneous ferromagnet generated by the shift. -/
theorem chargedNumeratorBound (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n)
    (b : Sites n → ℝ) :
    ‖shiftedIntegral (chargedWeight ends J i j) 0‖ ≤
      Real.exp (-radians b i j) *
        ∫ θ, Real.exp (∑ e, (J e * Real.cosh (radians b (ends e).1 (ends e).2)) *
          Real.cos (radians θ (ends e).1 (ends e).2)) ∂angleMeasure (Sites n) := by
  rw [compactXYShift ends J i j 0 b, shiftedIntegral, ← integral_mul_left]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Filter.Eventually.of_forall (norm_shiftedWeight ends J i j b)))

#print axioms chargedNumeratorBound

theorem bondSum_eval (ends : E → Sites n × Sites n) (J : E → ℝ) (θ : Sites n → ℝ) :
    bondSum ends J θ = ∑ e, J e * Real.cos (radians θ (ends e).1 (ends e).2) := by
  simp only [bondSum, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    smul_eq_mul]
  rfl

def partition (ends : E → Sites n × Sites n) (J : E → ℝ) : ℝ :=
  moment (angleMeasure (Sites n)) (bondSum ends J) 0 1 0

theorem partition_formula (ends : E → Sites n × Sites n) (J : E → ℝ) :
    partition ends J = ∫ θ, Real.exp (bondSum ends J θ) ∂angleMeasure (Sites n) := by
  change (∫ θ, (1 : ℝ) * Real.exp (bondSum ends J θ + 0 * _) ∂angleMeasure (Sites n)) = _
  simp

def amplified (ends : E → Sites n × Sites n) (J : E → ℝ) (b : Sites n → ℝ) (e : E) : ℝ :=
  J e * Real.cosh (radians b (ends e).1 (ends e).2)

private lemma weight_zero_re (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n)
    (θ : Sites n → ℝ) : Real.cos (radians θ i j) * Real.exp (bondSum ends J θ) =
      (chargedWeight ends J i j (shift 0 θ)).re := by
  have arg (k l : Sites n) : (2 : ℂ) * Real.pi * (shift (0 : Sites n → ℝ) θ k - shift 0 θ l) =
      (radians θ k l : ℂ) := by rw [shift_argument]; simp [radians]
  have henergy : (∑ e, (J e : ℂ) * cosTurn (shift (0 : Sites n → ℝ) θ (ends e).1 -
        shift 0 θ (ends e).2)) = (bondSum ends J θ : ℂ) := by
    rw [bondSum_eval]
    push_cast
    simp only [cosTurn, arg, Complex.ofReal_cos]
  change _ = (chargedWeight ends J i j (shift 0 θ)).re
  rw [chargedWeight, henergy, ← Complex.ofReal_exp, expTurn, arg]
  simp [Complex.mul_re, Complex.exp_re, Complex.mul_im]

private lemma real_numerator (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n) :
    moment (angleMeasure (Sites n)) (bondSum ends J) 0 (bond i j) 0 =
      (shiftedIntegral (chargedWeight ends J i j) 0).re := by
  have hi : Integrable (fun θ => chargedWeight ends J i j (shift 0 θ)) (angleMeasure (Sites n)) :=
    continuous_integrable_angles ((charged_entire ends J i j).continuous.comp (continuous_shift 0))
  change (∫ θ, Real.cos (radians θ i j) * Real.exp (bondSum ends J θ + 0 * _)
    ∂angleMeasure (Sites n)) = RCLike.re (∫ θ, chargedWeight ends J i j (shift 0 θ) ∂angleMeasure _)
  rw [← integral_re hi]
  simp only [zero_mul, add_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall (weight_zero_re ends J i j))

/-- Exact finite-volume two-point bound for the compact model. The shift b
is in turns, so the angle difference appearing in the gain is 2π(b_i-b_j). -/
theorem finiteXYTwistBound (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n)
    (b : Sites n → ℝ) :
    |expectation (angleMeasure (Sites n)) (bondSum ends J) 0 (bond i j) 0| ≤
      (Real.exp (-radians b i j) * partition ends (amplified ends J b)) / partition ends J := by
  have hz : 0 < partition ends J := partition_pos _ _ _ _
  change |moment _ (bondSum ends J) 0 (bond i j) 0 / partition ends J| ≤ _
  rw [abs_div, abs_of_pos hz]
  apply div_le_div_of_nonneg_right _ hz.le
  rw [real_numerator]
  apply (Complex.abs_re_le_abs _).trans
  simpa only [partition_formula, bondSum_eval, amplified] using chargedNumeratorBound ends J i j b

/-- Bare McBryan–Spencer bound, with nonnegative couplings and arbitrary real shifts. -/
theorem finiteXYBareBound (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (i j : Sites n) (b : Sites n → ℝ) :
    |expectation (angleMeasure (Sites n)) (bondSum ends J) 0 (bond i j) 0| ≤
      Real.exp (-radians b i j + ∑ e, J e * (Real.cosh (radians b (ends e).1 (ends e).2) - 1)) := by
  let D := ∑ e, J e * (Real.cosh (radians b (ends e).1 (ends e).2) - 1)
  have hpoint (θ : Sites n → ℝ) : bondSum ends (amplified ends J b) θ ≤ D + bondSum ends J θ := by
    simp only [D, bondSum_eval, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hcoef := mul_nonneg (hJ e) (sub_nonneg.mpr (Real.one_le_cosh (radians b (ends e).1 (ends e).2)))
    have h := mul_le_mul_of_nonneg_right (Real.cos_le_one (radians θ (ends e).1 (ends e).2)) hcoef
    unfold amplified
    linarith only [h]
  have hZ : partition ends (amplified ends J b) ≤ Real.exp D * partition ends J := by
    rw [partition_formula, partition_formula, ← integral_mul_left]
    apply integral_mono (continuous_integrable_angles (Real.continuous_exp.comp (bondSum _ _).continuous))
      (continuous_integrable_angles (continuous_const.mul (Real.continuous_exp.comp (bondSum _ _).continuous)))
    intro θ
    change Real.exp (bondSum ends (amplified ends J b) θ) ≤ Real.exp D * Real.exp (bondSum ends J θ)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hpoint θ)
  have hz : 0 < partition ends J := partition_pos _ _ _ _
  apply (finiteXYTwistBound ends J i j b).trans
  apply (div_le_iff₀ hz).mpr
  rw [Real.exp_add]
  calc
    _ ≤ Real.exp (-radians b i j) * (Real.exp D * partition ends J) :=
      mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
    _ = _ := by ring

#print axioms finiteXYTwistBound
#print axioms finiteXYBareBound

def twistCost (ends : E → Sites n × Sites n) (b : Sites n → ℝ) (e : E) : ℝ :=
  Real.cosh (radians b (ends e).1 (ends e).2) - 1

omit [Fintype E] in
theorem twistCost_nonneg (ends : E → Sites n × Sites n) (b : Sites n → ℝ) (e : E) :
    0 ≤ twistCost ends b e := sub_nonneg.mpr (Real.one_le_cosh _)

theorem moment_interpolate (ends : E → Sites n × Sites n) (J d : E → ℝ)
    (A : (Sites n → ℝ) →ᵇ ℝ) (t : ℝ) :
    moment (angleMeasure _) (bondSum ends J) (bondSum ends d) A t =
      moment (angleMeasure _) (bondSum ends (fun e => J e + t * d e)) 0 A 0 := by
  change (∫ θ, A θ * Real.exp (bondSum ends J θ + t * bondSum ends d θ) ∂angleMeasure _) = _
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θ
  change _ = A θ * Real.exp (bondSum ends (fun e => J e + t * d e) θ + 0 * _)
  simp [bondSum_eval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

def corr (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n) : ℝ :=
  expectation (angleMeasure _) (bondSum ends J) 0 (bond i j) 0

theorem corr_le_one (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n) :
    corr ends J i j ≤ 1 := expectation_le_one _ _ _ _ _ (fun _ => Real.cos_le_one _)

theorem abs_corr_le_one (ends : E → Sites n × Sites n) (J : E → ℝ) (i j : Sites n) :
    |corr ends J i j| ≤ 1 := by
  apply abs_le.mpr
  refine ⟨?_, corr_le_one ..⟩
  have h := expectation_le_one (angleMeasure (Sites n)) (bondSum ends J) 0
    ((-1 : ℝ) • bond i j) 0 (fun θ => by
      change (-1 : ℝ) * Real.cos (radians θ i j) ≤ 1
      linarith only [Real.neg_one_le_cos (radians θ i j)])
  rw [expectation_smul] at h
  unfold corr
  linarith

/-- Use correlations of the actual interpolated finite XY measures to pay
for the rotation. All estimates in hC are pointwise, before the edge sum. -/
theorem finiteXYThermalBound (ends : E → Sites n × Sites n) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (i j : Sites n) (b : Sites n → ℝ) (q : E → ℝ)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e,
      corr ends (fun f => J f * (1 + t * twistCost ends b f)) (ends e).1 (ends e).2 ≤ q e) :
    |corr ends J i j| ≤ Real.exp (-radians b i j + ∑ e, J e * twistCost ends b e * q e) := by
  let d : E → ℝ := fun e => J e * twistCost ends b e
  have hd e : 0 ≤ d e := mul_nonneg (hJ _) (twistCost_nonneg ..)
  have hpath (t : ℝ) : (fun e => J e + t * d e) =
      (fun e => J e * (1 + t * twistCost ends b e)) := by
    funext e
    dsimp [d]
    ring
  have hc (t) (ht : t ∈ Ioo (0 : ℝ) 1) (e) :
      expectation (angleMeasure _) (bondSum ends J) (bondSum ends d) (bond (ends e).1 (ends e).2) t ≤ q e := by
    unfold expectation
    simp only [moment_interpolate ends J d, hpath]
    exact hC t ht e
  have h := logGain_of_bondBounds ends J d q hd hc
  rw [moment_interpolate ends J d 1 1, moment_interpolate ends J d 1 0] at h
  have h1 : (fun e => J e + 1 * d e) = amplified ends J b := by
    funext e
    simp [d, twistCost, amplified, mul_sub]
  have h0 : (fun e => J e + 0 * d e) = J := by simp
  rw [h1, h0] at h
  change Real.log (partition ends (amplified ends J b)) - Real.log (partition ends J) ≤ _ at h
  have hz : 0 < partition ends J := partition_pos _ _ _ _
  have hz' : 0 < partition ends (amplified ends J b) := partition_pos _ _ _ _
  rw [← Real.log_div hz'.ne' hz.ne'] at h
  have hratio := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos hz' hz)] at hratio
  apply (finiteXYTwistBound ends J i j b).trans
  rw [mul_div_assoc, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le

#print axioms finiteXYThermalBound

private lemma norm_shiftedCos (b θ : Sites n → ℝ) (u v : Sites n) :
    ‖cosTurn (shift b θ u - shift b θ v)‖ ≤ Real.exp |radians b u v| := by
  have hid (z w : ℂ) : cosTurn (z-w) = (expTurn (z-w) + expTurn (w-z)) / 2 := by
    simp only [cosTurn, expTurn, Complex.cos]
    rw [show -(2 * (Real.pi : ℂ) * (z-w)) = 2 * Real.pi * (w-z) by ring]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by
    change Complex.abs ((2 : ℝ) : ℂ) = 2
    rw [Complex.abs_ofReal]
    norm_num
  rw [hid, norm_div, htwo]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (norm_add_le ..).trans
  rw [norm_charge, norm_charge, show -radians b v u = radians b u v by unfold radians; ring]
  linarith only [Real.exp_le_exp.mpr (neg_le_abs (radians b u v)),
    Real.exp_le_exp.mpr (le_abs_self (radians b u v))]

/-- A second cosine costs at most the exponential of the shift across its
own endpoints. No factor depending on the volume or a four-point estimate is assumed. -/
theorem finiteXYFourPointBound (ends : E → Sites n × Sites n) (J : E → ℝ)
    (i j u v : Sites n) (b : Sites n → ℝ) :
    |expectation (angleMeasure _) (bondSum ends J) 0 (bond i j * bond u v) 0| ≤
      Real.exp |radians b u v| * ((Real.exp (-radians b i j) *
        partition ends (amplified ends J b)) / partition ends J) := by
  let f := fun z : Sites n → ℂ => chargedWeight ends J i j z * cosTurn (z u - z v)
  have hcos : Differentiable ℂ (fun z : Sites n → ℂ => cosTurn (z u-z v)) := by
    unfold cosTurn
    apply Differentiable.ccos
    fun_prop
  have hf : Differentiable ℂ f := (charged_entire ends J i j).mul hcos
  have hi (a : Sites n → ℝ) : Integrable (fun θ => f (shift a θ)) (angleMeasure _) :=
    continuous_integrable_angles (hf.continuous.comp (continuous_shift _))
  have hshift := productShift f (fun k y => hf.comp (insert_entire k y))
    (fun k y z => congrArg₂ (· * ·) (charged_periodic ends J i j k y z)
      (period_difference cosTurn_period k u v y z)) hi 0 b
  have hre : moment (angleMeasure _) (bondSum ends J) 0 (bond i j * bond u v) 0 =
      (shiftedIntegral f 0).re := by
    change (∫ θ, (Real.cos (radians θ i j) * Real.cos (radians θ u v)) *
      Real.exp (bondSum ends J θ + 0 * _) ∂angleMeasure _) =
      RCLike.re (∫ θ, f (shift 0 θ) ∂angleMeasure _)
    rw [← integral_re (hi 0)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have hz : cosTurn (shift (0 : Sites n → ℝ) θ u - shift 0 θ v) =
        (Real.cos (radians θ u v) : ℂ) := by
      rw [cosTurn, shift_argument]
      simp [radians]
    change _ = (chargedWeight ends J i j (shift 0 θ) *
      cosTurn (shift (0 : Sites n → ℝ) θ u - shift 0 θ v)).re
    rw [hz, Complex.mul_re, ← weight_zero_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
    ring
  have hn : ‖shiftedIntegral f b‖ ≤
      (Real.exp |radians b u v| * Real.exp (-radians b i j)) * partition ends (amplified ends J b) := by
    rw [shiftedIntegral, partition_formula, ← integral_mul_left]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (hi b).norm (continuous_integrable_angles
      (continuous_const.mul (Real.continuous_exp.comp (bondSum _ _).continuous)))
    intro θ
    dsimp only [f]
    simp only [norm_mul, norm_shiftedWeight, Function.comp_apply, bondSum_eval]
    have h := mul_le_mul_of_nonneg_left (norm_shiftedCos b θ u v)
      (mul_nonneg (Real.exp_pos (-radians b i j)).le (Real.exp_pos
        (∑ e, amplified ends J b e * Real.cos (radians θ (ends e).1 (ends e).2))).le)
    exact h.trans_eq (by unfold amplified; ring)
  have hz : 0 < partition ends J := partition_pos _ _ _ _
  change |moment _ _ _ _ _ / partition ends J| ≤ _
  rw [abs_div, abs_of_pos hz, hre, ← mul_div_assoc, hshift]
  apply div_le_div_of_nonneg_right _ hz.le
  exact (Complex.abs_re_le_abs _).trans (hn.trans_eq (by ring))

theorem finiteXYBondCovBound (ends : E → Sites n × Sites n) (J : E → ℝ)
    (i j u v : Sites n) (b : Sites n → ℝ) :
    |expectation (angleMeasure _) (bondSum ends J) 0 (bond i j * bond u v) 0 -
      corr ends J i j * corr ends J u v| ≤ (Real.exp |radians b u v| + 1) *
      ((Real.exp (-radians b i j) * partition ends (amplified ends J b)) / partition ends J) := by
  apply (abs_sub _ _).trans
  rw [abs_mul, add_mul, one_mul]
  apply add_le_add (finiteXYFourPointBound ..)
  exact (mul_le_mul_of_nonneg_left (abs_corr_le_one ends J u v) (abs_nonneg _)).trans
    (by rw [mul_one]; exact finiteXYTwistBound ends J i j b)

#print axioms finiteXYFourPointBound
#print axioms finiteXYBondCovBound

end Rotator

end XYContour
