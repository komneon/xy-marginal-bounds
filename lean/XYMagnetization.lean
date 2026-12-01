import XYResponse
import XYTwist
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-! Squared vector magnetization on periodic square lattices and its weak-coupling
limit, conditional on the finite two-point trial-field estimate. -/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction

namespace XYMagnetization
open XYResponse

def squaredMag (S : Type*) [Fintype S] : (S → ℝ) →ᵇ ℝ :=
  ((Fintype.card S : ℝ) ^ 2)⁻¹ • ∑ i : S, ∑ j : S, bond i j

theorem squaredMag_value {S : Type*} [Fintype S] (θ : S → ℝ) :
    squaredMag S θ =
      ((∑ i, Real.cos (2 * Real.pi * θ i)) ^ 2 + (∑ i, Real.sin (2 * Real.pi * θ i)) ^ 2)
      / (Fintype.card S : ℝ) ^ 2 := by
  simp only [squaredMag, BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.sum_apply,
    smul_eq_mul]
  change _ * (∑ i, ∑ j, Real.cos (2 * Real.pi * (θ i - θ j))) = _
  simp only [mul_sub, Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem finiteMeanBound {S : Type*} [Fintype S] [Nonempty S] (H : (S → ℝ) →ᵇ ℝ)
    (nearby : S → Finset S) (B : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i, (nearby i).card ≤ B)
    (hf : ∀ i j, j ∉ nearby i → expectation (angleMeasure S) H 0 (bond i j) 0 ≤ u) :
    expectation (angleMeasure S) H 0 (squaredMag S) 0 ≤ (B : ℝ) / Fintype.card S + u := by
  classical
  let C := fun i j : S => expectation (angleMeasure S) H 0 (bond i j) 0
  let N := (Fintype.card S : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)
  have hpoint (i j : S) : C i j ≤ (if j ∈ nearby i then (1 : ℝ) else 0) + u := by
    by_cases h : j ∈ nearby i
    · rw [if_pos h]
      have hh : C i j ≤ 1 := expectation_le_one _ _ _ _ _ (fun _ => Real.cos_le_one _)
      linarith
    · simpa [h] using hf i j h
  have hrow (i : S) : ∑ j, C i j ≤ (B : ℝ) + N * u := calc
    _ ≤ ∑ j, ((if j ∈ nearby i then (1 : ℝ) else 0) + u) :=
      Finset.sum_le_sum fun j _ => hpoint i j
    _ = ((nearby i).card : ℝ) + N * u := by simp [N, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_right (by exact_mod_cast hc i) _
  have hsum : (∑ i, ∑ j, C i j) ≤ N * (B + N * u) := calc
    _ ≤ ∑ _ : S, ((B : ℝ) + N * u) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp [N, mul_add]
  simp only [squaredMag, expectation_smul, expectation_sum]
  calc
    _ ≤ (N ^ 2)⁻¹ * (N * (B + N * u)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (B : ℝ) / N + u := by
      field_simp [hN.ne']
      ring

abbrev Square (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- At fixed trial radius, a bounded number of exceptional endpoints per
site contributes zero to the thermodynamic limsup. No limit of the
correlation function or translation-invariance assumption is required. -/
theorem squareLimit_of_farBound (H : (n : ℕ) → (Square n → ℝ) →ᵇ ℝ)
    (nearby : (n : ℕ) → Square n → Finset (Square n)) (B : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ᶠ n in atTop, ∀ i, (nearby n i).card ≤ B)
    (hf : ∀ᶠ n in atTop, ∀ i j, j ∉ nearby n i →
      expectation (angleMeasure (Square n)) (H n) 0 (bond i j) 0 ≤ u) :
    limsup (fun n => expectation (angleMeasure (Square n)) (H n) 0 (squaredMag (Square n)) 0)
      atTop ≤ u := by
  let m := fun n => expectation (angleMeasure (Square n)) (H n) 0 (squaredMag (Square n)) 0
  have hm (n) : 0 ≤ m n := by
    apply expectation_nonneg
    intro θ
    rw [squaredMag_value]
    positivity
  let f := fun n : ℕ => (B : ℝ) / ((n : ℝ) + 1) ^ 2 + u
  have hlim : Tendsto f atTop (𝓝 u) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (B : ℝ)).add_const u
    simpa [f, div_eq_mul_inv] using h
  have hle : m ≤ᶠ[atTop] f := by
    filter_upwards [hc, hf] with n hcn hfn
    simpa [m, f, Square, pow_two] using finiteMeanBound (H n) (nearby n) B hu hcn hfn
  exact (limsup_le_limsup hle (isCoboundedUnder_le_of_le _ hm) hlim.isBoundedUnder_le).trans_eq
    hlim.limsup_eq

#print axioms squaredMag_value
#print axioms squareLimit_of_farBound

def nearSquare (n d : ℕ) (p : Square n) : Finset (Square n) :=
  Finset.univ.image (fun z : Fin (2 * d + 1) × Fin (2 * d + 1) =>
    (p.1 + (z.1.val : Fin (n + 1)) - (d : Fin (n + 1)),
     p.2 + (z.2.val : Fin (n + 1)) - (d : Fin (n + 1))))

theorem nearSquare_card (n d : ℕ) (p : Square n) :
    (nearSquare n d p).card ≤ (2 * d + 1) ^ 2 := by
  unfold nearSquare
  exact Finset.card_image_le.trans_eq (by simp [pow_two])

def axisDistance {n : ℕ} (i j : Fin (n + 1)) : ℕ :=
  let k := max i.val j.val - min i.val j.val
  min k (n + 1 - k)

def squareDistance {n : ℕ} (x y : Square n) : ℕ :=
  max (axisDistance x.1 y.1) (axisDistance x.2 y.2)

theorem squareDistance_symm {n : ℕ} (x y : Square n) : squareDistance x y = squareDistance y x := by
  simp only [squareDistance,axisDistance,max_comm x.1.val y.1.val,min_comm x.1.val y.1.val,
    max_comm x.2.val y.2.val,min_comm x.2.val y.2.val]

theorem axisDistance_triangle {n : ℕ} (i j k : Fin (n+1)) :
    axisDistance i k ≤ axisDistance i j + axisDistance j k := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  dsimp [axisDistance]
  omega

theorem squareDistance_triangle {n : ℕ} (x y z : Square n) :
    squareDistance x z ≤ squareDistance x y + squareDistance y z := by
  exact max_le ((axisDistance_triangle x.1 y.1 z.1).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..)))
    ((axisDistance_triangle x.2 y.2 z.2).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..)))

def squareDistSq {n : ℕ} (e : Square n × Square n) : ℕ :=
  axisDistance e.1.1 e.2.1 ^ 2 + axisDistance e.1.2 e.2.2 ^ 2

/-- A separation comparable to the Euclidean distance and always at least one. -/
def squareScale {n : ℕ} (i j : Square n) : ℝ :=
  max 1 ((max (axisDistance i.1 j.1) (axisDistance i.2 j.2) : ℕ) / (16 : ℝ))

private def axisCover (n d : ℕ) (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  ((Finset.Icc (i.val-d) (i.val+d) ∪ Finset.Icc 0 d) ∪ Finset.Icc (n-d) n).image
    (fun j : ℕ => (j : Fin (n + 1)))

private lemma axisCover_card (n d : ℕ) (i : Fin (n + 1)) : (axisCover n d i).card ≤ 4*d+3 := by
  unfold axisCover
  apply Finset.card_image_le.trans
  apply (Finset.card_union_le ..).trans
  have h := Finset.card_union_le (Finset.Icc (i.val-d) (i.val+d)) (Finset.Icc 0 d)
  simp only [Nat.card_Icc] at h ⊢
  omega

private lemma axisCover_mem {n d : ℕ} (i j : Fin (n + 1)) (h : axisDistance i j ≤ d) :
    j ∈ axisCover n d i := by
  refine Finset.mem_image.mpr ⟨j.val, ?_, by simp⟩
  simp only [Finset.mem_union, Finset.mem_Icc]
  dsimp [axisDistance] at h
  have hi := i.isLt
  have hj := j.isLt
  omega

def squareCover (n d : ℕ) (i : Square n) : Finset (Square n) :=
  (axisCover n d i.1).product (axisCover n d i.2)

theorem squareCover_card (n d : ℕ) (i : Square n) : (squareCover n d i).card ≤ (4*d+3)^2 := by
  calc
    _ = (axisCover n d i.1).card * (axisCover n d i.2).card := Finset.card_product .. 
    _ ≤ (4*d+3)*(4*d+3) := Nat.mul_le_mul (axisCover_card ..) (axisCover_card ..)
    _ = _ := (sq _).symm

theorem squareBall_card (n d : ℕ) (i : Square n) :
    (Finset.univ.filter (fun j => squareDistance i j ≤ d)).card ≤ (4*d+3)^2 := by
  apply (Finset.card_le_card ?_).trans (squareCover_card n d i)
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  exact Finset.mem_product.mpr ⟨axisCover_mem _ _ ((le_max_left ..).trans h),
    axisCover_mem _ _ ((le_max_right ..).trans h)⟩

/-- One lifted interval covers the wrapped pieces of the min-image ball. -/
private def liftedAxis (n d : ℕ) (i : Fin (n+1)) :=
  (Finset.Icc (i.val+(n+1)-d) (i.val+(n+1)+d)).image (fun j : ℕ => (j : Fin (n+1)))

private lemma liftedAxis_card (n d : ℕ) (i : Fin (n+1)) : (liftedAxis n d i).card ≤ 2*d+1 := by
  apply Finset.card_image_le.trans
  rw [Nat.card_Icc]
  omega

private lemma liftedAxis_mem (n d : ℕ) (i j : Fin (n+1)) (h : axisDistance i j ≤ d) :
    j ∈ liftedAxis n d i := by
  let A := Finset.Icc (i.val+(n+1)-d) (i.val+(n+1)+d)
  have hmem : j.val ∈ A ∨ j.val+(n+1) ∈ A ∨ j.val+(n+1)+(n+1) ∈ A := by
    simp only [A, Finset.mem_Icc]
    dsimp [axisDistance] at h
    have hi := i.isLt
    have hj := j.isLt
    omega
  rcases hmem with h₁ | h₂ | h₃
  · exact Finset.mem_image.mpr ⟨_,h₁,by simp⟩
  · exact Finset.mem_image.mpr ⟨_,h₂,by simp [Nat.cast_add]⟩
  · exact Finset.mem_image.mpr ⟨_,h₃,by simp [Nat.cast_add]⟩

theorem squareBall_card_sharp (n d : ℕ) (i : Square n) :
    (Finset.univ.filter (fun j => squareDistance i j ≤ d)).card ≤ (2*d+1)^2 := by
  let A := liftedAxis n d i.1
  let B := liftedAxis n d i.2
  have hsub : Finset.univ.filter (fun j => squareDistance i j ≤ d) ⊆ A.product B := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_product.mpr ⟨liftedAxis_mem _ _ _ _ ((le_max_left ..).trans h),
      liftedAxis_mem _ _ _ _ ((le_max_right ..).trans h)⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_product ..).le.trans
    ((Nat.mul_le_mul (liftedAxis_card ..) (liftedAxis_card ..)).trans_eq (sq _).symm))

theorem squareScale_of_outside {n : ℕ} {R : ℝ} (i j : Square n)
    (hj : j ∉ squareCover n ⌈16*R⌉₊ i) : R ≤ squareScale i j := by
  let d := ⌈16*R⌉₊
  have hd : d < max (axisDistance i.1 j.1) (axisDistance i.2 j.2) := by
    by_contra! h
    exact hj (Finset.mem_product.mpr ⟨axisCover_mem _ _ ((le_max_left ..).trans h),
      axisCover_mem _ _ ((le_max_right ..).trans h)⟩)
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  have hh : (d : ℝ) ≤ (max (axisDistance i.1 j.1) (axisDistance i.2 j.2) : ℕ) := by exact_mod_cast hd.le
  linarith only [hh, (Nat.le_ceil (16*R))]

/-- Weights use ordered pairs, hence half of each unoriented coupling. -/
def squareShort {n : ℕ} (e : Square n × Square n) : ℝ :=
  if squareDistSq e = 1 then (6 / 5 : ℝ) / 2 else 0

def squareTail {n : ℕ} (e : Square n × Square n) : ℝ :=
  if 1 < squareDistSq e then (squareDistSq e : ℝ) ^ (-(2 + 15 / 8 : ℝ) / 2) / 2 else 0

def squareHamiltonian (n : ℕ) (g : ℝ) : (Square n → ℝ) →ᵇ ℝ :=
  bondSum (id : Square n × Square n → _) (fun e => squareShort e + g * squareTail e)

theorem squareHamiltonian_value (n : ℕ) (g : ℝ) (θ : Square n → ℝ) :
    squareHamiltonian n g θ = (1 / 2 : ℝ) * ∑ i : Square n, ∑ j : Square n,
      (if squareDistSq (i,j) = 1 then 6 / 5 else if 1 < squareDistSq (i,j) then
        g * (squareDistSq (i,j) : ℝ) ^ (-(2 + 15 / 8 : ℝ) / 2) else 0) * bond i j θ := by
  simp only [squareHamiltonian, bondSum, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul, id_eq]
  rw [Fintype.sum_prod_type (f := fun e : Square n × Square n =>
    (squareShort e + g * squareTail e) * bond e.1 e.2 θ)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : squareDistSq (i,j) = 1
  · simp [squareShort, squareTail, h]
    ring
  · by_cases h' : 1 < squareDistSq (i,j)
    · simp [squareShort, squareTail, h, h']
      ring
    · simp [squareShort, squareTail, h, h']

def orderParameterSq (g : ℝ) : ℝ :=
  limsup (fun n => expectation (angleMeasure (Square n)) (squareHamiltonian n g) 0
    (squaredMag (Square n)) 0) atTop

theorem orderParameterSq_nonneg (g : ℝ) : 0 ≤ orderParameterSq g := by
  let m := fun n => expectation (angleMeasure (Square n)) (squareHamiltonian n g) 0
    (squaredMag (Square n)) 0
  have hlo (n) : 0 ≤ m n := by
    apply expectation_nonneg
    intro θ
    rw [squaredMag_value]
    positivity
  have hhi (n) : m n ≤ 1 := by
    have h := finiteMeanBound (squareHamiltonian n g) (fun _ => ∅) 0 (u := 1)
      (by norm_num) (by simp) (fun i j _ => expectation_le_one _ _ _ _ _ (fun _ => Real.cos_le_one _))
    simpa [m] using h
  exact le_limsup_of_frequently_le (Eventually.of_forall hlo).frequently
    ⟨1, eventually_map.mpr (Eventually.of_forall hhi)⟩

/-- A two-point bound away from an explicit periodic square, eventually in L. -/
def FarPairBound (g R b : ℝ) : Prop := ∀ᶠ n in atTop, ∀ i j : Square n,
    j ∉ nearSquare n ⌈4 * R + 4⌉₊ i →
      expectation (angleMeasure (Square n)) (squareHamiltonian n g) 0 (bond i j) 0 ≤ b

theorem orderParameterSq_le_of_far {g R b : ℝ} (hb : 0 ≤ b) (hfar : FarPairBound g R b) :
    orderParameterSq g ≤ b := by
  apply squareLimit_of_farBound (fun n => squareHamiltonian n g)
    (fun n => nearSquare n ⌈4 * R + 4⌉₊) ((2 * ⌈4 * R + 4⌉₊ + 1) ^ 2) hb
  · exact Filter.Eventually.of_forall fun n i => nearSquare_card _ _ _
  · exact hfar

def FiniteTrialBound (g A D : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → FarPairBound g R
    (A * R ^ (-XYTwist.shortRangePower) * Real.exp (D * g * R ^ (1 / 8 : ℝ)))

/-- The explicit model and both limits. The remaining hypothesis is the
finite two-point trial-field estimate, with a fixed radius before L grows. -/
theorem orderParameterBound_of_trial {g A D : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hA : 0 ≤ A)
    (htrial : FiniteTrialBound g A D) :
    orderParameterSq g ≤ A * Real.exp D * g ^ XYTwist.magneticPower := by
  apply XYTwist.weakTailBound_of_cutoff hg hg1
  intro R hR
  exact orderParameterSq_le_of_far
    (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le) (htrial R hR)

theorem orderSlope_of_trials {A D : ℝ} (hA : 0 ≤ A)
    (htrial : ∀ g ∈ Set.Ioc (0 : ℝ) 1, FiniteTrialBound g A D) :
    Tendsto (fun g => orderParameterSq g / g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact XYTwist.zeroSlope_of_powerBound orderParameterSq (A * Real.exp D) fun g hg =>
    ⟨orderParameterSq_nonneg g, orderParameterBound_of_trial hg.1 hg.2 hA (htrial g hg)⟩

def ImprovedTrialBound (g A B D : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → FarPairBound g R (A * R ^ (-XYTwist.shortRangePower) *
    Real.exp (B * (g * (1 + Real.log R)) + D * (g ^ (1 + XYTwist.innerGain) * R ^ (1 / 8 : ℝ))))

theorem improvedOrderBound_of_trial {g A B D : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (htrial : ImprovedTrialBound g A B D) :
    orderParameterSq g ≤ A * Real.exp (B * (1 + XYTwist.secondCutoffPower) + D) *
      g ^ XYTwist.improvedMagneticPower := by
  apply XYTwist.improvedBound_of_cutoff hg hg1 hA hB
  intro R hR
  exact orderParameterSq_le_of_far
    (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le) (htrial R hR)

private theorem ratioBelowImprovedPower {A B D q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : q < XYTwist.improvedMagneticPower)
    (htrial : ∀ g ∈ Set.Ioc (0 : ℝ) 1, ImprovedTrialBound g A B D) :
    Tendsto (fun g => orderParameterSq g / g ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply XYTwist.ratio_of_powerBound _ _ hq
  exact fun g hg => ⟨orderParameterSq_nonneg g,
    improvedOrderBound_of_trial hg.1 hg.2 hA hB (htrial g hg)⟩

theorem orderRatio_of_improvedTrials {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htrial : ∀ g ∈ Set.Ioc (0 : ℝ) 1, ImprovedTrialBound g A B D) :
    Tendsto (fun g => orderParameterSq g / g ^ (7 / 5 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ratioBelowImprovedPower hA hB XYTwist.improvedMagneticPower_gt htrial

theorem orderRatioToBarePower_of_trials {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htrial : ∀ g ∈ Set.Ioc (0 : ℝ) 1, ImprovedTrialBound g A B D) :
    Tendsto (fun g => orderParameterSq g / g ^ XYTwist.magneticPower) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : XYTwist.magneticPower < 7 / 5 := by
    apply (div_lt_iff (by linarith [Real.pi_pos] : 0 < 3 * Real.pi)).mpr
    linarith only [Real.pi_gt_three]
  exact ratioBelowImprovedPower hA hB (h.trans XYTwist.improvedMagneticPower_gt) htrial

#print axioms orderParameterBound_of_trial
#print axioms orderSlope_of_trials
#print axioms improvedOrderBound_of_trial
#print axioms orderRatio_of_improvedTrials
#print axioms orderRatioToBarePower_of_trials

end XYMagnetization
