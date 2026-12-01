import XYCurrent

/-! Positive charged-current expansion of the finite XY Gibbs integral. -/

noncomputable section
open MeasureTheory Function Finset Filter
open scoped BigOperators Topology
namespace XYFourier
open XYResponse XYContour XYCurrent XYMarked XYAnchor
variable {n : ℕ} {E : Type*} [Fintype E]

def linearAngle (q : Sites n → ℤ) (θ : Sites n → ℝ) := ∑ v, (q v:ℝ)*θ v
def circle (s : ℝ) := Complex.exp (((2*Real.pi*s:ℝ):ℂ)*Complex.I)

private lemma circle_add (s t : ℝ) : circle (s+t) = circle s*circle t := by
  unfold circle; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma circle_pow (k : ℕ) (s : ℝ) : circle ((k:ℝ)*s) = circle s^k := by
  induction k with
  | zero => simp [circle]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,circle_add,ih,pow_succ]
omit [Fintype E] in
private lemma circle_sum (s : Finset E) (f : E → ℝ) : circle (∑ i ∈ s, f i) = ∏ i ∈ s, circle (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circle]
  | @insert i s hi ih => simp [hi,circle_add,ih]
lemma circle_re (s : ℝ) : (circle s).re = cx s := Complex.exp_ofReal_mul_I_re _
lemma circle_norm (s : ℝ) : ‖circle s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma linear_sub (q r : Sites n → ℤ) (θ : Sites n → ℝ) :
    linearAngle (q-r) θ = linearAngle q θ-linearAngle r θ := by
  simp [linearAngle,sub_mul,sum_sub_distrib]

lemma linear_charge (ends : E → Sites n × Sites n) (k : E → ℕ) (θ : Sites n → ℝ) :
    linearAngle (charge ends k) θ = ∑ i, (k i:ℝ)*(θ (ends i).1-θ (ends i).2) := by
  classical
  simp only [linearAngle,charge,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [dipole,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,ite_mul]

private lemma cos_zero : (∫ t, cx t ∂unitInterval) = 0 := by
  have h := XYReplica.affineUnit cx (fun t => by simp [cx,mul_add])
    (by change Continuous (fun t : ℝ => Real.cos (2*Real.pi*t)); fun_prop) 1 (by decide) (1/2)
  have he (t : ℝ) : cx (t+1/2) = -cx t := by
    simp only [cx,show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,Real.cos_add_pi]
  simp only [Int.cast_one,one_mul,he,integral_neg] at h
  linarith

theorem orthogonal (q : Sites n → ℤ) :
    (∫ θ, cx (linearAngle q θ) ∂angleMeasure _) = if q = 0 then 1 else 0 := by
  classical
  by_cases h : q = 0
  · simp [h,linearAngle,cx]
  rw [if_neg h]
  have hex : ∃ i, q i ≠ 0 := by by_contra! H; exact h (funext H)
  obtain ⟨i,hi⟩ := hex
  have hc : Continuous (fun θ => cx (linearAngle q θ)) := by dsimp [linearAngle,cx]; fun_prop
  rw [integrateAngle i _ (continuous_integrable_angles hc)]
  have hs (y : Fin n → ℝ) : (∫ t, cx (linearAngle q (i.insertNth t y)) ∂unitInterval) = 0 := by
    let d := ∑ j, (q (i.succAbove j):ℝ)*y j
    have hl (t : ℝ) : linearAngle q (i.insertNth t y) = (q i:ℝ)*t+d := by
      unfold linearAngle
      rw [Fin.sum_univ_succAbove _ i]
      simp [d]
    simp_rw [hl]
    exact (XYReplica.affineUnit cx (fun t => by simp [cx,mul_add])
      (by change Continuous (fun t : ℝ => Real.cos (2*Real.pi*t)); fun_prop) (q i) hi d).trans cos_zero
  simp only [hs,integral_zero]

private def partialExp (z : ℂ) (N : ℕ) := ∑ j ∈ range N, z^j/j.factorial
private lemma exp_limit (z : ℂ) : Tendsto (partialExp z) atTop (𝓝 (Complex.exp z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℂ z).tendsto_sum_nat
private lemma exp_bound (z : ℂ) (N : ℕ) : ‖partialExp z N‖ ≤ Real.exp ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_div,norm_pow,Complex.norm_natCast] using Real.sum_le_exp_of_nonneg (norm_nonneg z) N

def generator (ends : E → Sites n × Sites n) (a : E → ℝ) (q : Sites n → ℤ)
    (θ : Sites n → ℝ) : ℝ :=
  (circle (-linearAngle q θ)* ∏ i, Complex.exp ((a i:ℂ)*circle (θ (ends i).1-θ (ends i).2))).re

lemma arcExpansion (ends : E → Sites n × Sites n) (a : E → ℝ) (ha : ∀ i, 0 ≤ a i)
    (q : Sites n → ℤ) :
    Tendsto (fun N => ∑ k ∈ box E N, if charge ends k = q then activity a k else 0) atTop
      (𝓝 (∫ θ, generator ends a q θ ∂angleMeasure _)) := by
  classical
  let phase := fun (θ : Sites n → ℝ) (i : E) => circle (θ (ends i).1-θ (ends i).2)
  let U := fun (N : ℕ) (θ : Sites n → ℝ) =>
    (circle (-linearAngle q θ)* ∏ i, partialExp ((a i:ℂ)*phase θ i) N).re
  have hnorm (θ : Sites n → ℝ) (i : E) : ‖(a i:ℂ)*phase θ i‖ = a i := by
    simp only [phase,norm_mul,circle_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i),mul_one]
  have hm (N : ℕ) : Continuous (U N) := by dsimp [U,partialExp,phase,linearAngle,circle]; fun_prop
  have hdom (N : ℕ) (θ : Sites n → ℝ) : ‖U N θ‖ ≤ Real.exp (∑ i, a i) := by
    apply (Complex.abs_re_le_abs _).trans
    change ‖circle _ * ∏ i, partialExp ((a i:ℂ)*phase θ i) N‖ ≤ _
    rw [norm_mul,circle_norm,one_mul,norm_prod,Real.exp_sum]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (exp_bound _ _).trans_eq (by rw [hnorm]))
  have hlim := tendsto_integral_of_dominated_convergence (μ := angleMeasure (Sites n))
    (F := U) (f := generator ends a q) (fun _ => Real.exp (∑ i, a i))
    (fun N => (hm N).aestronglyMeasurable) (integrable_const _)
    (fun N => Eventually.of_forall (hdom N)) (Eventually.of_forall fun θ =>
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul
        (tendsto_finset_prod _ fun i _ => exp_limit ((a i:ℂ)*phase θ i))))
  have term (k : E → ℕ) (θ : Sites n → ℝ) :
      (∏ i, ((a i:ℂ)*phase θ i)^(k i)/(k i).factorial) =
        (activity a k:ℂ)*circle (linearAngle (charge ends k) θ) := by
    rw [linear_charge,circle_sum]
    unfold activity
    push_cast
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [circle_pow,mul_pow]
    dsimp only [phase]; ring
  let G := fun (k : E → ℕ) (θ : Sites n → ℝ) =>
    activity a k * cx (linearAngle (charge ends k-q) θ)
  have hU (N : ℕ) : U N = fun θ => ∑ k ∈ box E N, G k θ := by
    funext θ
    simp only [U,partialExp,box,Finset.prod_univ_sum (fun _ : E => range N)
      (fun i j => ((a i:ℂ)*phase θ i)^j/j.factorial),Finset.mul_sum,Complex.re_sum]
    apply sum_congr rfl
    intro k _
    rw [term, mul_left_comm, ← circle_add, Complex.re_ofReal_mul, circle_re]
    dsimp only [G]
    rw [linear_sub,sub_eq_add_neg,add_comm (linearAngle (charge ends k) θ)]
  convert hlim using 1
  funext N
  rw [hU,integral_finset_sum _ (fun k _ => continuous_integrable_angles
    (by dsimp [G,linearAngle,cx]; fun_prop))]
  apply sum_congr rfl
  intro k _
  simp [G,integral_mul_left,orthogonal,sub_eq_zero, mul_ite]

def directed (ends : E → Sites n × Sites n) (a : E × Bool) : Sites n × Sites n :=
  if a.2 then ends a.1 else (ends a.1).swap
def arcActivity (J : E → ℝ) (a : E × Bool) := J a.1/2

private lemma reverse_pair (s : ℝ) : circle s+circle (-s) = ((2*cx s:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re,circle_re,Complex.ofReal_re,cx,mul_neg,Real.cos_neg]; ring
  · simp only [Complex.add_im,circle,Complex.exp_ofReal_mul_I_im,Complex.ofReal_im,mul_neg,Real.sin_neg]; ring

private lemma physical_generator (ends : E → Sites n × Sites n) (J : E → ℝ) (q : Sites n → ℤ)
    (θ : Sites n → ℝ) : generator (directed ends) (arcActivity J) q θ =
      cx (linearAngle q θ) * Real.exp (bondSum ends J θ) := by
  have H : (∑ a : E × Bool, (arcActivity J a:ℂ)*circle (θ (directed ends a).1-θ (directed ends a).2))
      = (bondSum ends J θ:ℂ) := by
    rw [Fintype.sum_prod_type,bondSum_eval,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [directed,arcActivity,if_true,Bool.false_eq_true,if_false,Prod.swap]
    rw [show θ (ends i).2-θ (ends i).1 = -(θ (ends i).1-θ (ends i).2) by ring,← mul_add,reverse_pair]
    unfold cx radians
    push_cast; ring
  rw [generator,← Complex.exp_sum,H,← Complex.ofReal_exp,mul_comm,Complex.re_ofReal_mul,circle_re]
  simp [cx,mul_comm]

/-- Exact Fourier expansion in directed currents of the finite angular
Gibbs integral, for arbitrary integer charges and nonnegative bonds. -/
theorem currentExpansion (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) :
    Tendsto (fun N => ∑ k ∈ box (E × Bool) N, if charge (directed ends) k = q
      then activity (arcActivity J) k else 0) atTop (𝓝 (fourier ends J q)) := by
  have H := arcExpansion (directed ends) (arcActivity J) (fun a => div_nonneg (hJ a.1) (by norm_num)) q
  simpa only [physical_generator,fourier,linearAngle,cx] using H

theorem finiteCharge_le (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) (s : Finset ((E × Bool) → ℕ)) (hs : ∀ k ∈ s, charge (directed ends) k = q) :
    ∑ k ∈ s, activity (arcActivity J) k ≤ fourier ends J q := by
  classical
  let w := fun k => if charge (directed ends) k = q then activity (arcActivity J) k else 0
  have hw (k) : 0 ≤ w k := by
    dsimp only [w]; split
    · exact activity_nonneg (a := arcActivity J) (fun a => div_nonneg (hJ a.1) (by norm_num)) k
    · exact le_rfl
  have hsum : ∑ k ∈ s, activity (arcActivity J) k = ∑ k ∈ s, w k :=
    sum_congr rfl fun k hk => (if_pos (hs k hk)).symm
  rw [hsum]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (currentExpansion ends J hJ q)
  exact (eventually_subset_box s).mono fun N hN =>
    sum_le_sum_of_subset_of_nonneg hN (fun k _ _ => hw k)

theorem physicalMarkedCurrents (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) (B : Finset (E × Bool)) (s : Finset ((E × Bool) → ℕ))
    (hs : ∀ k ∈ s, charge (directed ends) k = q) (ho : ∀ k ∈ s, ∀ i ∈ B, 0 < k i) :
    (∑ k ∈ s, activity (arcActivity J) k)/partition ends J ≤ ∏ i ∈ B, arcActivity J i := by
  classical
  have ha (a : E × Bool) : 0 ≤ arcActivity J a := div_nonneg (hJ a.1) (by norm_num)
  apply (div_le_iff₀ (partition_pos _ _ _ _ : 0 < partition ends J)).mpr
  exact (markedChargedSubset (directed ends) ha (fourier ends J) (finiteCharge_le ends J hJ)
    q B s hs ho).trans (mul_le_mul_of_nonneg_left (fourier_le_partition ..) (prod_nonneg fun i _ => ha i))

theorem spinCorrelation (ends : E → Sites n × Sites n) (J : E → ℝ) (x y : Sites n) :
    fourier ends J (dipole x y)/partition ends J =
      expectation (angleMeasure _) (bondSum ends J) 0 (bond x y) 0 := by
  have h (θ : Sites n → ℝ) : linearAngle (dipole x y) θ = θ x-θ y := by
    simp [linearAngle,dipole,sub_mul,sum_sub_distrib,ite_mul]
  change (∫ θ, cx (linearAngle (dipole x y) θ)*_ ∂angleMeasure _)/_ =
    (∫ θ, Real.cos (2*Real.pi*(θ x-θ y))*Real.exp (bondSum ends J θ+0*_) ∂angleMeasure _)/_
  simp only [h,cx,zero_mul,add_zero]; rfl

private lemma insertFirst [DecidableEq E] (a : E → ℝ) (i : E) (k : E → ℕ) (hk : k i = 0) :
    activity a (raiseOn {i} k) = a i*activity a k := by
  unfold activity
  rw [Fintype.prod_eq_mul_prod_compl i (fun j => a j^(raiseOn {i} k j)/(raiseOn {i} k j).factorial),
    Fintype.prod_eq_mul_prod_compl i (fun j => a j^(k j)/(k j).factorial)]
  have he (j : E) (hj : j ∈ ({i}:Finset E)ᶜ) : raiseOn {i} k j = k j :=
    if_neg (mem_compl.mp hj)
  simp only [show raiseOn {i} k i = 1 by simp [raiseOn,hk],hk,pow_one,Nat.factorial_one,Nat.cast_one,
    div_one,pow_zero,Nat.factorial_zero,one_mul]
  exact congrArg (fun v => a i*v) (prod_congr rfl fun j hj => by rw [he j hj])

/-- Insert the direct arc into each finite zero-charge current where it
was absent. The loss is at most its activity times the partition function. -/
theorem directArcLower (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : E × Bool) (s : Finset ((E × Bool) → ℕ)) (hs : ∀ k ∈ s, charge (directed ends) k = 0) :
    arcActivity J b*((∑ k ∈ s, activity (arcActivity J) k)/partition ends J-arcActivity J b) ≤
      (∑ k ∈ s.filter (fun k => k b = 0), activity (arcActivity J) k*arcActivity J b)/partition ends J := by
  classical
  let A := s.filter (fun k => k b = 0)
  let B := s.filter (fun k => ¬k b = 0)
  let w := activity (arcActivity J)
  let coupling := arcActivity J b
  let z := partition ends J
  have hc : 0 ≤ coupling := div_nonneg (hJ b.1) (by norm_num)
  have hhit := physicalMarkedCurrents ends J hJ 0 {b} B
    (fun k hk => hs k (mem_filter.mp hk).1) (by
      intro k hk i hi
      obtain rfl := mem_singleton.mp hi
      exact Nat.pos_of_ne_zero (mem_filter.mp hk).2)
  have hb : (∑ k ∈ B, w k)/z ≤ coupling := by simpa [w,z,coupling] using hhit
  have hsplit : (∑ k ∈ A, w k)+(∑ k ∈ B, w k) = ∑ k ∈ s, w k :=
    sum_filter_add_sum_filter_not _ _ _
  change coupling*((∑ k ∈ s, w k)/z-coupling) ≤ (∑ k ∈ A, w k*coupling)/z
  rw [← hsplit,add_div,← sum_mul]
  calc
    _ ≤ coupling*((∑ k ∈ A, w k)/z) := mul_le_mul_of_nonneg_left (by linarith only [hb]) hc
    _ = _ := by ring

/-- The summand on the right of the lower bound is exactly the physical
weight of the new charged current, including its factorial. -/
theorem insertedArcWeight [DecidableEq E] (J : E → ℝ) (b : E × Bool) (k : E × Bool → ℕ) (hk : k b = 0) :
    activity (arcActivity J) (raiseOn {b} k) = activity (arcActivity J) k * arcActivity J b :=
  (insertFirst (arcActivity J) b k hk).trans (mul_comm ..)

private lemma incrementCharge (ends : E → Sites n × Sites n) (b : E) (k : E → ℕ) [DecidableEq E] :
    charge ends (raiseOn {b} k) = charge ends k + dipole (ends b).1 (ends b).2 := by
  rw [chargeRaised]
  congr 1
  funext v
  simp [charge,ite_mul]

/-- An unconditional lower bound on the physical two-point function of a
finite angular XY model, from currents containing the direct arc. -/
theorem directCorrelationLower (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : E × Bool) : arcActivity J b*(1-arcActivity J b) ≤
      expectation (angleMeasure _) (bondSum ends J) 0 (bond (directed ends b).1 (directed ends b).2) 0 := by
  classical
  let a := arcActivity J
  let u := directed ends
  let z := partition ends J
  let q := dipole (u b).1 (u b).2
  have hz : 0 < z := partition_pos _ _ _ _
  let S := fun N => (box (E × Bool) N).filter (fun k => charge u k = 0)
  have hsum (N) : ∑ k ∈ S N, activity a k =
      ∑ k ∈ box (E × Bool) N, if charge u k = 0 then activity a k else 0 := by
    rw [Finset.sum_filter]
  have hzero : fourier ends J 0 = z := by simp [fourier,z,partition_formula]
  have hlim : Tendsto (fun N => (∑ k ∈ S N, activity a k)/z) atTop (𝓝 1) := by
    have h := (currentExpansion ends J hJ 0).div_const z
    simpa only [← hsum,hzero,div_self hz.ne',a,u] using h
  rw [← spinCorrelation]
  apply le_of_tendsto (tendsto_const_nhds.mul (hlim.sub_const (a b)))
  refine Eventually.of_forall fun N => ?_
  let A := (S N).filter (fun k => k b = 0)
  let lift := raiseOn ({b}:Finset (E × Bool))
  have hS : ∀ k ∈ S N, charge u k = 0 := fun _ hk => (mem_filter.mp hk).2
  have hA : ∀ k ∈ A, k b = 0 := fun _ hk => (mem_filter.mp hk).2
  have hinj : Injective lift := by
    intro k l h
    funext i
    have hh := congrFun h i
    by_cases hi : i = b <;> simp [lift,raiseOn,hi] at hh <;> simpa [hi] using hh
  have hq (k) (hk : k ∈ A.image lift) : charge u k = q := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    rw [show charge u (lift l) = _ from incrementCharge u b l,hS l (mem_filter.mp hl).1,zero_add]
  have hi := finiteCharge_le ends J hJ q (A.image lift) hq
  rw [sum_image (fun k _ l _ eq => hinj eq)] at hi
  have hw : (∑ k ∈ A, activity a k*a b) = ∑ k ∈ A, activity a (lift k) :=
    sum_congr rfl fun k hk => (insertedArcWeight J b k (hA k hk)).symm
  exact (directArcLower ends J hJ b (S N) hS).trans
    (div_le_div_of_nonneg_right (hw.le.trans hi) hz.le)

#print axioms currentExpansion
#print axioms physicalMarkedCurrents
#print axioms spinCorrelation
#print axioms directArcLower
#print axioms directCorrelationLower

end XYFourier
