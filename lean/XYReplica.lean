import XYMarked

/-! The Ginibre change of variables on finite products of continuous angles.
All coordinates use the uniform measure on the unit interval in turns. -/

noncomputable section
open MeasureTheory Function Finset Filter
open scoped BigOperators BoundedContinuousFunction
namespace XYReplica
open XYResponse XYContour XYMarked
variable {n : ℕ}
abbrev State (n : ℕ) := Sites n → ℝ

def periodicCoords (F : State n → ℝ) : Prop :=
  ∀ (i : Sites n) (θ : State n), F (update θ i (θ i+1)) = F θ

lemma affineUnit (U : ℝ → ℝ) (hp : Periodic U 1) (hU : Continuous U)
    (m : ℤ) (hm : m ≠ 0) (d : ℝ) :
    (∫ t, U ((m:ℝ)*t+d) ∂XYResponse.unitInterval) = ∫ t, U t ∂XYResponse.unitInterval := by
  have hi (f : ℝ → ℝ) : (∫ t, f t ∂XYResponse.unitInterval) = ∫ t in (0:ℝ)..1, f t := by
    rw [XYResponse.unitInterval, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [hi, hi, intervalIntegral.integral_comp_mul_add U (by exact_mod_cast hm : (m:ℝ) ≠ 0)]
  have h := hp.intervalIntegral_add_zsmul_eq m d (fun a b => hU.intervalIntegrable a b)
  rw [hp.intervalIntegral_add_eq d 0] at h
  simp only [zsmul_eq_mul,mul_one,zero_add] at h
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul,add_comm (m:ℝ) d,h]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hm : (m:ℝ) ≠ 0) _

private def affineOn (A : Finset (Sites n)) (m : ℤ) (d θ : State n) (j : Sites n) :=
  if j ∈ A then (m:ℝ)*θ j+d j else θ j

theorem integralAffine (F : State n → ℝ) (hF : Continuous F) (hp : periodicCoords F)
    (m : ℤ) (hm : m ≠ 0) (d : State n) :
    (∫ θ, F (fun j => (m:ℝ)*θ j+d j) ∂angleMeasure _) = ∫ θ, F θ ∂angleMeasure _ := by
  have hcont (A : Finset (Sites n)) : Continuous (affineOn A m d) := by
    apply continuous_pi
    intro j
    by_cases hj : j ∈ A <;> simp only [affineOn,hj,if_true,if_false] <;> fun_prop
  have aux (A : Finset (Sites n)) :
      (∫ θ, F (affineOn A m d θ) ∂angleMeasure _) = ∫ θ, F θ ∂angleMeasure _ := by
    induction A using Finset.induction_on with
    | empty =>
      have he (θ : State n) : affineOn ∅ m d θ = θ := by funext j; simp [affineOn]
      simp only [he]
    | @insert i A hi ih =>
      apply Eq.trans _ ih
      rw [integrateAngle i (fun θ => F (affineOn (insert i A) m d θ))
        (continuous_integrable_angles (hF.comp (hcont _))),
        integrateAngle i (fun θ => F (affineOn A m d θ)) (continuous_integrable_angles (hF.comp (hcont _)))]
      apply integral_congr_ae (Eventually.of_forall ?_)
      intro y
      let θ₀ := i.insertNth (α := fun _ => ℝ) 0 y
      let w := affineOn A m d θ₀
      have hins (t : ℝ) : i.insertNth t y = update θ₀ i t := by
        apply funext
        rw [Fin.forall_iff_succAbove i]
        exact ⟨by simp,fun j => by simp [θ₀, Fin.succAbove_ne]⟩
      have hold (t : ℝ) : affineOn A m d (i.insertNth t y) = update w i t := by
        rw [hins]; funext j
        by_cases hj : j = i
        · subst j; simp [affineOn,hi]
        · simp [affineOn,w,hj]
      have hnew (t : ℝ) : affineOn (insert i A) m d (i.insertNth t y) = update w i ((m:ℝ)*t+d i) := by
        rw [hins]; funext j
        by_cases hj : j = i
        · subst j; simp [affineOn]
        · simp [affineOn,w,hj]
      simp_rw [hold,hnew]
      apply affineUnit (fun t => F (update w i t)) _ _ m hm (d i)
      · intro t; simpa using hp i (update w i t)
      · apply hF.comp
        apply continuous_pi; intro j
        by_cases hj : j = i <;> simp only [Function.update_apply,hj,if_true,if_false] <;> fun_prop
  have hfull (θ : State n) : affineOn univ m d θ = fun j => (m:ℝ)*θ j+d j := by
    funext j; simp [affineOn]
  simpa only [hfull] using aux univ

private def first {n : ℕ} (p : State n × State n) : State n := fun i => p.1 i+p.2 i
private def second {n : ℕ} (p : State n × State n) : State n := fun i => p.1 i-p.2 i

/-- The double cover (u,v) ↦ (u+v,u-v) preserves normalized torus
integration. This applies to coupled observables as well as the partition function. -/
theorem jointRotation (H : State n × State n → ℝ) (hc : Continuous H)
    (hb : ∃ C, ∀ p, |H p| ≤ C) (h₁ : ∀ v, periodicCoords (fun u => H (u,v)))
    (h₂ : ∀ u, periodicCoords (fun v => H (u,v))) :
    (∫ p, H (first p,second p) ∂(angleMeasure _).prod (angleMeasure _)) =
      ∫ p, H p ∂(angleMeasure _).prod (angleMeasure _) := by
  let μ := angleMeasure (Sites n)
  let L := fun p : State n × State n => H (first p,second p)
  let K := fun p : State n × State n => H (p.1,fun i => p.1 i-2*p.2 i)
  obtain ⟨C,hC⟩ := hb
  have hI (f : State n × State n → ℝ) (hf : Continuous f) (hB : ∀ p, |f p| ≤ C) :
      Integrable f (μ.prod μ) := (integrable_const (μ := μ.prod μ) C).mono'
        hf.aestronglyMeasurable (Eventually.of_forall hB)
  have cL : Continuous L := hc.comp ((continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd)).prod_mk
    (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)))
  have cK : Continuous K := by dsimp [K]; fun_prop
  have iK := hI K cK (fun p => hC _)
  have hL (v : State n) : (∫ u, L (u,v) ∂μ) = ∫ u, K (u,v) ∂μ := by
    let G := fun u : State n => K (u,v)
    have hG : periodicCoords G := by
      intro i θ
      let z : State n := fun j => θ j - 2*v j
      have hz : (fun j => update θ i (θ i+1) j-2*v j) = update z i (z i+1) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z]; ring
        · simp [z,hj]
      dsimp only [G,K]
      rw [hz]
      exact (h₁ (update z i (z i+1)) i θ).trans (h₂ θ i z)
    have h := integralAffine G (cK.comp (continuous_id.prod_mk continuous_const)) hG 1 (by decide) v
    convert h using 1
    apply integral_congr_ae (Eventually.of_forall ?_)
    intro u
    simp only [L,K,G,first,second,Int.cast_one,one_mul]
    congr 2
    funext j
    dsimp only [second]
    ring
  have hK (x : State n) : (∫ v, K (x,v) ∂μ) = ∫ y, H (x,y) ∂μ := by
    have h := integralAffine (fun v => H (x,v)) (hc.comp (continuous_const.prod_mk continuous_id))
      (h₂ x) (-2) (by decide) x
    convert h using 1
    apply integral_congr_ae (Eventually.of_forall ?_)
    intro v
    dsimp only [K]
    congr 2
    funext j
    push_cast
    ring
  change (∫ p, L p ∂μ.prod μ) = ∫ p, H p ∂μ.prod μ
  rw [integral_prod_symm _ (hI L cL (fun _ => hC _))]
  simp_rw [hL]
  rw [← integral_prod_symm _ iK, integral_prod _ iK, integral_prod H (hI H hc hC)]
  simp_rw [hK]

#print axioms jointRotation

section XY
variable {E : Type*} [Fintype E]
local notation "μθ" => angleMeasure (Sites n)

def edgeCos (e : Sites n × Sites n) (θ : State n) := Real.cos (radians θ e.1 e.2)
def edgeSin (e : Sites n × Sites n) (θ : State n) := Real.sin (radians θ e.1 e.2)
private def weight (ends : E → Sites n × Sites n) (J : E → ℝ) (θ : State n) :=
  Real.exp (bondSum ends J θ)

private lemma cos_period (e : Sites n × Sites n) : periodicCoords (edgeCos e) := by
  intro i θ
  exact XYConnectivity.edgePeriodic (F := fun x : ℝ => Real.cos (2*Real.pi*x))
    (fun x => by simp [mul_add]) i θ e.1 e.2

private lemma weight_period (ends : E → Sites n × Sites n) (J : E → ℝ) :
    periodicCoords (weight ends J) := by
  intro i θ
  dsimp only [weight]
  simp only [bondSum_eval]
  apply congrArg Real.exp
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z => J j*z) (cos_period (ends j) i θ)

private lemma weight_bound (ends : E → Sites n × Sites n) (J : E → ℝ) (θ : State n) :
    |weight ends J θ| ≤ Real.exp ‖bondSum ends J‖ := by
  rw [weight,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((bondSum ends J).norm_coe_le_norm θ))

private lemma angle_add (e : Sites n × Sites n) (p : State n × State n) :
    radians (first p) e.1 e.2 = radians p.1 e.1 e.2 + radians p.2 e.1 e.2 := by
  dsimp [first,radians]; ring

private lemma angle_sub (e : Sites n × Sites n) (p : State n × State n) :
    radians (second p) e.1 e.2 = radians p.1 e.1 e.2 - radians p.2 e.1 e.2 := by
  dsimp [second,radians]; ring

private lemma weight_pair (ends : E → Sites n × Sites n) (J : E → ℝ) (p : State n × State n) :
    weight ends J (first p)*weight ends J (second p) =
      density (fun i => 2*J i) (fun i => edgeCos (ends i)) p := by
  rw [weight, weight, ← Real.exp_add, density, bondSum_eval,bondSum_eval,← sum_add_distrib]
  apply congrArg Real.exp
  apply sum_congr rfl
  intro i _
  simp only [angle_add (ends i),angle_sub (ends i),Real.cos_add,Real.cos_sub,edgeCos]
  ring

private lemma cos_diff (e : Sites n × Sites n) (p : State n × State n) :
    edgeCos e (first p) - edgeCos e (second p) = -2 * (edgeSin e p.1 * edgeSin e p.2) := by
  simp only [edgeCos,edgeSin,angle_add e,angle_sub e,Real.cos_add,Real.cos_sub]; ring

theorem physicalReplicaZ (ends : E → Sites n × Sites n) (J : E → ℝ) :
    replicaZ μθ (fun i => 2*J i) (fun i => edgeCos (ends i)) = partition ends J ^ 2 := by
  let W := weight ends J
  have hp := weight_period ends J
  have hc : Continuous W := Real.continuous_exp.comp (bondSum ends J).continuous
  have h := jointRotation (fun p : State n × State n => W p.1 * W p.2)
    ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
    ⟨_,fun p => (abs_mul ..).le.trans (mul_le_mul (weight_bound _ _ _) (weight_bound _ _ _)
      (abs_nonneg _) (Real.exp_pos _).le)⟩
    (fun _ i θ => congrArg (fun z => z * _) (hp i θ))
    (fun _ i θ => congrArg (fun z => _ * z) (hp i θ))
  change (∫ p, W (first p)*W (second p) ∂(μθ).prod μθ) =
    ∫ p, W p.1*W p.2 ∂(μθ).prod μθ at h
  simp only [W,weight_pair,integral_prod_mul (weight ends J) (weight ends J)] at h
  simpa only [partition_formula,weight,pow_two,replicaZ] using h

def bondCov (ends : E → Sites n × Sites n) (J : E → ℝ) (e f : Sites n × Sites n) : ℝ :=
  expectation μθ (bondSum ends J) 0 (bond e.1 e.2 * bond f.1 f.2) 0 -
    corr ends J e.1 e.2 * corr ends J f.1 f.2

private lemma twoCopyIntegral (A B W : State n → ℝ)
    (hA : Continuous A) (hB : Continuous B) (hW : Continuous W) :
    (∫ p : State n × State n, ((A p.1-A p.2)*(B p.1-B p.2))*(W p.1*W p.2) ∂(μθ).prod μθ) =
      2*((∫ x, A x*B x*W x ∂μθ)*(∫ x, W x ∂μθ) -
        (∫ x, A x*W x ∂μθ)*(∫ x, B x*W x ∂μθ)) := by
  let AB := fun x => A x*B x*W x
  let AW := fun x => A x*W x
  let BW := fun x => B x*W x
  have iW := continuous_integrable_angles hW
  have iAB := continuous_integrable_angles ((hA.mul hB).mul hW)
  have iA := continuous_integrable_angles (hA.mul hW)
  have iB := continuous_integrable_angles (hB.mul hW)
  have h (p : State n × State n) : ((A p.1-A p.2)*(B p.1-B p.2))*(W p.1*W p.2) =
      AB p.1*W p.2 + W p.1*AB p.2 - AW p.1*BW p.2 - BW p.1*AW p.2 := by dsimp [AB,AW,BW]; ring
  simp_rw [h]
  have h1 := integral_sub (f := fun p : State n × State n =>
    AB p.1*W p.2 + W p.1*AB p.2 - AW p.1*BW p.2) (g := fun p => BW p.1*AW p.2)
    (((iAB.prod_mul iW).add (iW.prod_mul iAB)).sub (iA.prod_mul iB)) (iB.prod_mul iA)
  have h2 := integral_sub (f := fun p : State n × State n => AB p.1*W p.2 + W p.1*AB p.2)
    (g := fun p => AW p.1*BW p.2) ((iAB.prod_mul iW).add (iW.prod_mul iAB)) (iA.prod_mul iB)
  have h3 := integral_add (f := fun p : State n × State n => AB p.1*W p.2)
    (g := fun p => W p.1*AB p.2) (iAB.prod_mul iW) (iW.prod_mul iAB)
  rw [h1,h2,h3]
  rw [integral_prod_mul AB W,integral_prod_mul W AB,integral_prod_mul AW BW,integral_prod_mul BW AW]
  dsimp [AB,AW,BW]; ring

private lemma sourceNumerator (ends : E → Sites n × Sites n) (J : E → ℝ) (e f : Sites n × Sites n) :
    (∫ p : State n × State n, ((edgeSin e p.1*edgeSin f p.1)*(edgeSin e p.2*edgeSin f p.2)) *
      density (fun i => 2*J i) (fun i => edgeCos (ends i)) p ∂(μθ).prod μθ) =
      (partition ends J)^2 / 2 * bondCov ends J e f := by
  let A := edgeCos e
  let B := edgeCos f
  let W := weight ends J
  let H := fun p : State n × State n => ((A p.1-A p.2)*(B p.1-B p.2))*(W p.1*W p.2)
  have cA : Continuous A := (bond e.1 e.2).continuous
  have cB : Continuous B := (bond f.1 f.2).continuous
  have cW : Continuous W := Real.continuous_exp.comp (bondSum ends J).continuous
  have hAB (x y : State n) (a : Sites n × Sites n) : |edgeCos a x-edgeCos a y| ≤ 2 := by
    exact (abs_sub ..).trans (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)) |>.trans_eq (by norm_num)
  have hHB (p) : |H p| ≤ (2*2) * (Real.exp ‖bondSum ends J‖ * Real.exp ‖bondSum ends J‖) := by
    dsimp only [H]; simp only [abs_mul]
    gcongr
    · exact hAB _ _ e
    · exact hAB _ _ f
    · exact weight_bound .. 
    · exact weight_bound ..
  have h := jointRotation H (by dsimp [H]; fun_prop) ⟨_,hHB⟩
    (fun v i θ => by dsimp only [H,A,B,W]; rw [cos_period e i θ,cos_period f i θ,weight_period ends J i θ])
    (fun u i θ => by dsimp only [H,A,B,W]; rw [cos_period e i θ,cos_period f i θ,weight_period ends J i θ])
  have hl (p : State n × State n) : H (first p,second p) = 4 *
      (((edgeSin e p.1*edgeSin f p.1)*(edgeSin e p.2*edgeSin f p.2)) *
        density (fun i => 2*J i) (fun i => edgeCos (ends i)) p) := by
    dsimp only [H,A,B,W]
    rw [cos_diff,cos_diff,weight_pair]; ring
  simp_rw [hl] at h
  rw [integral_mul_left,twoCopyIntegral A B W cA cB cW] at h
  let Z := partition ends J
  have hW : (∫ x, W x ∂μθ) = Z := (partition_formula ..).symm
  rw [hW] at h
  have hexp (O : State n →ᵇ ℝ) : expectation μθ (bondSum ends J) 0 O 0 =
      (∫ x, O x * W x ∂μθ) / Z := by
    change (∫ x, O x * Real.exp (bondSum ends J x + 0*_) ∂μθ) / Z = _
    simp [W,weight]
  unfold bondCov corr
  rw [hexp,hexp,hexp]
  change _ = Z^2/2 * ((∫ x, A x*B x*W x ∂μθ)/Z -
    ((∫ x, A x*W x ∂μθ)/Z)*((∫ x, B x*W x ∂μθ)/Z))
  have hZ : 0 < Z := partition_pos _ _ _ _
  have halg (a b c : ℝ) : Z^2/2 * (a/Z-(b/Z)*(c/Z)) = (a*Z-b*c)/2 := by
    field_simp [hZ.ne']; ring
  rw [halg]; linarith only [h]

/-- Positive box expansion of the normalized, connected correlation of two
actual bond energies in a finite plane rotator. -/
theorem physicalBondExpansion (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (e f : Sites n × Sites n) :
    Tendsto (fun N => (2/(partition ends J)^2) * ∑ k ∈ box E N,
      activity (fun i => 2*J i) k * (XYConnectivity.coefficient ends k e f)^2)
      atTop (nhds (bondCov ends J e f)) := by
  let F := fun x : State n => edgeSin e x * edgeSin f x
  have hb (x) : |F x| ≤ 1 := by
    dsimp only [F]; rw [abs_mul]
    exact mul_le_one (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have h := replicaExpansion μθ (fun i => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hJ i))
    (fun i x => Real.abs_cos_le_one (radians x (ends i).1 (ends i).2))
    (fun i => ((bond (ends i).1 (ends i).2).continuous.measurable))
    (F := F) hb
    (by dsimp [F,edgeSin,radians]; fun_prop)
  have h' := h.const_mul (2/(partition ends J)^2)
  change Tendsto _ atTop (nhds ((2/(partition ends J)^2) *
    (∫ p : State n × State n, ((edgeSin e p.1*edgeSin f p.1)*(edgeSin e p.2*edgeSin f p.2)) *
      density (fun i => 2*J i) (fun i => edgeCos (ends i)) p ∂(μθ).prod μθ))) at h'
  rw [sourceNumerator] at h'
  have hz : 0 < partition ends J := partition_pos _ _ _ _
  convert h' using 1
  congr 1
  field_simp [hz.ne']
  ring

theorem physicalMarkedBound [DecidableEq E] (ends : E → Sites n × Sites n) (J : E → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (e f : Sites n × Sites n) (B : Finset E) (s : Finset (E → ℕ))
    (ho : ∀ k ∈ s, ∀ i ∈ B, 0 < k i) :
    2*(∑ k ∈ s, activity (fun i => 2*J i) k * (XYConnectivity.coefficient ends k e f)^2) /
      (partition ends J)^2 ≤ 2*∏ i ∈ B, (2*J i) := by
  rw [← physicalReplicaZ]
  apply markedSubset μθ (F := fun x => edgeSin e x*edgeSin f x)
    (fun i => mul_nonneg (by norm_num) (hJ i))
    (fun _ _ => Real.abs_cos_le_one _) (fun i => (bond (ends i).1 (ends i).2).continuous.measurable)
    _ _ B s ho
  · intro x; rw [abs_mul]; exact mul_le_one (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  · dsimp [edgeSin,radians]; fun_prop

#print axioms physicalReplicaZ
#print axioms physicalBondExpansion
#print axioms physicalMarkedBound

theorem bondCov_nonneg (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (e f : Sites n × Sites n) : 0 ≤ bondCov ends J e f := by
  apply ge_of_tendsto (physicalBondExpansion ends J hJ e f)
  apply Eventually.of_forall
  intro N
  exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sum_nonneg fun k _ =>
    mul_nonneg (activity_nonneg (a := fun i => 2*J i)
      (fun i => mul_nonneg (by norm_num) (hJ i)) k) (sq_nonneg _))

theorem corr_increases (ends : E → Sites n × Sites n) (J d : E → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (hd : ∀ i, 0 ≤ d i) (e : Sites n × Sites n) {g : ℝ} (hg : 0 ≤ g) :
    corr ends J e.1 e.2 ≤ corr ends (fun i => J i+g*d i) e.1 e.2 := by
  let H := bondSum ends J
  let V := bondSum ends d
  let A := bond e.1 e.2
  let Jt := fun (t : ℝ) (i : E) => J i+t*d i
  have hE (O : State n →ᵇ ℝ) (t : ℝ) : expectation μθ H V O t =
      expectation μθ (bondSum ends (Jt t)) 0 O 0 := by
    unfold expectation; simp only [H,V,Jt,moment_interpolate ends J d]
  have hcov (t : ℝ) (ht : 0 ≤ t) : 0 ≤ covariance μθ H V A t := by
    have hV : V = ∑ i, d i • bond (ends i).1 (ends i).2 := rfl
    have h : ∑ i, d i*bondCov ends (Jt t) e (ends i) = covariance μθ H V A t := by
      unfold covariance
      rw [hE,hE,hE,hV,Finset.mul_sum]
      simp only [mul_smul_comm,expectation_sum,expectation_smul,Finset.mul_sum,
        ← sum_sub_distrib,bondCov,corr,A]
      apply sum_congr rfl
      intro i _
      have hprod : bond e.1 e.2 * (d i • bond (ends i).1 (ends i).2) =
          d i • (bond e.1 e.2 * bond (ends i).1 (ends i).2) := by
        ext θ
        change (bond e.1 e.2 θ)*(d i*(bond (ends i).1 (ends i).2 θ)) =
          d i*((bond e.1 e.2 θ)*(bond (ends i).1 (ends i).2 θ))
        ring
      rw [hprod,expectation_smul]
      ring
    rw [← h]
    exact sum_nonneg fun i _ => mul_nonneg (hd i)
      (bondCov_nonneg ends (Jt t) (fun j => add_nonneg (hJ j) (mul_nonneg ht (hd j))) e (ends i))
  rcases hg.eq_or_lt with rfl | hpos
  · simp
  have hD := expectationHasDerivAt μθ H V A
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope (expectation μθ H V A)
    (covariance μθ H V A) hpos (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => hD s)
  have hsign := hcov t ht.1.le
  rw [hs,sub_zero] at hsign
  have hinc : expectation μθ H V A 0 ≤ expectation μθ H V A g := by
    have hs' := (le_div_iff₀ hpos).mp hsign
    linarith only [hs']
  rw [hE A 0,hE A g] at hinc
  simpa only [Jt,zero_mul,add_zero,A,corr] using hinc

#print axioms corr_increases
end XY
end XYReplica
