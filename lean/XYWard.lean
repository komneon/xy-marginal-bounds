import XYFlux

/-! Angular Ward identities for the physical XY measure and two separated endpoint probes.
The existing spin coordinates are in turns. A displacement `a` has bond drop
`radians a i j`, so a unit endpoint rotation is one radian. -/

noncomputable section
open MeasureTheory Function Finset Filter Set
open scoped Topology BigOperators
namespace XYWard
open XYResponse XYContour XYReplica
variable {n : ℕ} {E : Type*} [Fintype E]

def move (a θ : State n) (t : ℝ) : State n := fun i => θ i + t*a i
def Slope (a : State n) (F G : State n → ℝ) : Prop :=
  ∀ θ t, HasDerivAt (fun s => F (move a θ s)) (G (move a θ t)) t
def drop (ends : E → Sites n × Sites n) (a : State n) (e : E) :=
  radians a (ends e).1 (ends e).2
def torque (ends : E → Sites n × Sites n) (J d : E → ℝ) (θ : State n) :=
  ∑ e, J e * d e * edgeSin (ends e) θ
def contact (ends : E → Sites n × Sites n) (J d f : E → ℝ) (θ : State n) :=
  ∑ e, J e * d e * f e * edgeCos (ends e) θ

private theorem integralSlopeZero (a : State n) (F G : State n → ℝ)
    (hF : Continuous F) (hG : Continuous G) (hp : periodicCoords F) (hd : Slope a F G) :
    ∫ θ, G θ ∂angleMeasure _ = 0 := by
  let μ := angleMeasure (Sites n)
  let cube := univ.pi fun i : Sites n => Icc (-|a i|) (1 + |a i|)
  have hc : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  have hcub : ∀ᵐ θ ∂μ, ∀ i, θ i ∈ Icc (0:ℝ) 1 :=
    Filter.eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Sites n => XYResponse.unitInterval) (i := i)).eventually
        (ae_restrict_mem measurableSet_Icc : ∀ᵐ s : ℝ ∂XYResponse.unitInterval, s ∈ Icc (0:ℝ) 1)
  have hloc : ∀ᵐ θ ∂μ, ∀ s ∈ Metric.ball (0:ℝ) 1, ‖G (move a θ s)‖ ≤ K := by
    filter_upwards [hcub] with θ hθ s hs
    apply hK
    intro i _
    have hsi : |s| ≤ 1 := (by simpa [Metric.mem_ball,Real.dist_eq] using hs : |s| < 1).le
    have h := abs_le.mp ((abs_mul s (a i)).le.trans
      (by simpa using mul_le_mul_of_nonneg_right hsi (abs_nonneg (a i))))
    exact ⟨by dsimp [move]; linarith [(hθ i).1,h.1],
      by dsimp [move]; linarith [(hθ i).2,h.2]⟩
  have cm (s : ℝ) : Continuous (fun θ => move a θ s) :=
    continuous_pi fun i => (continuous_apply i).add continuous_const
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ => F (move a θ s)) (F' := fun s θ => G (move a θ s))
    (μ := μ) (bound := fun _ => K) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun s => (hF.comp (cm s)).aestronglyMeasurable)
    (continuous_integrable_angles (hF.comp (cm 0)))
    (hG.comp (cm 0)).aestronglyMeasurable hloc (integrable_const K)
    (Eventually.of_forall fun θ s _ => hd θ s)).2
  have heq (s : ℝ) : (∫ θ, F (move a θ s) ∂μ) = ∫ θ, F θ ∂μ := by
    simpa only [move,Int.cast_one,one_mul] using integralAffine F hF hp 1 (by decide) (fun i => s*a i)
  rw [funext heq] at hdiff
  have hz (θ : State n) : move a θ 0 = θ := by funext i; simp [move]
  simpa only [hz,μ] using hdiff.unique (hasDerivAt_const 0 _)

private lemma radMove (a θ : State n) (s : ℝ) (e : Sites n × Sites n) :
    radians (move a θ s) e.1 e.2 = radians θ e.1 e.2 + s*radians a e.1 e.2 := by
  dsimp [move,radians]; ring

private lemma radDeriv (a θ : State n) (e : Sites n × Sites n) (t : ℝ) :
    HasDerivAt (fun s => radians (move a θ s) e.1 e.2) (radians a e.1 e.2) t := by
  simp_rw [radMove]
  simpa using (hasDerivAt_const t (radians θ e.1 e.2)).add ((hasDerivAt_id t).mul_const (radians a e.1 e.2))

private lemma sinSlope (a : State n) (e : Sites n × Sites n) :
    Slope a (edgeSin e) (fun θ => edgeCos e θ * radians a e.1 e.2) := fun θ t => (radDeriv a θ e t).sin
private lemma cosSlope (a : State n) (e : Sites n × Sites n) :
    Slope a (edgeCos e) (fun θ => -edgeSin e θ * radians a e.1 e.2) := fun θ t => (radDeriv a θ e t).cos

private lemma densitySlope (ends : E → Sites n × Sites n) (J : E → ℝ) (a : State n) :
    Slope a (fun θ => Real.exp (bondSum ends J θ))
      (fun θ => Real.exp (bondSum ends J θ) * (-torque ends J (drop ends a) θ)) := by
  intro θ t
  apply HasDerivAt.exp
  simp_rw [bondSum_eval]
  have h := HasDerivAt.sum (u := (Finset.univ : Finset E))
    (fun e _ => (cosSlope a (ends e) θ t).const_mul (J e))
  convert h using 1
  simp only [torque,← sum_neg_distrib,drop]
  apply sum_congr rfl
  intro e _
  ring

private lemma cosPeriod (e : Sites n × Sites n) : periodicCoords (edgeCos e) := by
  intro i θ
  exact XYConnectivity.edgePeriodic (F := fun x : ℝ => Real.cos (2*Real.pi*x))
    (fun x => by simp [mul_add]) i θ e.1 e.2
private lemma sinPeriod (e : Sites n × Sites n) : periodicCoords (edgeSin e) := by
  intro i θ
  exact XYConnectivity.edgePeriodic (F := fun x : ℝ => Real.sin (2*Real.pi*x))
    (fun x => by simp [mul_add]) i θ e.1 e.2
private lemma torquePeriod (ends : E → Sites n × Sites n) (J d : E → ℝ) :
    periodicCoords (torque ends J d) := by
  intro i θ
  exact sum_congr rfl fun e _ => congrArg (fun z => J e*d e*z) (sinPeriod (ends e) i θ)

/-- Integration by parts for an arbitrary differentiable periodic probe in the
actual continuous-spin Gibbs weight. The charge and the graph are unrestricted. -/
theorem wardIntegral (ends : E → Sites n × Sites n) (J : E → ℝ) (a : State n)
    (F G : State n → ℝ) (hF : Continuous F) (hG : Continuous G) (hP : periodicCoords F)
    (hD : Slope a F G) :
    (∫ θ, (G θ-F θ*torque ends J (drop ends a) θ)*Real.exp (bondSum ends J θ) ∂angleMeasure _) = 0 := by
  let W := fun θ => Real.exp (bondSum ends J θ)
  have cw : Continuous W := Real.continuous_exp.comp (bondSum ends J).continuous
  apply integralSlopeZero a (fun θ => F θ*W θ) _ (hF.mul cw)
  · exact (hG.sub (hF.mul (by unfold torque edgeSin radians; fun_prop))).mul cw
  · intro i θ
    change F _ * W _ = F θ * W θ
    rw [hP i θ]
    apply congrArg (fun z => F θ*Real.exp z)
    simp only [bondSum_eval]
    exact sum_congr rfl fun e _ => congrArg (fun z => J e*z) (cosPeriod (ends e) i θ)
  · intro θ t
    convert (hD θ t).mul (densitySlope ends J a θ t) using 1
    dsimp only [W]
    ring

private lemma torqueSlope (ends : E → Sites n × Sites n) (J d : E → ℝ) (a : State n) :
    Slope a (torque ends J d) (contact ends J d (drop ends a)) := by
  intro θ t
  have h := HasDerivAt.sum (u := (Finset.univ : Finset E))
    (fun e _ => (sinSlope a (ends e) θ t).const_mul (J e*d e))
  convert h using 1
  unfold contact
  apply sum_congr rfl
  intro e _
  dsimp only [drop]
  ring

private lemma contact_zero (ends : E → Sites n × Sites n) (J d f : E → ℝ)
    (h : ∀ e, d e*f e = 0) (θ : State n) : contact ends J d f θ = 0 := by
  apply sum_eq_zero
  intro e _
  change J e*d e*f e*edgeCos (ends e) θ = 0
  rw [mul_assoc (J e) (d e) (f e), h e, mul_zero, zero_mul]

private lemma periodicMul {F G : State n → ℝ} (h : periodicCoords F) (k : periodicCoords G) :
    periodicCoords (fun θ => F θ*G θ) := fun i θ => congrArg₂ (·*·) (h i θ) (k i θ)
private lemma periodicSub {F G : State n → ℝ} (h : periodicCoords F) (k : periodicCoords G) :
    periodicCoords (fun θ => F θ-G θ) := fun i θ => congrArg₂ (·-·) (h i θ) (k i θ)

/-- Exact two-endpoint reconstruction in the unnormalized physical integral.
Both probes have positive bumps at their own sites. The masks have no derivative
under the opposite rotation, while the full Hamiltonian may couple the supports. -/
theorem twoEndpointIdentity (ends : E → Sites n × Sites n) (J m p : E → ℝ)
    (a b : State n) (xy : Sites n × Sites n)
    (ha : radians a xy.1 xy.2 = 1) (hb : radians b xy.1 xy.2 = -1)
    (hm : ∀ e, m e*drop ends b e = 0) (hp : ∀ e, p e*drop ends a e = 0) :
    let F := edgeCos xy
    let S := edgeSin xy
    let M := torque ends J m
    let N := torque ends J p
    let X := fun θ => torque ends J (drop ends a) θ-M θ
    let Y := fun θ => torque ends J (drop ends b) θ-N θ
    let H := contact ends J (drop ends a) (drop ends b)
    ∫ θ, (F θ - (S θ*(M θ-N θ) - F θ*M θ*N θ) - F θ*(X θ*Y θ-H θ)) *
      Real.exp (bondSum ends J θ) ∂angleMeasure _ = 0 := by
  let F := edgeCos xy
  let S := edgeSin xy
  let A := torque ends J (drop ends a)
  let B := torque ends J (drop ends b)
  let M := torque ends J m
  let N := torque ends J p
  let X := fun θ => A θ-M θ
  let Y := fun θ => B θ-N θ
  let H := contact ends J (drop ends a) (drop ends b)
  let W := fun θ => Real.exp (bondSum ends J θ)
  have cF : Continuous F := by change Continuous (fun θ : State n => Real.cos (2*Real.pi*(θ xy.1-θ xy.2))); fun_prop
  have cS : Continuous S := by change Continuous (fun θ : State n => Real.sin (2*Real.pi*(θ xy.1-θ xy.2))); fun_prop
  have ct (d : E → ℝ) : Continuous (torque ends J d) := by unfold torque edgeSin radians; fun_prop
  have cA : Continuous A := ct _
  have cB : Continuous B := ct _
  have cM : Continuous M := ct _
  have cN : Continuous N := ct _
  have cX : Continuous X := cA.sub cM
  have cH : Continuous H := by change Continuous (fun θ : State n =>
      ∑ e, J e*drop ends a e*drop ends b e*Real.cos (2*Real.pi*(θ (ends e).1-θ (ends e).2))); fun_prop
  have cW : Continuous W := Real.continuous_exp.comp (bondSum ends J).continuous
  have hX : Slope b X H := by
    intro θ t
    have h := (torqueSlope ends J (drop ends a) b θ t).sub (torqueSlope ends J m b θ t)
    simpa only [contact_zero ends J m (drop ends b) hm,sub_zero] using h
  have hN : Slope a N (fun _ => 0) := by
    intro θ t
    simpa only [contact_zero ends J p (drop ends a) hp] using torqueSlope ends J p a θ t
  let f₁ := fun θ => F θ - S θ*A θ
  let f₂ := fun θ => S θ*X θ + F θ*H θ - (F θ*X θ)*B θ
  let f₃ := fun θ => (-S θ)*N θ - (F θ*N θ)*A θ
  have h₁ : (∫ θ, f₁ θ*W θ ∂angleMeasure _) = 0 := wardIntegral ends J a S F cS cF (sinPeriod xy)
    (fun θ t => by simpa only [ha,mul_one] using sinSlope a xy θ t)
  have h₂ : (∫ θ, f₂ θ*W θ ∂angleMeasure _) = 0 :=
    wardIntegral ends J b (fun θ => F θ*X θ) (fun θ => S θ*X θ+F θ*H θ) (cF.mul cX)
      ((cS.mul cX).add (cF.mul cH))
      (periodicMul (cosPeriod xy) (periodicSub (torquePeriod ends J _) (torquePeriod ends J m)))
      (fun θ t => by simpa only [hb,mul_neg_one,neg_neg] using (cosSlope b xy θ t).mul (hX θ t))
  have h₃ : (∫ θ, f₃ θ*W θ ∂angleMeasure _) = 0 :=
    wardIntegral ends J a (fun θ => F θ*N θ) (fun θ => (-S θ)*N θ) (cF.mul cN)
      (cS.neg.mul cN) (periodicMul (cosPeriod xy) (torquePeriod ends J p))
      (fun θ t => by simpa only [ha,mul_one,mul_zero,add_zero] using (cosSlope a xy θ t).mul (hN θ t))
  have i₁ := continuous_integrable_angles ((cF.sub (cS.mul cA)).mul cW)
  have i₂ := continuous_integrable_angles ((((cS.mul cX).add (cF.mul cH)).sub ((cF.mul cX).mul cB)).mul cW)
  have i₃ := continuous_integrable_angles (((cS.neg.mul cN).sub ((cF.mul cN).mul cA)).mul cW)
  change Integrable (fun θ => f₁ θ*W θ) (angleMeasure _) at i₁
  change Integrable (fun θ => f₂ θ*W θ) (angleMeasure _) at i₂
  change Integrable (fun θ => f₃ θ*W θ) (angleMeasure _) at i₃
  have i₁₂ : Integrable (fun θ => f₁ θ*W θ + f₂ θ*W θ) (angleMeasure _) := i₁.add i₂
  change (∫ θ, (F θ-(S θ*(M θ-N θ)-F θ*M θ*N θ)-F θ*(X θ*Y θ-H θ))*W θ ∂angleMeasure _) = 0
  calc
    _ = ∫ θ, (f₁ θ*W θ+f₂ θ*W θ)-f₃ θ*W θ ∂angleMeasure _ := by
      apply integral_congr_ae (Eventually.of_forall ?_)
      intro θ
      dsimp only [f₁,f₂,f₃,X,Y]
      ring
    _ = 0 := by
      rw [integral_sub i₁₂ i₃,integral_add i₁ i₂,h₁,h₂,h₃]
      ring

/-- A second-moment estimate for the signed remainder on a probability space. -/
theorem remainderBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F X Y H : Ω → ℝ) {eX eY cap : ℝ}
    (hF : ∀ θ, |F θ| ≤ 1) (hH : ∀ θ, |H θ| ≤ cap)
    (iX : Integrable (fun θ => X θ^2) μ) (iY : Integrable (fun θ => Y θ^2) μ)
    (hX : (∫ θ, X θ^2 ∂μ) ≤ eX) (hY : (∫ θ, Y θ^2 ∂μ) ≤ eY) :
    |∫ θ, F θ*(X θ*Y θ-H θ) ∂μ| ≤ (eX+eY)/2 + cap := by
  let G := fun θ => (X θ^2 + Y θ^2)/2
  have iG : Integrable G μ := (iX.add iY).div_const 2
  have hbound (θ) : ‖F θ*(X θ*Y θ-H θ)‖ ≤ G θ+cap := by
    rw [Real.norm_eq_abs, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hF θ)).trans
    apply (abs_sub ..).trans
    apply add_le_add _ (hH θ)
    rw [abs_mul]
    dsimp [G]
    nlinarith only [sq_nonneg (|X θ|-|Y θ|), sq_abs (X θ), sq_abs (Y θ)]
  have L := norm_integral_le_of_norm_le (iG.add (integrable_const cap)) (Eventually.of_forall hbound)
  change |∫ θ, F θ*(X θ*Y θ-H θ) ∂μ| ≤ ∫ θ, G θ+cap ∂μ at L
  rw [integral_add iG (integrable_const cap)] at L
  simp at L
  have hgi : (∫ θ, G θ ∂μ) = ((∫ θ, X θ^2 ∂μ)+(∫ θ, Y θ^2 ∂μ))/2 := by
    simp only [G, div_eq_mul_inv, integral_mul_right, integral_add iX iY]
  linarith only [L,hgi,hX,hY]

/-- Mean-square reconstruction of a two-component vector from bounds on its pair
moments. The exceptional-neighbour count is fixed by translation on a torus. -/
theorem meanSquareFromPairs {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) (f g : ι → Ω → ℝ) (near : ι → Finset ι) (count : ℕ)
    (hc : ∀ i, (near i).card = count) (u v : ℝ)
    (hi : ∀ i j, Integrable (fun θ => f i θ*f j θ+g i θ*g j θ) μ)
    (hn : ∀ i j, j ∈ near i → (∫ θ, f i θ*f j θ+g i θ*g j θ ∂μ) ≤ u)
    (hf : ∀ i j, j ∉ near i → (∫ θ, f i θ*f j θ+g i θ*g j θ ∂μ) ≤ v) :
    let N : ℝ := Fintype.card ι
    (∫ θ, (∑ i, f i θ)^2 + (∑ i, g i θ)^2 ∂μ)/N^2 ≤
      ((count:ℝ)*u+(N-count)*v)/N := by
  classical
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let D := fun i j θ => f i θ*f j θ+g i θ*g j θ
  let C := fun i j => ∫ θ, D i j θ ∂μ
  have hpoint (θ) : (∑ i, f i θ)^2 + (∑ i, g i θ)^2 = ∑ i, ∑ j, D i j θ := by
    simp only [D,sum_add_distrib,← mul_sum,← sum_mul,pow_two]
  have hrowint (i) : Integrable (fun θ => ∑ j, D i j θ) μ :=
    integrable_finset_sum _ (fun j _ => hi i j)
  have hmean : (∫ θ, (∑ i, f i θ)^2 + (∑ i, g i θ)^2 ∂μ) = ∑ i, ∑ j, C i j := by
    simp_rw [hpoint]
    rw [integral_finset_sum _ (fun i _ => hrowint i)]
    exact sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hi i j)
  have hrow (i) : ∑ j, C i j ≤ (count:ℝ)*(u-v)+N*v := calc
    _ ≤ ∑ j, ((if j ∈ near i then u-v else 0)+v) := by
      apply sum_le_sum
      intro j _
      by_cases h : j ∈ near i
      · simpa [h] using hn i j h
      · simpa [h] using hf i j h
    _ = _ := by simp [N,sum_add_distrib,hc]
  have htot := sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hrow i)
  change _ / N^2 ≤ ((count:ℝ)*u+(N-count)*v)/N
  rw [hmean]
  calc
    _ ≤ (N*((count:ℝ)*(u-v)+N*v))/N^2 :=
      div_le_div_of_nonneg_right (by simpa [N, mul_add] using htot) (sq_nonneg N)
    _ = _ := by field_simp [hN.ne']; ring

#print axioms wardIntegral
#print axioms twoEndpointIdentity
#print axioms remainderBound
#print axioms meanSquareFromPairs
end XYWard
