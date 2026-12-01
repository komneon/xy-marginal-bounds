import XYReplica
import XYPathSum

/-! One anchored spin in the finite, continuous-angle Gibbs measure. -/

noncomputable section
open MeasureTheory Function Finset Filter
open scoped BigOperators Topology
namespace XYAnchor
open XYResponse XYContour XYMagnetization XYPathSum

def cx (t : ℝ) := Real.cos (2*Real.pi*t)
def sy (t : ℝ) := Real.sin (2*Real.pi*t)
def projected (a b m t : ℝ) := (a*cx t+b*sy t-m)^2

@[fun_prop] private lemma projected_cont (a b m : ℝ) : Continuous (projected a b m) := by
  change Continuous (fun t : ℝ => (a*Real.cos (2*Real.pi*t)+b*Real.sin (2*Real.pi*t)-m)^2)
  fun_prop

private lemma unit_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f unitInterval :=
  h.continuousOn.integrableOn_compact isCompact_Icc

theorem uniformProjection (a b m : ℝ) :
    (∫ t, projected a b m t ∂unitInterval) = (a^2+b^2)/2+m^2 := by
  let F := projected a b m
  have hc : Continuous F := projected_cont a b m
  have hp : Periodic F 1 := by intro t; simp [F,projected,cx,sy,mul_add]
  have hshift (d : ℝ) : (∫ t, F (t+d) ∂unitInterval) = ∫ t, F t ∂unitInterval := by
    simpa using XYReplica.affineUnit F hp hc 1 (by decide) d
  have hi (d : ℝ) : Integrable (fun t => F (t+d)) unitInterval :=
    unit_int (hc.comp (continuous_id.add continuous_const))
  have hval (t : ℝ) : F t + F (t+1/4) + F (t+1/2) + F (t+(-1/4)) =
      2*(a^2+b^2)+4*m^2 := by
    dsimp only [F,projected,cx,sy]
    rw [show 2*Real.pi*(t+1/4)=2*Real.pi*t+Real.pi/2 by ring,
      show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,
      show 2*Real.pi*(t+(-1/4))=2*Real.pi*t-Real.pi/2 by ring]
    simp only [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_add_pi,
      Real.sin_add_pi,Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two]
    calc
      _ = 2*(a^2+b^2)*(Real.sin (2*Real.pi*t)^2+Real.cos (2*Real.pi*t)^2)+4*m^2 := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have hi₀ := unit_int hc
  have h := integral_congr_ae (μ := unitInterval) (Eventually.of_forall hval)
  rw [integral_add (f := fun t => F t+F (t+1/4)+F (t+1/2))
    ((hi₀.add (hi (1/4))).add (hi (1/2))) (hi (-1/4)),
    integral_add (f := fun t => F t+F (t+1/4)) (hi₀.add (hi (1/4))) (hi (1/2)),
    integral_add hi₀ (hi (1/4))] at h
  simp [hshift] at h
  change (∫ t, F t ∂unitInterval) = _
  linarith

/-- After all other angles are fixed, a lower bound for the conditional
density gives a uniform lower bound for the centered projection. -/
theorem weightedProjection (a b m c : ℝ) (hc : 0 ≤ c) (w : ℝ → ℝ)
    (hw : Continuous w) (hn : ∀ t, 0 ≤ w t) (hcomp : ∀ t v, c*w v ≤ w t) :
    c/2*(a^2+b^2)*(∫ v, w v ∂unitInterval) ≤
      ∫ t, projected a b m t*w t ∂unitInterval := by
  let z := ∫ v, w v ∂unitInterval
  let q := projected a b m
  have hz : 0 ≤ z := integral_nonneg hn
  have hpoint (t : ℝ) : c*z ≤ w t := by
    have h := integral_mono ((unit_int hw).const_mul c) (integrable_const (w t)) (hcomp t)
    simpa [z,integral_mul_left] using h
  have cq : Continuous q := projected_cont a b m
  have h := integral_mono ((unit_int cq).mul_const (c*z)) (unit_int (cq.mul hw))
    (fun t => mul_le_mul_of_nonneg_left (hpoint t) (sq_nonneg _ : 0 ≤ q t))
  rw [integral_mul_right] at h
  dsimp only [q] at h
  rw [uniformProjection] at h
  apply le_trans _ h
  change c/2*(a^2+b^2)*z ≤ _
  nlinarith only [mul_nonneg (sq_nonneg m) (mul_nonneg hc hz)]

theorem pathAverage {n D : ℕ} (hD : 0 < D) {b : ℝ} (hb : 0 ≤ b)
    (A : Square n → Square n → ℝ) (h : ∀ x y, A x y ≤ b*envelope D x y) :
    (∑ x, ∑ y, A x y)/(Fintype.card (Square n):ℝ)^2 ≤
       (b*441*(D:ℝ)^2)/(Fintype.card (Square n):ℝ) := by
  let N := (Fintype.card (Square n):ℝ)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Square n))
  have hr (x) : ∑ y, A x y ≤ b*(441*(D:ℝ)^2) := by
    apply (sum_le_sum (s := univ) (fun y _ => h x y)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (rowBound hD x) hb
  have H := sum_le_sum (s := univ) fun x _ => hr x
  simp only [sum_const,card_univ,nsmul_eq_mul] at H
  change _ /N^2 ≤ _ /N
  apply (div_le_div_of_nonneg_right H (sq_nonneg N)).trans_eq
  change N*_ /N^2 = _ /N
  field_simp; ring

theorem vanishing_iff {q r err : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hr : ∀ n, 0 ≤ r n) (hupper : ∀ n, r n ≤ q n)
    (hlower : ∀ n, c*q n ≤ r n + err n) (he : Tendsto err atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 0) ↔ Tendsto r atTop (𝓝 0) := by
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hr hupper
  · intro h
    have hzero : Tendsto (fun n => (r n + err n)/c) atTop (𝓝 0) := by
      simpa using (h.add he).div_const c
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun n => (hr n).trans (hupper n))
    intro n
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm (q n) c] using hlower n)

#print axioms weightedProjection
#print axioms pathAverage
#print axioms vanishing_iff

theorem magnetization_increases {n : ℕ} {E : Type*} [Fintype E]
    (ends : E → Sites n × Sites n) (J d : E → ℝ) (hJ : ∀ i, 0 ≤ J i) (hd : ∀ i, 0 ≤ d i)
    {g : ℝ} (hg : 0 ≤ g) :
    expectation (angleMeasure _) (bondSum ends J) 0 (squaredMag (Sites n)) 0 ≤
    expectation (angleMeasure _) (bondSum ends (fun i => J i+g*d i)) 0 (squaredMag (Sites n)) 0 := by
  simp only [squaredMag,expectation_smul,expectation_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    XYReplica.corr_increases ends J d hJ hd (x,y) hg

#print axioms magnetization_increases

end XYAnchor
