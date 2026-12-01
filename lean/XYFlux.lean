import XYFourier

/-! Signed flux carried by a prescribed set of bonds of a finite XY model.
The unnormalized source measure is divided by the physical partition function. -/

noncomputable section
open MeasureTheory Function Finset Filter
open scoped BigOperators Topology
namespace XYFlux
open XYResponse XYContour XYCurrent XYFourier XYMarked XYAnchor
variable {n : ℕ} {E : Type*} [Fintype E]

def orient (d : E → ℝ) (a : E × Bool) := if a.2 then d a.1 else -d a.1
def work (d : E → ℝ) (k : E × Bool → ℕ) := ∑ a, (k a:ℝ)*orient d a
def cost (J d : E → ℝ) := ∑ e, J e*(Real.cosh (d e)-1)
private def tilted (J d : E → ℝ) (a : E × Bool) := arcActivity J a*Real.exp (orient d a)

theorem gradientWork (ends : E → Sites n × Sites n) (a : Sites n → ℝ) (k : E × Bool → ℕ) :
    work (fun e => a (ends e).1 - a (ends e).2) k = linearAngle (charge (directed ends) k) a := by
  rw [linear_charge,work]
  apply sum_congr rfl
  rintro ⟨e,b⟩ _
  cases b <;> simp [orient,directed,sub_eq_add_neg,add_comm]

theorem work_add (d f : E → ℝ) (k : E × Bool → ℕ) :
    work (fun e => d e + f e) k = work d k + work f k := by
  rw [work,work,work,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨e,b⟩ _
  cases b <;> simp [orient,mul_add,add_comm]

theorem work_scale (t : ℝ) (d : E → ℝ) (k : E × Bool → ℕ) :
    work (fun e => t*d e) k = t*work d k := by
  rw [work,work,mul_sum]
  apply sum_congr rfl
  rintro ⟨e,b⟩ _
  cases b <;> simp [orient] <;> ring

private lemma activity_tilt (J d : E → ℝ) (k : E × Bool → ℕ) :
    activity (tilted J d) k = activity (arcActivity J) k*Real.exp (work d k) := by
  rw [work,Real.exp_sum,activity,activity,← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  rw [Real.exp_nat_mul]
  simp only [tilted,mul_pow]; ring

private lemma generator_le (ends : E → Sites n × Sites n) (J d : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (q : Sites n → ℤ) (θ : Sites n → ℝ) :
    generator (directed ends) (tilted J d) q θ ≤
      Real.exp (cost J d)*Real.exp (bondSum ends J θ) := by
  let U := fun a : E × Bool => (tilted J d a:ℂ)*
    circle (θ (directed ends a).1-θ (directed ends a).2)
  have hRe : (∑ a, U a).re = ∑ i, J i*Real.cosh (d i)*Real.cos (radians θ (ends i).1 (ends i).2) := by
    rw [Fintype.sum_prod_type,Complex.re_sum]
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool,Complex.add_re]
    simp only [U,Complex.re_ofReal_mul,circle_re,tilted,orient,arcActivity,directed,if_true,
      Bool.false_eq_true,if_false,Prod.swap]
    rw [show θ (ends e).2-θ (ends e).1 = -(θ (ends e).1-θ (ends e).2) by ring]
    simp only [cx,mul_neg,Real.cos_neg,radians,Real.cosh_eq]
    ring
  have hcost : (∑ a, U a).re ≤ cost J d+bondSum ends J θ := by
    rw [hRe,cost,bondSum_eval,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have h := mul_le_mul_of_nonneg_right (Real.cos_le_one (radians θ (ends e).1 (ends e).2))
      (mul_nonneg (hJ e) (sub_nonneg.mpr (Real.one_le_cosh (d e))))
    linarith only [h]
  unfold generator
  change (circle _ * ∏ a, Complex.exp (U a)).re ≤ _
  rw [← Complex.exp_sum,← Real.exp_add]
  apply (le_abs_self _).trans ((Complex.abs_re_le_abs _).trans ?_)
  change ‖circle _ * Complex.exp (∑ a, U a)‖ ≤ _
  rw [norm_mul,circle_norm,one_mul,Complex.norm_eq_abs,Complex.abs_exp]
  exact Real.exp_le_exp.mpr hcost

private theorem tilted_le (ends : E → Sites n × Sites n) (J d : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) (s : Finset ((E × Bool) → ℕ)) (hq : ∀ k ∈ s, charge (directed ends) k = q) :
    (∑ k ∈ s, activity (tilted J d) k) ≤ Real.exp (cost J d)*partition ends J := by
  classical
  let a := tilted J d
  have ha (j : E × Bool) : 0 ≤ a j := mul_nonneg (div_nonneg (hJ j.1) (by norm_num)) (Real.exp_pos _).le
  let w := fun k => if charge (directed ends) k = q then activity a k else 0
  have hw (k) : 0 ≤ w k := by dsimp only [w]; split <;> first | exact activity_nonneg ha k | exact le_rfl
  have hsum : ∑ k ∈ s, activity a k ≤ ∫ θ, generator (directed ends) a q θ ∂angleMeasure _ := by
    rw [show (∑ k ∈ s, activity a k) = ∑ k ∈ s, w k from sum_congr rfl fun k hk => (if_pos (hq k hk)).symm]
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (arcExpansion (directed ends) a ha q)
    exact (eventually_subset_box s).mono fun N hN => sum_le_sum_of_subset_of_nonneg hN (fun k _ _ => hw k)
  have hI : (∫ θ, generator (directed ends) a q θ ∂angleMeasure _) ≤
      Real.exp (cost J d)*partition ends J := by
    rw [partition_formula,← integral_mul_left]
    have hgen : Continuous (fun θ => generator (directed ends) a q θ) := by
      dsimp [generator,XYFourier.circle,linearAngle]; fun_prop
    apply integral_mono (continuous_integrable_angles hgen)
      (continuous_integrable_angles (continuous_const.mul (Real.continuous_exp.comp (bondSum ends J).continuous)))
      (generator_le ends J d hJ q)
  exact hsum.trans hI

private lemma fullSum {ι : Type*} (P : ι → Prop) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) {B : ℝ}
    (hB : ∀ s : Finset ι, (∀ k ∈ s, P k) → (∑ k ∈ s, w k) ≤ B) :
    Summable (fun k : {k // P k} => w k.val) ∧ (∑' k : {k // P k}, w k.val) ≤ B := by
  have hf (s : Finset {k // P k}) : (∑ k ∈ s, w k.val) ≤ B := by
    let e : {k // P k} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    have h := hB (s.map e) (by
      intro k hk
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk
      exact a.property)
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, e] using h
  have hs := summable_of_sum_le (fun k : {k // P k} => hw k.val) hf
  exact ⟨hs, tsum_le_of_sum_le hs hf⟩

/-- The full exponential moment in the physical source measure, normalized by Z₀. -/
theorem fluxMoment (ends : E → Sites n × Sites n) (J d : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) :
    let w := fun k : {k // charge (directed ends) k = q} =>
      activity (arcActivity J) k.val * Real.exp (work d k.val) / partition ends J
    Summable w ∧ (∑' k, w k) ≤ Real.exp (cost J d) := by
  let w := fun k => activity (arcActivity J) k * Real.exp (work d k) / partition ends J
  have hpos : 0 < partition ends J := partition_pos _ _ _ _
  apply fullSum (fun k => charge (directed ends) k = q) w
  · intro k
    exact div_nonneg (mul_nonneg (activity_nonneg (fun a => div_nonneg (hJ a.1) (by norm_num)) k)
      (Real.exp_pos _).le) hpos.le
  · intro s hs
    simp only [w, ← activity_tilt, ← sum_div]
    exact (div_le_iff₀ hpos).mpr (tilted_le ends J d hJ q s hs)

theorem finiteFluxTail (ends : E → Sites n × Sites n) (J d : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) (s : Finset ((E × Bool) → ℕ)) {u : ℝ}
    (hq : ∀ k ∈ s, charge (directed ends) k = q) (hflow : ∀ k ∈ s, u ≤ work d k) :
    (∑ k ∈ s, activity (arcActivity J) k)/partition ends J ≤ Real.exp (cost J d-u) := by
  have hpos (j : E × Bool) : 0 ≤ arcActivity J j := div_nonneg (hJ j.1) (by norm_num)
  have hfirst : (∑ k ∈ s, activity (arcActivity J) k)*Real.exp u ≤ ∑ k ∈ s, activity (tilted J d) k := by
    rw [sum_mul]
    exact sum_le_sum fun k hk => (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hflow k hk))
      (activity_nonneg hpos k)).trans_eq (activity_tilt J d k).symm
  apply (div_le_iff₀ (partition_pos _ _ _ _ : 0 < partition ends J)).mpr
  rw [Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  exact hfirst.trans (tilted_le ends J d hJ q s hq)

private lemma cosh_quadratic {u : ℝ} (hu : |u| ≤ 1) : Real.cosh u-1 ≤ u^2 := by
  have hp := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hu)
  have hn := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by simpa only [abs_neg] using hu : |-u| ≤ 1))
  rw [Real.cosh_eq]
  nlinarith only [hp,hn]

theorem quadraticTail (ends : E → Sites n × Sites n) (J d : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) (s : Finset ((E × Bool) → ℕ)) {t eps H A : ℝ}
    (ht : 0 ≤ t) (hH : 0 ≤ H) (hscale : 16*A*t ≤ eps) (hmax : ∀ e, |t*d e| ≤ 1)
    (henergy : ∑ e, J e*(d e)^2 ≤ 8*A*H)
    (hq : ∀ k ∈ s, charge (directed ends) k = q) (hflow : ∀ k ∈ s, eps*H ≤ work d k) :
    (∑ k ∈ s, activity (arcActivity J) k)/partition ends J ≤ Real.exp (-(eps*t/2)*H) := by
  have hc : cost J (fun e => t*d e) ≤ t^2*(8*A*H) := by
    unfold cost
    calc
      _ ≤ ∑ e, J e*(t*d e)^2 := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (cosh_quadratic (hmax e)) (hJ e)
      _ = t^2*(∑ e, J e*(d e)^2) := by rw [mul_sum]; apply sum_congr rfl; intro e _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (sq_nonneg t)
  apply (finiteFluxTail ends J (fun e => t*d e) hJ q s hq (fun k hk =>
    (mul_le_mul_of_nonneg_left (hflow k hk) ht).trans_eq (work_scale ..).symm)).trans
  apply Real.exp_le_exp.mpr
  nlinarith only [hc,mul_le_mul_of_nonneg_right hscale (mul_nonneg ht hH)]

/-- Net work on the two bond classes adds to the potential drop at the sources. -/
theorem splitConservation (ends : E → Sites n × Sites n) (a : Sites n → ℝ) (d f : E → ℝ)
    (h : ∀ e, d e + f e = a (ends e).1 - a (ends e).2) (x y : Sites n)
    (k : E × Bool → ℕ) (hq : charge (directed ends) k = dipole x y) :
    work d k + work f k = a x - a y := by
  rw [← work_add, show (fun e => d e + f e) = _ from funext h, gradientWork, hq]
  simp [linearAngle, dipole, sub_mul, sum_sub_distrib, ite_mul]

/-- Both tails of the complementary bond flux, for the full infinite current sum on a finite graph. -/
theorem complementaryFluxTail (ends : E → Sites n × Sites n) (J d f : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (a : Sites n → ℝ) (x y : Sites n) {t eps H A : ℝ} (hdrop : a x - a y = H)
    (hsplit : ∀ e, d e + f e = a (ends e).1 - a (ends e).2)
    (ht : 0 ≤ t) (hH : 0 ≤ H) (hscale : 16*A*t ≤ eps) (hmax : ∀ e, |t*d e| ≤ 1)
    (henergy : ∑ e, J e*(d e)^2 ≤ 8*A*H) :
    let w := fun k : {k // charge (directed ends) k = dipole x y ∧ eps*H ≤ |work f k-H|} =>
      activity (arcActivity J) k.val / partition ends J
    Summable w ∧ (∑' k, w k) ≤ 2 * Real.exp (-(eps*t/2)*H) := by
  classical
  apply fullSum (fun k => charge (directed ends) k = dipole x y ∧ eps*H ≤ |work f k-H|)
    (fun k => activity (arcActivity J) k / partition ends J)
  · intro k
    exact div_nonneg (activity_nonneg (fun j => div_nonneg (hJ j.1) (by norm_num)) k)
      (partition_pos _ _ _ _).le
  · intro s hs
    let P := fun k => eps*H ≤ work d k
    have hp := quadraticTail ends J d hJ (dipole x y) (s.filter P) ht hH hscale hmax henergy
      (fun k hk => (hs k (mem_filter.mp hk).1).1) (fun _ hk => (mem_filter.mp hk).2)
    have hn := quadraticTail ends J (fun e => (-1)*d e) hJ (dipole x y) (s.filter (fun k => ¬ P k))
      ht hH hscale (fun e => by simpa using hmax e) (by simpa using henergy)
      (fun k hk => (hs k (mem_filter.mp hk).1).1) (by
        intro k hk
        obtain ⟨hk₀, hk₁⟩ := mem_filter.mp hk
        obtain ⟨hq, hf⟩ := hs k hk₀
        have heq := (splitConservation ends a d f hsplit x y k hq).trans hdrop
        rw [show work f k - H = -(work d k) by linarith only [heq], abs_neg] at hf
        rw [work_scale, neg_one_mul]
        exact (le_abs.mp hf).resolve_left hk₁)
    rw [← sum_div, ← sum_filter_add_sum_filter_not s P, add_div, two_mul]
    exact add_le_add hp hn

/-- Probability weight of seeing any occupied arc in a prescribed finite set, with arbitrary sources. -/
theorem occupiedArcUnion (ends : E → Sites n × Sites n) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (q : Sites n → ℤ) (B : Finset (E × Bool)) :
    let w := fun k : {k // charge (directed ends) k = q ∧ ∃ i ∈ B, 0 < k i} =>
      activity (arcActivity J) k.val / partition ends J
    Summable w ∧ (∑' k, w k) ≤ ∑ i ∈ B, arcActivity J i := by
  classical
  let w := fun k => activity (arcActivity J) k / partition ends J
  have hw (k) : 0 ≤ w k :=
    div_nonneg (activity_nonneg (fun j => div_nonneg (hJ j.1) (by norm_num)) k)
      (partition_pos _ _ _ _).le
  apply fullSum (fun k => charge (directed ends) k = q ∧ ∃ i ∈ B, 0 < k i) w hw
  intro s hs
  calc
    _ ≤ ∑ k ∈ s, ∑ i ∈ B, if 0 < k i then w k else 0 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨i, hi, ho⟩ := (hs k hk).2
      calc
        w k = (if 0 < k i then w k else 0) := (if_pos ho).symm
        _ ≤ _ := single_le_sum (f := fun j => if 0 < k j then w k else 0)
          (fun j _ => by by_cases hj : 0 < k j <;> simp [hj, hw k]) hi
    _ = ∑ i ∈ B, ∑ k ∈ s.filter (fun k => 0 < k i), w k := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (sum_filter ..).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h := physicalMarkedCurrents ends J hJ q {i} (s.filter (fun k => 0 < k i))
        (fun k hk => (hs k (mem_filter.mp hk).1).1) (by
          intro k hk j hj
          obtain rfl := mem_singleton.mp hj
          exact (mem_filter.mp hk).2)
      simpa only [w, ← sum_div, prod_singleton] using h

private lemma finitePortion {ι : Type*} (P : ι → Prop) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    {M : ℝ} (hM : Summable (fun k : {k // P k} => w k.val) ∧ (∑' k : {k // P k}, w k.val) ≤ M)
    (s : Finset ι) (hs : ∀ k ∈ s, P k) : (∑ k ∈ s, w k) ≤ M := by
  classical
  rw [← sum_subtype_of_mem w hs]
  exact (sum_le_tsum (s.subtype P) (fun k _ => hw k.val) hM.1).trans hM.2

/-- Remove an additional set of undirected bonds from the flux observable. Its full
source-weight cost is bounded by the sum of the removed physical couplings. -/
theorem windowFluxTail [DecidableEq E] (ends : E → Sites n × Sites n) (J d f : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (D : Finset E) (a : Sites n → ℝ) (x y : Sites n) {t eps H A : ℝ}
    (hdrop : a x - a y = H) (hsplit : ∀ e, d e + f e = a (ends e).1 - a (ends e).2)
    (ht : 0 ≤ t) (hH : 0 ≤ H) (hscale : 16*A*t ≤ eps) (hmax : ∀ e, |t*d e| ≤ 1)
    (henergy : ∑ e, J e*(d e)^2 ≤ 8*A*H) :
    let m := fun e => if e ∈ D then 0 else f e
    let w := fun k : {k // charge (directed ends) k = dipole x y ∧ eps*H ≤ |work m k-H|} =>
      activity (arcActivity J) k.val / partition ends J
    Summable w ∧ (∑' k, w k) ≤ 2 * Real.exp (-(eps*t/2)*H) + ∑ e ∈ D, J e := by
  classical
  let m := fun e => if e ∈ D then 0 else f e
  let w := fun k => activity (arcActivity J) k / partition ends J
  let B := D ×ˢ (univ : Finset Bool)
  let hit := fun k : E × Bool → ℕ => ∃ i ∈ B, 0 < k i
  have hw (k) : 0 ≤ w k :=
    div_nonneg (activity_nonneg (fun j => div_nonneg (hJ j.1) (by norm_num)) k) (partition_pos _ _ _ _).le
  have hsame (k) (hh : ¬ hit k) : work f k = work m k := by
    unfold work
    apply sum_congr rfl
    rintro ⟨e,i⟩ _
    by_cases he : e ∈ D
    · have hz : k (e,i) = 0 := Nat.eq_zero_of_not_pos (fun hp => hh ⟨(e,i), by simp [B,he], hp⟩)
      simp [hz]
    · simp [orient,m,he]
  have htotal : (∑ i ∈ B, arcActivity J i) = ∑ e ∈ D, J e := by
    rw [Finset.sum_product]
    exact sum_congr rfl fun e _ => by rw [Fintype.sum_bool]; simp [arcActivity]
  have hocc := occupiedArcUnion ends J hJ (dipole x y) B
  have hflux := complementaryFluxTail ends J d f hJ a x y hdrop hsplit ht hH hscale hmax henergy
  apply fullSum (fun k => charge (directed ends) k = dipole x y ∧ eps*H ≤ |work m k-H|) w hw
  intro s hs
  have hhit := finitePortion (fun k => charge (directed ends) k = dipole x y ∧ hit k) w hw hocc
    (s.filter hit) (fun k hk => ⟨(hs k (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩)
  have hmiss := finitePortion (fun k => charge (directed ends) k = dipole x y ∧ eps*H ≤ |work f k-H|)
    w hw hflux (s.filter (fun k => ¬ hit k)) (by
      intro k hk
      obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
      rw [hsame k hk₂]
      exact hs k hk₁)
  rw [← sum_filter_add_sum_filter_not s hit, add_comm]
  exact add_le_add hmiss (hhit.trans_eq htotal)

#print axioms gradientWork
#print axioms fluxMoment
#print axioms finiteFluxTail
#print axioms quadraticTail
#print axioms complementaryFluxTail
#print axioms occupiedArcUnion
#print axioms windowFluxTail
end XYFlux
