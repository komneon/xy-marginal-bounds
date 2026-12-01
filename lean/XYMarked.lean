import XYConnectivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring

/-! Positive replica coefficients of a finite collection of real, bounded
bond observables. Marking distinct occupied bonds costs their couplings,
with the full partition function kept in the normalization. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators Topology
namespace XYMarked

variable {E Ω : Type*} [Fintype E] [MeasurableSpace Ω]

def activity (a : E → ℝ) (k : E → ℕ) : ℝ := ∏ i, (a i)^(k i) / (k i).factorial

def basis (c : E → Ω → ℝ) (k : E → ℕ) (x : Ω) : ℝ := ∏ i, (c i x)^(k i)

def coeff (μ : Measure Ω) (c : E → Ω → ℝ) (F : Ω → ℝ) (k : E → ℕ) : ℝ :=
  ∫ x, F x * basis c k x ∂μ

def density (a : E → ℝ) (c : E → Ω → ℝ) (p : Ω × Ω) : ℝ :=
  Real.exp (∑ i, a i * c i p.1 * c i p.2)

def replicaZ (μ : Measure Ω) (a : E → ℝ) (c : E → Ω → ℝ) : ℝ :=
  ∫ p, density a c p ∂μ.prod μ

def box (E : Type*) [Fintype E] (N : ℕ) : Finset (E → ℕ) := by
  classical
  exact Fintype.piFinset (fun _ => range N)

private def truncExp (x : ℝ) (N : ℕ) : ℝ := ∑ j ∈ range N, x^j / j.factorial

private lemma tendsto_truncExp (x : ℝ) :
    Tendsto (truncExp x) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat

private lemma abs_truncExp (x : ℝ) (N : ℕ) : |truncExp x N| ≤ Real.exp |x| := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [abs_div, abs_pow, Nat.abs_cast] using Real.sum_le_exp_of_nonneg (abs_nonneg x) N

omit [MeasurableSpace Ω] in
private lemma absBasis {c : E → Ω → ℝ} (hc : ∀ i x, |c i x| ≤ 1) (k : E → ℕ) (x : Ω) :
    |basis c k x| ≤ 1 := by
  rw [basis, Finset.abs_prod]
  apply Finset.prod_le_one
  · intro i _; exact abs_nonneg _
  · intro i _; rw [abs_pow]; exact pow_le_one _ (abs_nonneg _) (hc _ _)

theorem activity_nonneg {a : E → ℝ} (ha : ∀ i, 0 ≤ a i) (k : E → ℕ) : 0 ≤ activity a k :=
  Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (ha i) _) (Nat.cast_nonneg _)

omit [Fintype E] [MeasurableSpace Ω] in
private lemma exp_bound {a : E → ℝ} {c : E → Ω → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i x, |c i x| ≤ 1) (p : Ω × Ω) (i : E) : |a i*c i p.1*c i p.2| ≤ a i := by
  simp only [abs_mul, abs_of_nonneg (ha i)]
  calc
    _ ≤ (a i*1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left (hc _ _) (ha _)) (hc _ _)
      (abs_nonneg _) (by simpa only [mul_one] using ha i)
    _ = _ := by ring

private lemma integrable_bounded {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {F : α → ℝ} (hm : Measurable F) {b : ℝ} (hb : ∀ x, |F x| ≤ b) :
    Integrable F ν := (integrable_const (μ := ν) b).mono' hm.aestronglyMeasurable
      (Eventually.of_forall hb)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma integrable_density {a : E → ℝ} {c : E → Ω → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i x, |c i x| ≤ 1) (mc : ∀ i, Measurable (c i)) : Integrable (density a c) (μ.prod μ) := by
  apply integrable_bounded (b := Real.exp (∑ i, a i))
  · unfold density; fun_prop
  · intro p
    rw [density, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sum_le_sum fun i _ => (le_abs_self _).trans (exp_bound ha hc p i))

theorem replicaZ_pos {a : E → ℝ} {c : E → Ω → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i x, |c i x| ≤ 1) (mc : ∀ i, Measurable (c i)) : 0 < replicaZ μ a c :=
  integral_exp_pos (integrable_density μ ha hc mc)

/-- Rectangular partial sums of the squared single-replica integrals converge
to the actual rotated spin integral, including arbitrary marked insertions. -/
theorem replicaExpansion {a : E → ℝ} {c : E → Ω → ℝ} {F : Ω → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i x, |c i x| ≤ 1) (mc : ∀ i, Measurable (c i))
    (hF : ∀ x, |F x| ≤ 1) (mF : Measurable F) :
    Tendsto (fun N => ∑ k ∈ box E N, activity a k * (coeff μ c F k)^2) atTop
      (𝓝 (∫ p : Ω × Ω, (F p.1*F p.2)*density a c p ∂μ.prod μ)) := by
  let U := fun (N : ℕ) (p : Ω × Ω) =>
    (F p.1*F p.2) * ∏ i, truncExp (a i*c i p.1*c i p.2) N
  have hFF (p : Ω × Ω) : |F p.1*F p.2| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one (hF _) (abs_nonneg _) (hF _)
  have hu (N : ℕ) (p : Ω × Ω) : |U N p| ≤ Real.exp (∑ i, a i) := by
    dsimp only [U]
    rw [abs_mul, Finset.abs_prod, Real.exp_sum]
    apply (mul_le_mul_of_nonneg_right (hFF p) (prod_nonneg fun _ _ => abs_nonneg _)).trans
    rw [one_mul]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ =>
      (abs_truncExp _ _).trans (Real.exp_le_exp.mpr (exp_bound ha hc p i)))
  have hdct : Tendsto (fun N => ∫ p, U N p ∂μ.prod μ) atTop
      (𝓝 (∫ p : Ω × Ω, (F p.1*F p.2) * density a c p ∂μ.prod μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (∑ i, a i))
    · intro N; apply Measurable.aestronglyMeasurable; dsimp [U,truncExp]; fun_prop
    · exact integrable_const _
    · intro N; exact Eventually.of_forall (hu N)
    · apply Eventually.of_forall
      intro p
      simp only [U,density,Real.exp_sum]
      exact tendsto_const_nhds.mul (tendsto_finset_prod _ fun i _ => tendsto_truncExp _)
  let G := fun k (x : Ω) => F x * basis c k x
  have hG k x : |G k x| ≤ 1 := by
    dsimp only [G]; rw [abs_mul]; exact mul_le_one (hF _) (abs_nonneg _) (absBasis hc k x)
  let T := fun k (p : Ω × Ω) => activity a k * (G k p.1 * G k p.2)
  have hint k : Integrable (T k) (μ.prod μ) := by
    apply integrable_bounded (b := |activity a k|)
    · dsimp [T,G,basis]; fun_prop
    · intro p
      simp only [T,abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mul_le_one (hG k p.1) (abs_nonneg _) (hG k p.2)) (abs_nonneg (activity a k))
  have hT (N : ℕ) : U N = fun p => ∑ k ∈ box E N, T k p := by
    classical
    funext p
    simp only [U,truncExp,box]
    rw [Finset.prod_univ_sum (fun _ : E => range N)
      (fun i j => (a i*c i p.1*c i p.2)^j / j.factorial),Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [T,G,basis,activity,mul_pow]
    have hprod : (∏ i, ((a i)^(k i) * (c i p.1)^(k i) * (c i p.2)^(k i)) / (k i).factorial) =
        (∏ i, (a i)^(k i)/(k i).factorial) * (∏ i, (c i p.1)^(k i)) * ∏ i, (c i p.2)^(k i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro i _; ring
    rw [hprod]; ring
  convert hdct using 1
  funext N
  rw [hT,integral_finset_sum _ (fun k _ => hint k)]
  apply sum_congr rfl
  intro k _
  simp only [T,integral_mul_left,integral_prod_mul (G k) (G k),coeff,G,pow_two]

theorem eventually_subset_box (s : Finset (E → ℕ)) : ∀ᶠ N in atTop, s ⊆ box E N := by
  let M : ℕ := s.sup (fun k => Finset.univ.sup k) + 1
  apply (eventually_ge_atTop M).mono
  intro N hN k hk
  classical
  unfold box
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  have h1 : k i ≤ Finset.univ.sup k := Finset.le_sup (mem_univ i)
  have h2 : Finset.univ.sup k ≤ s.sup (fun k => Finset.univ.sup k) := Finset.le_sup hk
  exact (Nat.lt_succ_of_le (h1.trans h2)).trans_le hN

private lemma finiteExpansion_le {a : E → ℝ} {c : E → Ω → ℝ} {F : Ω → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i x, |c i x| ≤ 1) (mc : ∀ i, Measurable (c i))
    (hF : ∀ x, |F x| ≤ 1) (mF : Measurable F) (s : Finset (E → ℕ)) :
    ∑ k ∈ s, activity a k * (coeff μ c F k)^2 ≤ replicaZ μ a c := by
  have hb := le_of_tendsto_of_tendsto tendsto_const_nhds (replicaExpansion μ ha hc mc hF mF)
    ((eventually_subset_box s).mono fun _ hN => sum_le_sum_of_subset_of_nonneg hN
      (fun k _ _ => mul_nonneg (activity_nonneg ha _) (sq_nonneg _)))
  apply hb.trans
  have hd := integrable_density μ ha hc mc
  have hmult (p : Ω × Ω) : |F p.1*F p.2| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one (hF _) (abs_nonneg _) (hF _)
  apply integral_mono (hd.bdd_mul (((mF.comp measurable_fst).mul (mF.comp measurable_snd)).aestronglyMeasurable)
    ⟨1, hmult⟩) hd
  intro p
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((le_abs_self _).trans (hmult p))

section Mark
variable [DecidableEq E]

def raiseOn (B : Finset E) (k : E → ℕ) (i : E) := if i ∈ B then k i+1 else k i

private lemma oneMark {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a^(n+1)/(n+1).factorial ≤ a * (a^n/n.factorial) := by
  have h : a^(n+1)/(n+1).factorial = (a*(a^n/n.factorial))/(n+1 : ℕ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
  rw [h]
  apply div_le_self (mul_nonneg ha (div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)))
  exact_mod_cast Nat.le_add_left 1 n

lemma activity_raise {a : E → ℝ} (ha : ∀ i, 0 ≤ a i) (B : Finset E) (k : E → ℕ) :
    activity a (raiseOn B k) ≤ (∏ i ∈ B, a i) * activity a k := by
  unfold activity
  calc
    _ ≤ ∏ i, (if i ∈ B then a i else 1) * (a i^(k i)/(k i).factorial) := by
      apply prod_le_prod (fun i _ => div_nonneg (pow_nonneg (ha i) _) (Nat.cast_nonneg _))
      intro i _
      by_cases h : i ∈ B
      · simpa only [raiseOn,h,if_true] using oneMark (ha i) (k i)
      · simp only [raiseOn,h,if_false,one_mul,le_refl]
    _ = _ := by rw [prod_mul_distrib,prod_ite_mem]; simp

omit [MeasurableSpace Ω] in
private lemma basis_raise (c : E → Ω → ℝ) (B : Finset E) (k : E → ℕ) (x : Ω) :
    basis c (raiseOn B k) x = (∏ i ∈ B, c i x) * basis c k x := by
  unfold basis
  calc
    _ = ∏ i, (if i ∈ B then c i x else 1) * (c i x)^(k i) := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ B <;> simp [raiseOn,h,pow_succ',one_mul]
    _ = _ := by rw [prod_mul_distrib,prod_ite_mem]; simp

/-- Every positive contribution in the finite set has all the edges in B
occupied. The bound is uniform in that set, so it applies to the full sum. -/
theorem markedSubset {a : E → ℝ} {c : E → Ω → ℝ} {F : Ω → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i x, |c i x| ≤ 1) (mc : ∀ i, Measurable (c i))
    (hF : ∀ x, |F x| ≤ 1) (mF : Measurable F) (B : Finset E) (s : Finset (E → ℕ))
    (hocc : ∀ k ∈ s, ∀ i ∈ B, 0 < k i) :
    2*(∑ k ∈ s, activity a k * (coeff μ c F k)^2) / replicaZ μ a c ≤ 2 * ∏ i ∈ B, a i := by
  classical
  let lower := fun (k : E → ℕ) (i : E) => if i ∈ B then k i-1 else k i
  have hl (k) (hk : k ∈ s) : raiseOn B (lower k) = k := by
    funext i
    by_cases hi : i ∈ B
    · exact if_pos hi |>.trans (show lower k i + 1 = k i by
        simp only [lower, hi, if_true]; have h := hocc k hk i hi; omega)
    · simp [raiseOn,lower,hi]
  have inj : Set.InjOn lower (s : Set (E → ℕ)) := fun k hk l hL h =>
    (hl k hk).symm.trans ((congrArg (raiseOn B) h).trans (hl l hL))
  let U := fun x => F x * ∏ i ∈ B, c i x
  have hU (x) : |U x| ≤ 1 := by
    rw [show U x = _ from rfl, abs_mul, Finset.abs_prod]
    exact mul_le_one (hF _) (prod_nonneg fun _ _ => abs_nonneg _) (prod_le_one
      (fun _ _ => abs_nonneg _) (fun i _ => hc i x))
  have hcoeff (k) : coeff μ c F (raiseOn B k) = coeff μ c U k := by
    simp only [coeff,basis_raise,U,mul_assoc]
  let P := ∏ i ∈ B, a i
  have hP : 0 ≤ P := prod_nonneg fun i _ => ha i
  have hsum : (∑ k ∈ s, activity a k * (coeff μ c F k)^2) ≤ P * replicaZ μ a c := calc
    _ = ∑ k ∈ s.image lower, activity a (raiseOn B k) * (coeff μ c F (raiseOn B k))^2 := by
      rw [Finset.sum_image (fun x hx y hy h => inj hx hy h)]
      exact sum_congr rfl fun k hk => by rw [hl k hk]
    _ ≤ ∑ k ∈ s.image lower, P * (activity a k * (coeff μ c U k)^2) := by
      apply sum_le_sum
      intro k _
      rw [hcoeff,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (activity_raise ha B k) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hP
      apply finiteExpansion_le μ ha hc mc hU
      dsimp [U]; fun_prop
  apply (div_le_iff₀ (replicaZ_pos μ ha hc mc)).mpr
  simpa only [P,mul_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)

end Mark

#print axioms replicaExpansion
#print axioms markedSubset
end XYMarked
