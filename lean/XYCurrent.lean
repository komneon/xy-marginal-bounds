import XYAnchor

/-! Directed integer currents on finite graphs. The charge is the outgoing
minus incoming flow. Charged sectors are normalized by the zero-charge sector. -/

noncomputable section
open MeasureTheory Function Finset Filter
open scoped BigOperators Topology
namespace XYCurrent
open XYMarked XYResponse XYContour
variable {V E : Type*} [DecidableEq V] [Fintype E]

def dipole (x y v : V) : ℤ := (if x = v then 1 else 0) - (if y = v then 1 else 0)
def charge (ends : E → V × V) (k : E → ℕ) (v : V) : ℤ :=
  ∑ i, (k i : ℤ)*dipole (ends i).1 (ends i).2 v

def occupied (ends : E → V × V) (k : E → ℕ) (x y : V) : Prop :=
  ∃ i, ends i = (x,y) ∧ 0 < k i

private theorem cut (ends : E → V × V) (k : E → ℕ) (S : Finset V) :
    ∑ v ∈ S, charge ends k v =
    ∑ i, (k i:ℤ)*((if (ends i).1 ∈ S then 1 else 0)-(if (ends i).2 ∈ S then 1 else 0)) := by
  classical
  unfold charge
  rw [sum_comm]
  simp [← mul_sum,dipole,sum_sub_distrib]

theorem sourceReachesSink [Fintype V] (ends : E → V × V) (k : E → ℕ) (x y : V)
    (hq : charge ends k = dipole x y) : Relation.ReflTransGen (occupied ends k) x y := by
  classical
  by_contra hy
  let S := univ.filter fun v => Relation.ReflTransGen (occupied ends k) x v
  have hx : x ∈ S := by simpa [S] using (Relation.ReflTransGen.refl : Relation.ReflTransGen (occupied ends k) x x)
  have hy' : y ∉ S := by simpa [S] using hy
  have hpos : ∑ v ∈ S, charge ends k v = 1 := by simp [hq,dipole,sum_sub_distrib,hx,hy']
  have term (i : E) : (k i:ℤ)*((if (ends i).1 ∈ S then 1 else 0)-
        (if (ends i).2 ∈ S then 1 else 0)) ≤ 0 := by
    by_cases hi : k i = 0
    · simp [hi]
    by_cases htail : (ends i).1 ∈ S
    · have hr : Relation.ReflTransGen (occupied ends k) x (ends i).1 := (mem_filter.mp htail).2
      have hstep : occupied ends k (ends i).1 (ends i).2 := ⟨i,by simp,Nat.pos_of_ne_zero hi⟩
      have hhead : (ends i).2 ∈ S := mem_filter.mpr ⟨mem_univ _,hr.tail hstep⟩
      simp [htail,hhead]
    · by_cases hhead : (ends i).2 ∈ S <;> simp [htail,hhead]
  have hn := sum_nonpos (s := univ) fun i _ => term i
  rw [← cut, hpos] at hn
  omega

theorem chargeRaised [DecidableEq E] (ends : E → V × V) (B : Finset E) (k : E → ℕ) :
    charge ends (raiseOn B k) = charge ends k + charge ends (fun i => if i ∈ B then 1 else 0) := by
  funext v
  simp only [Pi.add_apply,charge,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ B <;> simp [raiseOn,hi,add_mul]

/-- On lowering the specified occupied arcs, the remaining current has
one fixed charge, independent of its multiplicities. -/
theorem markedChargedSubset [DecidableEq E] (ends : E → V × V) {a : E → ℝ}
    (ha : ∀ i, 0 ≤ a i) (Z : (V → ℤ) → ℝ)
    (hZ : ∀ q (s : Finset (E → ℕ)), (∀ k ∈ s, charge ends k = q) →
      ∑ k ∈ s, activity a k ≤ Z q) (q : V → ℤ) (B : Finset E) (s : Finset (E → ℕ))
    (hq : ∀ k ∈ s, charge ends k = q) (ho : ∀ k ∈ s, ∀ i ∈ B, 0 < k i) :
    ∑ k ∈ s, activity a k ≤ (∏ i ∈ B, a i)*Z (q-charge ends (fun i => if i ∈ B then 1 else 0)) := by
  classical
  let lower := fun (k : E → ℕ) (i : E) => if i ∈ B then k i-1 else k i
  have hl (k) (hk : k ∈ s) : raiseOn B (lower k) = k := by
    funext i
    by_cases hi : i ∈ B
    · simp only [raiseOn,lower,hi,if_true]; have h := ho k hk i hi; omega
    · simp [raiseOn,lower,hi]
  have inj : Set.InjOn lower (s : Set (E → ℕ)) := fun k hk l hL h =>
    (hl k hk).symm.trans ((congrArg (raiseOn B) h).trans (hl l hL))
  calc
    _ = ∑ k ∈ s.image lower, activity a (raiseOn B k) := by
      rw [sum_image (fun k hk l hL h => inj hk hL h)]
      exact sum_congr rfl fun k hk => by rw [hl k hk]
    _ ≤ ∑ k ∈ s.image lower, (∏ i ∈ B, a i)*activity a k :=
      sum_le_sum fun k _ => activity_raise ha B k
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => ha i)
      apply hZ
      intro k hk
      obtain ⟨l,hl',rfl⟩ := mem_image.mp hk
      exact eq_sub_iff_add_eq.mpr ((chargeRaised ends B (lower l)).symm.trans
        ((congrArg (charge ends) (hl l hl')).trans (hq l hl')))

/-- The real Fourier coefficient of the actual finite Gibbs density is at
most its partition function for every integer charge. -/
def fourier {n : ℕ} (ends : E → Sites n × Sites n) (J : E → ℝ) (q : Sites n → ℤ) : ℝ :=
  ∫ θ, Real.cos (2*Real.pi*(∑ v, (q v:ℝ)*θ v))*Real.exp (bondSum ends J θ) ∂angleMeasure _

theorem fourier_le_partition {n : ℕ} (ends : E → Sites n × Sites n) (J : E → ℝ) (q : Sites n → ℤ) :
    fourier ends J q ≤ partition ends J := by
  rw [fourier,partition_formula]
  have hc := Real.continuous_exp.comp (bondSum ends J).continuous
  apply integral_mono (continuous_integrable_angles (Continuous.mul (by fun_prop) hc))
    (continuous_integrable_angles hc)
  intro θ
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.cos_le_one _)

#print axioms sourceReachesSink
#print axioms markedChargedSubset
#print axioms fourier_le_partition

end XYCurrent
