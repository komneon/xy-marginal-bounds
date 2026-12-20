import XYCappedFields

/-! Transfer the endpoint energy estimates to fields of radii at most M.
Only the estimates split the coupling at M. The measure and all interpolated
couplings in the contour argument retain every bond. -/
noncomputable section
open Finset XYMagnetization XYMarginalLattice XYMarginalOuter XYMarginalShells
open XYMarginalEnergies XYContour XYMarginal XYCappedFields
open scoped BigOperators
namespace XYDetunedEnergies

def cut {n : ℕ} (J : Edge n → ℝ) (M : ℝ) (e : Edge n) := if sep e ≤ M then J e else 0

structure Split {n : ℕ} (J : Edge n → ℝ) (G M : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ J e
  short : TailBound (cut J M) G
  long : ∃ w : Square n → ℝ, (∀ z, 0 ≤ w z) ∧
    (∀ x z, M < radius z → J (x,x+z) ≤ w z) ∧ (∑ z, w z)*M^2 ≤ 1000*G

def cap {n : ℕ} (M : ℝ) (e : Edge n) := min M (sep e)
theorem cap_one {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (e : Edge n) : 1 ≤ cap M e :=
  le_min hM (sep_one e)
theorem cap_le {n : ℕ} (M : ℝ) (e : Edge n) : cap M e ≤ M := min_le_left ..

def weight {n : ℕ} (M A p : ℝ) (e : Edge n) := A/(H (cap M e))^p
theorem weight_nonneg {n : ℕ} {M A : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (p : ℝ) (e : Edge n) :
    0 ≤ weight M A p e :=
  div_nonneg hA (Real.rpow_nonneg (Hpos (cap_one hM e)).le _)
theorem weight_le {n : ℕ} {M A p : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hp : 0 ≤ p) (e : Edge n) :
    weight M A p e ≤ A :=
  div_le_self hA (Real.one_le_rpow (Hone (cap_one hM e)) hp)

/-- Across a displacement longer than M, all origins together cost at most C M².
This cancels the tail, uniformly in the detuning and the torus size. -/
private theorem transfer {n : ℕ} {G M : ℝ} {J : Edge n → ℝ} (hJ : Split J G M)
    (f : Edge n → ℝ) (hf : ∀ e, 0 ≤ f e) {C B : ℝ} (hC : 0 ≤ C)
    (hshort : ∑ e, cut J M e * f e ≤ B)
    (hlong : ∀ z : Square n, M < radius z → ∑ x, f (x,x+z) ≤ C*M^2) :
    ∑ e, J e*f e ≤ B+C*(1000*G) := by
  obtain ⟨w,hw,hwJ,hbudget⟩ := hJ.long
  have hstep (z : Square n) :
      ∑ x, J (x,x+z)*f (x,x+z) ≤ (∑ x, cut J M (x,x+z)*f (x,x+z)) + w z*(C*M^2) := by
    by_cases hz : radius z ≤ M
    · simp only [cut,stepSep,if_pos hz]
      exact le_add_of_nonneg_right (mul_nonneg (hw z) (mul_nonneg hC (sq_nonneg _)))
    · have h := lt_of_not_ge hz
      simp only [cut,stepSep,if_neg hz,zero_mul,sum_const_zero,zero_add]
      calc
        _ ≤ ∑ x, w z*f (x,x+z) :=
          sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hwJ x z h) (hf _))
        _ = w z*∑ x, f (x,x+z) := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlong z h) (hw z)
  rw [byStep] at hshort ⊢
  refine (sum_le_sum (fun z _ => hstep z)).trans ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add hshort ((show (∑ z, w z)*(C*M^2) = C*((∑ z, w z)*M^2) by ring).le.trans
    (mul_le_mul_of_nonneg_left hbudget hC))

private theorem transferWeight {n : ℕ} {G M A p : ℝ} {J : Edge n → ℝ}
    (hJ : Split J G M) (hM : 1 ≤ M) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (a : Field n) {B C : ℝ} (hC : 0 ≤ C)
    (hs : ∑ e, cut J M e*(cost a e*heat A p e) ≤ B)
    (hl : ∀ z : Square n, M < radius z → ∑ x, cost a (x,x+z) ≤ C*M^2) :
    ∑ e, J e*(cost a e*weight M A p e) ≤ B+(C*A)*(1000*G) := by
  apply transfer hJ _ (fun e => mul_nonneg (twistCost_nonneg ..) (weight_nonneg hM hA p e))
    (mul_nonneg hC hA)
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
    intro e _
    by_cases he : sep e ≤ M
    · simp only [weight,heat,cap,min_eq_right he]
    · simp only [cut,if_neg he,zero_mul]
  intro z hz
  calc
    _ ≤ ∑ x, cost a (x,x+z)*A :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (weight_le hM hA hp _) (twistCost_nonneg ..))
    _ = (∑ x, cost a (x,x+z))*A := (sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hl z hz) hA).trans_eq (by ring)

def pairBudget (G : ℝ) := G*((2*momentC 2)*fastBudget 1)+(2*farCoef 2)*(1000*G)
def tripleBudget (G : ℝ) := G*((3*momentC 3)*fastBudget 1)+(3*farCoef 3)*(1000*G)

theorem pairBound {n : ℕ} {G M : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : Split J G M)
    {a v : Field n} (ha : Plain a 2) (hv : Weighted v 2) (fa : Far M a 2) (fv : Far M v 2) :
    ∑ e, J e*(cost a e*cost v e) ≤ pairBudget G := by
  apply transfer hJ _ (fun _ => mul_nonneg (twistCost_nonneg ..) (twistCost_nonneg ..))
    (mul_nonneg (by norm_num) (farCoef_pos 2)) (pairEnergy hG hJ.short ha hv)
  intro z hz
  calc
    _ ≤ ∑ x, ((cost a (x,x+z))^2+(cost v (x,x+z))^2) := by
      apply sum_le_sum
      intro x _
      nlinarith only [sq_nonneg (cost a (x,x+z)-cost v (x,x+z)),
        sq_nonneg (cost a (x,x+z)), sq_nonneg (cost v (x,x+z))]
    _ = _ := sum_add_distrib
    _ ≤ _ := (add_le_add (fa z hz) (fv z hz)).trans_eq (by ring)

private theorem triple_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ a^3+b^3+c^3 := by
  have hquad : 0 ≤ a^2+b^2+c^2-a*b-b*c-c*a := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  nlinarith only [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) hquad, mul_nonneg (mul_nonneg ha hb) hc]

theorem tripleBound {n : ℕ} {G M : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : Split J G M)
    {a w v : Field n} (ha : Plain a 3) (hw : Plain w 3) (hv : Weighted v 3)
    (fa : Far M a 3) (fw : Far M w 3) (fv : Far M v 3) :
    ∑ e, J e*(cost a e*cost w e*cost v e) ≤ tripleBudget G := by
  apply transfer hJ _
    (fun _ => mul_nonneg (mul_nonneg (twistCost_nonneg ..) (twistCost_nonneg ..)) (twistCost_nonneg ..))
    (mul_nonneg (by norm_num) (farCoef_pos 3)) (tripleEnergy hG hJ.short ha hw hv)
  intro z hz
  calc
    _ ≤ ∑ x, ((cost a (x,x+z))^3+(cost w (x,x+z))^3+(cost v (x,x+z))^3) :=
      sum_le_sum (fun _ _ => triple_le _ _ _ (twistCost_nonneg ..) (twistCost_nonneg ..) (twistCost_nonneg ..))
    _ = _ := by rw [sum_add_distrib,sum_add_distrib]
    _ ≤ _ := (add_le_add (add_le_add (fa z hz) (fw z hz)) (fv z hz)).trans_eq (by ring)


theorem bareBound {n : ℕ} {G M : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : Split J G M)
    (R ε : ℝ) (c d : Square n) (hR : 1 ≤ R) (hRM : R ≤ M) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ∑ e, J e*cost (probeTurns R ε c d) e ≤
      ε^2*(bareConst G + seedCoeff G*Real.log (H R)) + farCoef 1*(1000*G) := by
  apply transfer hJ _ (fun _ => twistCost_nonneg ..) (farCoef_pos 1)
    (bareEnergy hG hJ.short R ε c d hR hε hε')
  intro z hz
  simpa only [pow_one] using farProbe c d hR hRM hε hε' (m := 1) le_rfl z hz

theorem middleBound {n : ℕ} {G M : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : Split J G M)
    (R : ℝ) (c d : Square n) (hR : 1 ≤ R) (hRM : R ≤ M) {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    ∑ e, J e*(cost (probeTurns R 1 c d) e*weight M A p e) ≤
      G*((A*(nearC+farC))*fastBudget p)+(farCoef 1*A)*(1000*G) := by
  apply transferWeight hJ (hR.trans hRM) hA hp.le _ (farCoef_pos 1)
    (middleSingle hG hJ.short R c d hR hA hp)
  intro z hz
  simpa only [pow_one] using farProbe c d hR hRM zero_le_one le_rfl (m := 1) le_rfl z hz

theorem outerBound {n : ℕ} {G M : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : Split J G M)
    (R b : ℝ) (c d : Square n) (hR : 1 ≤ R) (hRM : R ≤ M)
    (hb : 0 ≤ b) (hb' : b ≤ 1/6) {A : ℝ} (hA : 0 ≤ A) :
    ∑ e, J e*(cost (outerTurns R b c d) e*weight M A 2 e) ≤
      (G*(A*outerC*fastBudget 1)+(farCoef 1*A)*(1000*G))*b^2*(1+Real.log R) := by
  have hf := farCoef_pos 1
  have h := transferWeight hJ (hR.trans hRM) hA (by norm_num : (0:ℝ) ≤ 2) _
    (mul_nonneg (sq_nonneg b) hf) (outerEnergy hG hJ.short R b c d hR hb hb' hA)
    (fun z hz => farOuterFirst c d z hR hRM hb hb' hz)
  refine h.trans ?_
  have hl := Real.log_nonneg hR
  have hh : 0 ≤ (b^2*farCoef 1*A)*(1000*G)*Real.log R := by positivity
  linarith only [hh]

end XYDetunedEnergies
