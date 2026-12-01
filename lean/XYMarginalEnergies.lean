import XYMarginalShells

/-! Volume-independent energy estimates on the original ordered bond set.
J may be inhomogeneous. Only positivity and a common marginal envelope are used. -/
noncomputable section
open Finset XYMagnetization XYMarginalLattice XYMarginalOuter XYMarginalShells
open scoped BigOperators
namespace XYMarginalEnergies

abbrev Field (n : ℕ) := XYContour.Sites (n*(n+2)) → ℝ
abbrev Edge (n : ℕ) := Square n × Square n
def sep {n : ℕ} (e : Edge n) := base e.1 e.2
theorem stepSep {n : ℕ} (x z : Square n) : sep (x,x+z) = radius z := by simp [sep,base,radius,length_step]
theorem sep_one {n : ℕ} (e : Edge n) : 1 ≤ sep e := le_max_right ..
theorem Hone {r : ℝ} (hr : 1 ≤ r) : 1 ≤ H r := by unfold H; linarith only [Real.log_nonneg hr]

structure TailBound {n : ℕ} (J : Edge n → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ J e
  envelope : ∀ x z, J (x,x+z) ≤ G/(radius z)^4

theorem byStep {n : ℕ} (f : Edge n → ℝ) : ∑ e, f e = ∑ z, ∑ x, f (x,x+z) := by
  calc
    _ = ∑ x, ∑ y, f (x,y) := Fintype.sum_prod_type _
    _ = ∑ x, ∑ z, f (x,x+z) := by
      apply sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => f (x,y))).symm
    _ = _ := sum_comm

private theorem reduceEnergy {n : ℕ} {J : Edge n → ℝ} {G : ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    (f : Edge n → ℝ) (hf : ∀ e, 0 ≤ f e) (u : Square n → ℝ) (hu : ∀ z, ∑ x, f (x,x+z) ≤ u z) :
    ∑ e, J e*f e ≤ G*∑ z, u z/(radius z)^4 := by
  rw [byStep, mul_sum]
  apply sum_le_sum
  intro z _
  have hp := zero_lt_one.trans_le (radius_one z)
  calc
    _ ≤ ∑ x, (G/(radius z)^4)*f (x,x+z) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hJ.envelope x z) (hf _))
    _ = (G/(radius z)^4)*∑ x, f (x,x+z) := (mul_sum ..).symm
    _ ≤ (G/(radius z)^4)*u z := mul_le_mul_of_nonneg_left (hu z) (by positivity)
    _ = _ := by ring

theorem fastEnergy {n : ℕ} {J : Edge n → ℝ} {G C p : ℝ}
    (hG : 0 ≤ G) (hJ : TailBound J G) (hC : 0 ≤ C) (hp : 0 < p)
    (f : Edge n → ℝ) (hf : ∀ e, 0 ≤ f e)
    (hu : ∀ z, ∑ x, f (x,x+z) ≤ C*(radius z)^2/(H (radius z))^(1+p)) :
    ∑ e, J e*f e ≤ G*(C*fastBudget p) := by
  refine (reduceEnergy hG hJ f hf _ hu).trans (mul_le_mul_of_nonneg_left ?_ hG)
  calc
    _ = ∑ z : Square n, C*(1/((radius z)^2*(H (radius z))^(1+p))) := by
      apply sum_congr rfl
      intro z _
      have hr := zero_lt_one.trans_le (radius_one z)
      have hH := Real.rpow_pos_of_pos (Hpos (radius_one z)) (1+p)
      field_simp; ring
    _ = C*∑ z : Square n, 1/((radius z)^2*(H (radius z))^(1+p)) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (fastSum n hp) hC

def momentC (m : ℕ) := 2*((1000*nearFactor m+100*2^m)*gain m)+2200
theorem momentC_nonneg (m : ℕ) : 0 ≤ momentC m := by
  unfold momentC nearFactor gain; positivity

def Plain {n : ℕ} (a : Field n) (m : ℕ) : Prop :=
  ∀ z : Square n, ∑ x, (cost a (x,x+z))^m ≤ momentC m*(radius z)^2
def Weighted {n : ℕ} (v : Field n) (m : ℕ) : Prop :=
  ∀ z : Square n, ∑ x, ((H (radius z))^2*cost v (x,x+z))^m ≤ momentC m*(radius z)^2

theorem outerPlain {n : ℕ} (R b : ℝ) (c d : Square n) (hR : 1 ≤ R) (hb : 0 ≤ b)
    (hb' : b ≤ 1/6) {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 3) : Plain (outerTurns R b c d) m := by
  intro z
  let h := radius z
  have h1 := radius_one z
  have hs := outerMoment R b c d z hR h1 (step_le z) hb hb' hm hm'
  have hk : (6*b)^2 ≤ 1 := pow_le_one 2 (by positivity) (by linarith)
  have ht : 0 ≤ min h R := zero_le_one.trans (le_min h1 hR)
  have hC : 2200 ≤ momentC m := by
    unfold momentC nearFactor gain
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ ((6*b)^2)^m*(2200*(min h R)^2) := hs
    _ ≤ 1*(2200*h^2) := mul_le_mul (pow_le_one m (sq_nonneg _) hk)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left ht (min_le_left ..) _) (by norm_num)) (by positivity) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)

theorem innerWeighted {n : ℕ} (R ε : ℝ) (c d : Square n) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1) {m : ℕ} (hm : 2 ≤ m) : Weighted (probeTurns R ε c d) m := by
  intro z
  let h := radius z
  let t := min h R
  let A : ℝ := 1000*nearFactor m+100*2^m
  have hA : 0 ≤ A := by dsimp [A,nearFactor]; positivity
  have ht : 1 ≤ t := le_min (radius_one z) hR
  have hH := Hpos (radius_one z)
  have hep : (ε^2)^m ≤ 1 := pow_le_one m (sq_nonneg _) (pow_le_one 2 hε hε')
  have hs := contourMoment R ε c d z hR (radius_one z) (step_le z) hε hε' hm
  have hHt := Hpos ht
  have hs' : ∑ x, (cost (probeTurns R ε c d) (x,x+z))^m ≤ 2*(A*t^2/(H t)^(2*m)) :=
    hs.trans (mul_le_of_le_one_left (by positivity) hep)
  simp only [mul_pow, ← mul_sum, ← pow_mul]
  calc
    _ ≤ (H h)^(2*m)*(2*(A*t^2/(H t)^(2*m))) := mul_le_mul_of_nonneg_left hs' (pow_nonneg hH.le _)
    _ = (2*A)*((H h)^(2*m)*(t^2/(H t)^(2*m))) := by ring
    _ ≤ (2*A)*(gain m*h^2) := mul_le_mul_of_nonneg_left (capGain ht (min_le_left ..) m) (by positivity)
    _ ≤ _ := by dsimp [momentC,A,h]; nlinarith only [sq_nonneg (radius z)]

theorem weightedPlain {n : ℕ} {a : Field n} {m : ℕ} (hW : Weighted a m) : Plain a m := by
  intro z
  refine le_trans (sum_le_sum (fun x _ => ?_)) (hW z)
  apply pow_le_pow_left (XYContour.twistCost_nonneg ..)
  exact le_mul_of_one_le_left (XYContour.twistCost_nonneg ..) (one_le_pow_of_one_le (Hone (radius_one z)) 2)

private theorem triple_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ a^3+b^3+c^3 := by
  have hquad : 0 ≤ a^2+b^2+c^2-a*b-b*c-c*a := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  nlinarith only [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) hquad, mul_nonneg (mul_nonneg ha hb) hc]

theorem pairEnergy {n : ℕ} {G : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    {a v : Field n} (ha : Plain a 2) (hv : Weighted v 2) :
    ∑ e, J e*(cost a e*cost v e) ≤ G*((2*momentC 2)*fastBudget 1) := by
  apply fastEnergy hG hJ (mul_nonneg (by norm_num) (momentC_nonneg 2)) (show (0:ℝ)<1 by norm_num) _
    (fun _ => mul_nonneg (XYContour.twistCost_nonneg ..) (XYContour.twistCost_nonneg ..))
  intro z
  simp only [show (1:ℝ)+1=2 by norm_num,Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos (Hpos (radius_one z)))).2
  rw [sum_mul]
  calc
    _ ≤ ∑ x, ((cost a (x,x+z))^2+((H (radius z))^2*cost v (x,x+z))^2) := by
      apply sum_le_sum
      intro x _
      nlinarith only [sq_nonneg (cost a (x,x+z)-(H (radius z))^2*cost v (x,x+z)),
        sq_nonneg (cost a (x,x+z)), sq_nonneg ((H (radius z))^2*cost v (x,x+z))]
    _ = _ := sum_add_distrib
    _ ≤ _ := (add_le_add (ha z) (hv z)).trans_eq (by ring)

theorem tripleEnergy {n : ℕ} {G : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    {a w v : Field n} (ha : Plain a 3) (hw : Plain w 3) (hv : Weighted v 3) :
    ∑ e, J e*(cost a e*cost w e*cost v e) ≤ G*((3*momentC 3)*fastBudget 1) := by
  apply fastEnergy hG hJ (mul_nonneg (by norm_num) (momentC_nonneg 3)) (show (0:ℝ)<1 by norm_num) _
    (fun _ => mul_nonneg (mul_nonneg (XYContour.twistCost_nonneg ..) (XYContour.twistCost_nonneg ..)) (XYContour.twistCost_nonneg ..))
  intro z
  simp only [show (1:ℝ)+1=2 by norm_num,Real.rpow_two]
  apply (le_div_iff₀ (sq_pos_of_pos (Hpos (radius_one z)))).2
  rw [sum_mul]
  calc
    _ ≤ ∑ x, ((cost a (x,x+z))^3+(cost w (x,x+z))^3+((H (radius z))^2*cost v (x,x+z))^3) := by
      apply sum_le_sum
      intro x _
      rw [show cost a (x,x+z)*cost w (x,x+z)*cost v (x,x+z)*(H (radius z))^2 =
        cost a (x,x+z)*cost w (x,x+z)*((H (radius z))^2*cost v (x,x+z)) by ring]
      exact triple_le _ _ _ (XYContour.twistCost_nonneg ..) (XYContour.twistCost_nonneg ..)
        (mul_nonneg (sq_nonneg _) (XYContour.twistCost_nonneg ..))
    _ = _ := by rw [sum_add_distrib,sum_add_distrib]
    _ ≤ _ := (add_le_add (add_le_add (ha z) (hw z)) (hv z)).trans_eq (by ring)

def nearC : ℝ := nearFactor 1*1000*gain 1
def farC : ℝ := 100/Real.log 2
theorem nearC_nonneg : 0 ≤ nearC := by unfold nearC nearFactor gain; positivity
theorem farC_nonneg : 0 ≤ farC := div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le

private theorem innerFirst {n : ℕ} (R ε : ℝ) (c d z : Square n) (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ∑ x, cost (probeTurns R ε c d) (x,x+z) ≤ ε^2*(
      nearC*(radius z)^2/(H (radius z))^2 + if radius z ≤ R then farC*(radius z)^2/H (radius z) else 0) := by
  let h := radius z
  let t := min h R
  have ht : 1 ≤ t := le_min (radius_one z) hR
  have hh := radius_one z
  have hH := Hpos hh
  have hnear : t^2/(H t)^2 ≤ gain 1*h^2/(H h)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hH)).2
    simpa only [Nat.mul_one, mul_comm (t^2/(H t)^2)] using capGain ht (min_le_left ..) 1
  let B := nearC*h^2/(H h)^2 + if h ≤ R then farC*h^2/H h else 0
  have single (p : Square n) : ∑ x, bondCost R p x (x+z) ≤ B := by
    refine (fullFirstMoment R p z hR hh (step_le z)).trans (add_le_add ?_ ?_)
    · have hc : 0 ≤ nearFactor 1*1000 := by unfold nearFactor; positivity
      calc nearFactor 1*(1000*t^2)/(H t)^2 = (nearFactor 1*1000)*(t^2/(H t)^2) := by ring
           _ ≤ (nearFactor 1*1000)*(gain 1*h^2/(H h)^2) := mul_le_mul_of_nonneg_left hnear hc
           _ = _ := by unfold nearC; ring
    · change (if h ≤ R then 100*h^2*((1/H h)/Real.log 2) else 0) ≤ _
      split_ifs
      · apply le_of_eq; unfold farC; ring
      · exact le_rfl
  calc
    _ ≤ ∑ x, ε^2*((bondCost R c x (x+z)+bondCost R d x (x+z))/2) := by
      apply sum_le_sum
      intro x _
      simp only [cost,XYContour.twistCost,XYIteration.squareEnds,probeRadians]
      exact (XYMarginal.costScale hε hε' _).trans (mul_le_mul_of_nonneg_left (twoPeakCost ..) (sq_nonneg _))
    _ = ε^2*((∑ x, bondCost R c x (x+z))+(∑ x, bondCost R d x (x+z)))/2 := by
      rw [← mul_sum, ← sum_div, sum_add_distrib]; ring
    _ ≤ ε^2*B := by
      have hav : ((∑ x, bondCost R c x (x+z))+(∑ x, bondCost R d x (x+z)))/2 ≤ B := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
        exact (add_le_add (single c) (single d)).trans_eq (by ring)
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hav (sq_nonneg ε)

def bareConst (G : ℝ) := G*(nearC*fastBudget 1+50*farC)
def seedCoeff (G : ℝ) := G*(50*farC/Real.log 2)

theorem bareConst_pos {G : ℝ} (hG : 0 ≤ G) : 0 ≤ bareConst G :=
  mul_nonneg hG (add_nonneg (mul_nonneg nearC_nonneg (fastBudget_nonneg 1)) (mul_nonneg (by norm_num) farC_nonneg))
theorem seedCoeff_pos {G : ℝ} (hG : 0 ≤ G) : 0 ≤ seedCoeff G :=
  mul_nonneg hG (div_nonneg (mul_nonneg (by norm_num) farC_nonneg) (Real.log_nonneg (by norm_num)))

theorem bareEnergy {n : ℕ} {G : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    (R ε : ℝ) (c d : Square n) (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ∑ e, J e*cost (probeTurns R ε c d) e ≤ ε^2*(bareConst G + seedCoeff G*Real.log (H R)) := by
  let v := probeTurns R ε c d
  let f := fun z : Square n => 1/((radius z)^2*(H (radius z))^2)
  let q := fun z : Square n => if radius z ≤ R then 1/((radius z)^2*H (radius z)) else 0
  calc
    _ ≤ G*∑ z : Square n, (ε^2*(nearC*(radius z)^2/(H (radius z))^2+
        if radius z ≤ R then farC*(radius z)^2/H (radius z) else 0))/(radius z)^4 :=
      reduceEnergy hG hJ (cost v) (fun e => XYContour.twistCost_nonneg ..) _ (fun z => innerFirst R ε c d z hR hε hε')
    _ = G*(ε^2*(nearC*∑ z, f z+farC*∑ z, q z)) := by
      congr 1
      rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro z _
      have hh := zero_lt_one.trans_le (radius_one z)
      have hH := Hpos (radius_one z)
      dsimp only [f,q]
      split_ifs <;> field_simp <;> ring
    _ ≤ G*(ε^2*(nearC*fastBudget 1+farC*(50*(1+Real.log (H R)/Real.log 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (squareSum n) nearC_nonneg)
        (mul_le_mul_of_nonneg_left (slowSum n hR) farC_nonneg)) (sq_nonneg _)) hG
    _ = _ := by unfold bareConst seedCoeff; ring

def heat {n : ℕ} (A p : ℝ) (e : Edge n) := A/(H (sep e))^p
theorem heat_nonneg {n : ℕ} {A : ℝ} (hA : 0 ≤ A) (p : ℝ) (e : Edge n) : 0 ≤ heat A p e :=
  div_nonneg hA (Real.rpow_nonneg (Hpos (sep_one e)).le _)
theorem heat_le {n : ℕ} {A p : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (e : Edge n) : heat A p e ≤ A :=
  div_le_self hA (Real.one_le_rpow (Hone (sep_one e)) hp)

theorem middleSingle {n : ℕ} {G : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    (R : ℝ) (c d : Square n) (hR : 1 ≤ R) {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    ∑ e, J e*(cost (probeTurns R 1 c d) e*heat A p e) ≤ G*((A*(nearC+farC))*fastBudget p) := by
  have hC := add_nonneg nearC_nonneg farC_nonneg
  apply fastEnergy hG hJ (mul_nonneg hA hC) hp _ (fun e => mul_nonneg (XYContour.twistCost_nonneg ..) (heat_nonneg hA p e))
  intro z
  let h := radius z
  have hh := radius_one z
  have hH := Hpos hh
  have hH' := Hone hh
  have ht := innerFirst R 1 c d z hR zero_le_one le_rfl
  simp only [one_pow,one_mul] at ht
  have hdiv : (H h) ≤ (H h)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hH') hH.le]
  have hone : ∑ x, cost (probeTurns R 1 c d) (x,x+z) ≤ (nearC+farC)*h^2/H h := by
    refine ht.trans ?_
    rw [add_mul,add_div]
    apply add_le_add (div_le_div_of_nonneg_left (mul_nonneg nearC_nonneg (sq_nonneg _)) hH hdiv)
    split_ifs <;> first | rfl | exact div_nonneg (mul_nonneg farC_nonneg (sq_nonneg _)) hH.le
  simp only [heat,stepSep,← sum_mul]
  calc
    _ ≤ ((nearC+farC)*h^2/H h)*(A/(H h)^p) := mul_le_mul_of_nonneg_right hone (div_nonneg hA (Real.rpow_nonneg hH.le _))
    _ = _ := by rw [Real.rpow_add hH, Real.rpow_one]; ring

def outerC : ℝ := 72*(1000+50/Real.log 2)
theorem outerC_nonneg : 0 ≤ outerC := by have := Real.log_pos (show (1:ℝ)<2 by norm_num); unfold outerC; positivity

theorem outerEnergy {n : ℕ} {G : ℝ} {J : Edge n → ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    (R b : ℝ) (c d : Square n) (hR : 1 ≤ R) (hb : 0 ≤ b) (hb' : b ≤ 1/6) {A : ℝ} (hA : 0 ≤ A) :
    ∑ e, J e*(cost (outerTurns R b c d) e*heat A 2 e) ≤
      (G*(A*outerC*fastBudget 1))*b^2*(1+Real.log R) := by
  have hlog := Real.log_nonneg hR
  have hc := Real.log_pos (show (1:ℝ)<2 by norm_num)
  let C := A*(b^2*outerC*(1+Real.log R))
  have hC : 0 ≤ C := by dsimp [C]; have := outerC_nonneg; positivity
  have hf := fastEnergy hG hJ (p := 1) hC (by norm_num)
    (fun e => cost (outerTurns R b c d) e*heat A 2 e)
    (fun e => mul_nonneg (XYContour.twistCost_nonneg ..) (heat_nonneg hA 2 e))
  refine (hf ?_).trans_eq (by dsimp [C]; ring)
  intro z
  let h := radius z
  let t := min h R
  have ht : 1 ≤ t := le_min (radius_one z) hR
  have tp := zero_lt_one.trans_le ht
  have rp := zero_lt_one.trans_le hR
  have hl : Real.log (R/t) ≤ Real.log R := Real.log_le_log (div_pos rp tp) (div_le_self rp.le ht)
  have hnear := outerFirst R b c d z hR (radius_one z) (step_le z) hb hb'
  have hs : ∑ x, cost (outerTurns R b c d) (x,x+z) ≤ b^2*outerC*(1+Real.log R)*h^2 := by
    refine hnear.trans ?_
    have hfac : 1000+50*(Real.log (R/t)/Real.log 2) ≤ (1000+50/Real.log 2)*(1+Real.log R) := calc
      _ ≤ 1000+50*(Real.log R/Real.log 2) := by gcongr
      _ ≤ _ := by
        have hd : 0 ≤ 50/Real.log 2 + 1000*Real.log R :=
          add_nonneg (div_nonneg (by norm_num) hc.le) (mul_nonneg (by norm_num) hlog)
        apply sub_nonneg.mp
        convert hd using 1; ring
    calc (6*b)^2*(2*((1000+50*(Real.log (R/t)/Real.log 2))*t^2)) ≤
        (6*b)^2*(2*(((1000+50/Real.log 2)*(1+Real.log R))*h^2)) := by gcongr; exact min_le_left ..
         _ = _ := by unfold outerC; ring
  simp only [heat,stepSep,← sum_mul,show (1:ℝ)+1=2 by norm_num,Real.rpow_two]
  exact (mul_le_mul_of_nonneg_right hs (div_nonneg hA (sq_nonneg _))).trans_eq (by dsimp only [C,h];ring)

#print axioms bareEnergy
#print axioms middleSingle
#print axioms outerEnergy
end XYMarginalEnergies
