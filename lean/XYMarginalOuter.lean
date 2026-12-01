import XYMarginalLattice

/-! Ordinary logarithmic source on the minimum-image square torus. The
comparison amplitude is 1/6: even the cube of the doubled near-field cost
is controlled by the integrable weight 1+t/a. -/

noncomputable section
open Finset XYMagnetization XYMarginalLattice
open scoped BigOperators

namespace XYMarginalOuter

def logPeak {n : ℕ} (R : ℝ) (c x : Square n) :=
  Real.log R - Real.log (min (base c x) R)

def singleCost {n : ℕ} (R : ℝ) (c x y : Square n) :=
  Real.cosh ((logPeak R c x-logPeak R c y)/3)-1

private theorem orderedDiff {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 0 ≤ h) (hz : length x y ≤ h) (hxy : base c x ≤ base c y) :
    |logPeak R c x-logPeak R c y| ≤ Real.log (1+min h R/base c x) := by
  have ha : 1 ≤ base c x := le_max_right ..
  have hp := zero_lt_one.trans_le ha
  have ht := le_min hh (zero_le_one.trans hR)
  have hnon := Real.log_nonneg (show 1 ≤ 1+min h R/base c x by linarith only [div_nonneg ht hp.le])
  by_cases hr : base c x ≤ R
  · let q := min (base c y) R
    have hq : base c x ≤ q := le_min hxy hr
    have hq₀ := hp.trans_le hq
    have hd : base c y ≤ base c x+h := max_le
      ((length_triangle c x y).trans (add_le_add (le_max_left ..) hz)) (by linarith)
    have hgap : q ≤ base c x+min h R := by
      rcases le_total h R with u|u
      · rw [min_eq_left u]; exact (min_le_left ..).trans hd
      · rw [min_eq_right u]; exact (min_le_right ..).trans (by linarith)
    have hid : logPeak R c x-logPeak R c y = Real.log (q/base c x) := by
      rw [Real.log_div hq₀.ne' hp.ne']
      simp only [logPeak, min_eq_left hr, q]
      ring
    rw [hid, abs_of_nonneg (Real.log_nonneg ((one_le_div hp).2 hq))]
    apply Real.log_le_log (div_pos hq₀ hp)
    apply (div_le_iff₀ hp).2
    calc q ≤ base c x+min h R := hgap
         _ = _ := by field_simp
  · have hr' := le_of_not_ge hr
    simpa only [logPeak, min_eq_right hr', min_eq_right (hr'.trans hxy), sub_self, abs_zero] using hnon

theorem logDifference {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 0 ≤ h) (hz : length x y ≤ h) :
    |logPeak R c x-logPeak R c y| ≤ Real.log (1+min h R/nearRadius c x y) := by
  rcases le_total (base c x) (base c y) with u|u
  · simpa only [nearRadius, min_eq_left u] using orderedDiff R c x y hR hh hz u
  · rw [abs_sub_comm, nearRadius, min_eq_right u]
    exact orderedDiff R c y x hR hh (by rwa [length_symm y x]) u

private theorem nearCost {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length x y ≤ h) (hm : m ≤ 3) :
    (singleCost R c x y)^m ≤ 1+min h R/nearRadius c x y := by
  let d := logPeak R c x-logPeak R c y
  have ha := zero_lt_one.trans_le (near_one c x y)
  have hp : 0 < 1+min h R/nearRadius c x y := by positivity
  have hc : singleCost R c x y ≤ Real.exp (|d|/3) := by
    change Real.cosh (d/3)-1 ≤ _
    rw [← Real.cosh_abs, abs_div, abs_of_pos (show (0:ℝ)<3 by norm_num), Real.cosh_eq]
    have hneg := Real.exp_le_exp.mpr (show -(|d|/3) ≤ |d|/3 by linarith only [abs_nonneg d])
    linarith
  calc
    _ ≤ (Real.exp (|d|/3))^m := pow_le_pow_left (sub_nonneg.mpr (Real.one_le_cosh _)) hc m
    _ = Real.exp ((m:ℝ)*(|d|/3)) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (Real.log (1+min h R/nearRadius c x y)) := by
      apply Real.exp_le_exp.mpr
      refine le_trans ?_ (logDifference R c x y hR (zero_le_one.trans hh) hz)
      have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (abs_nonneg d)]
    _ = _ := Real.exp_log hp

private theorem gradient {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length x y ≤ h) :
    singleCost R c x y ≤ (min h R/nearRadius c x y)^2 := by
  let a := nearRadius c x y
  let t := min h R
  have ha : 0 < a := zero_lt_one.trans_le (near_one ..)
  have ht : 0 ≤ t := zero_le_one.trans (le_min hh hR)
  have hdiff := logDifference R c x y hR (zero_le_one.trans hh) hz
  have hgrad : |(logPeak R c x-logPeak R c y)/3| ≤ Real.log (1+t/a) := by
    rw [abs_div, abs_of_pos (show (0:ℝ)<3 by norm_num)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hdiff
  refine (XYTwist.logTwistBondCost ha ht hgrad).trans ?_
  calc t^2/(2*a*(a+t)) ≤ t^2/a^2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
        (by nlinarith only [sq_nonneg a, mul_nonneg ha.le ht])
       _ = _ := (div_pow ..).symm

private theorem shellBound {n : ℕ} (R : ℝ) (c z : Square n) {h k : ℝ} (m : ℕ)
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) (hk : 1 ≤ k) :
    ∑ x ∈ spatialShell c z k, (singleCost R c x (x+z))^m ≤ 50*k^2*((min h R/k)^2)^m := by
  have ht := zero_le_one.trans (le_min hh hR)
  have hp := zero_lt_one.trans_le hk
  calc
    _ ≤ ∑ _x ∈ spatialShell c z k, ((min h R/k)^2)^m := by
      apply sum_le_sum
      intro x hx
      have hka : k ≤ nearRadius c x (x+z) := (mem_filter.mp hx).2.1
      have hpos := (hp.trans_le hka).le
      apply pow_le_pow_left (sub_nonneg.mpr (Real.one_le_cosh _))
      exact (gradient R c x (x+z) hR hh (by rwa [length_step])).trans
        (pow_le_pow_left (div_nonneg ht hpos) (div_le_div_of_nonneg_left ht hp hka) 2)
    _ = ((spatialShell c z k).card:ℝ)*((min h R/k)^2)^m := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (spatialShell_card c z hk) (by positivity)

private theorem nearSum {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) (hm : m ≤ 3) :
    ∑ x ∈ inside c z (2*min h R), (singleCost R c x (x+z))^m ≤ 1000*(min h R)^2 :=
  (sum_le_sum (fun x _ => nearCost R c x (x+z) hR hh (by rwa [length_step]) hm)).trans
    (nearWeight c z (le_min hh hR))

private theorem single_off {n : ℕ} (R : ℝ) (c x y : Square n) (hr : R ≤ nearRadius c x y) :
    singleCost R c x y = 0 := by
  rcases le_min_iff.mp hr with ⟨hl, hr⟩
  simp [singleCost, logPeak, min_eq_right hl, min_eq_right hr]

/-- The volume-independent second and third moments of the logarithmic peak. -/
theorem singleMoment {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) (hm : 2 ≤ m) (hm' : m ≤ 3) :
    ∑ x : Square n, (singleCost R c x (x+z))^m ≤ 1100*(min h R)^2 := by
  classical
  let t := min h R
  let w := fun x => (singleCost R c x (x+z))^m
  have ht : 1 ≤ t := le_min hh hR
  have hp := zero_lt_one.trans_le ht
  have hw (x : Square n) : 0 ≤ w x := pow_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) _
  have dyad (j : ℕ) : (∑ x ∈ inside c z (2*t*2^j), w x) + 100*t^2*(t/(2*t*2^j))^2 ≤ 1100*t^2 := by
    induction j with
    | zero =>
      simp only [pow_zero,mul_one]
      rw [show t/(2*t) = 1/2 by field_simp; ring]
      have hn : ∑ x ∈ inside c z (2*t), w x ≤ 1000*t^2 := nearSum R c z hR hh hz hm'
      linarith only [hn, sq_nonneg t]
    | succ j ih =>
      let k : ℝ := 2*t*2^j
      have hp2 : (1:ℝ) ≤ 2^j := one_le_pow_of_one_le (by norm_num) _
      have hk : t ≤ k := by dsimp [k]; nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hp2), hp.le]
      have kp := hp.trans_le hk
      obtain ⟨sub,diff⟩ := extend_disc c z kp.le
      have hs := shellBound R c z m hR hh hz (ht.trans hk)
      have hd : ∑ x ∈ inside c z (k*2) \ inside c z k, w x ≤ 50*t^2*(t/k)^2 := calc
        _ ≤ ∑ x ∈ spatialShell c z k, w x := sum_le_sum_of_subset_of_nonneg diff (fun x _ _ => hw x)
        _ ≤ 50*k^2*((t/k)^2)^m := hs
        _ ≤ 50*k^2*((t/k)^2)^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one 2 (by positivity) ((div_le_one kp).2 hk)) hm
        _ = _ := by field_simp; ring
      rw [pow_succ, ← mul_assoc]
      change (∑ x ∈ inside c z (k*2), w x) + 100*t^2*(t/(k*2))^2 ≤ _
      rw [← sum_sdiff sub (f := w), show t/(k*2) = (t/k)/2 by ring]
      change (∑ x ∈ inside c z k, w x) + 100*t^2*(t/k)^2 ≤ _ at ih
      nlinarith only [hd, ih, mul_nonneg (sq_nonneg t) (sq_nonneg (t/k))]
  obtain ⟨j,hall⟩ := discs_exhaust c z ht
  have hend := dyad j
  rw [hall] at hend
  exact (le_add_of_nonneg_right (by positivity)).trans hend

/-- The first moment only pays for the shells between the bond length and the cutoff. -/
theorem singleFirst {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) :
    ∑ x : Square n, singleCost R c x (x+z) ≤
      (1000+50*(Real.log (R/min h R)/Real.log 2))*(min h R)^2 := by
  classical
  let t := min h R
  let w := fun x => singleCost R c x (x+z)
  have ht : 1 ≤ t := le_min hh hR
  have hp := zero_lt_one.trans_le ht
  have hw (x : Square n) : 0 ≤ w x := sub_nonneg.mpr (Real.one_le_cosh _)
  have dyad (j : ℕ) : ∑ x ∈ inside c z (2*t*2^j), w x ≤ (1000+50*(j:ℝ))*t^2 := by
    induction j with
    | zero => simpa only [pow_zero,mul_one,Nat.cast_zero,mul_zero,add_zero,pow_one] using
        nearSum R c z hR hh hz (show 1 ≤ 3 by decide)
    | succ j ih =>
      let k : ℝ := 2*t*2^j
      have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow_of_one_le (by norm_num) _)
      have kp := zero_lt_one.trans_le hk
      obtain ⟨sub,diff⟩ := extend_disc c z kp.le
      have hdiff : ∑ x ∈ inside c z (k*2) \ inside c z k, w x ≤ 50*t^2 := calc
        _ ≤ ∑ x ∈ spatialShell c z k, w x := sum_le_sum_of_subset_of_nonneg diff (fun x _ _ => hw x)
        _ ≤ 50*k^2*(t/k)^2 := by simpa only [pow_one] using shellBound R c z 1 hR hh hz hk
        _ = _ := by field_simp; ring
      rw [pow_succ, ← mul_assoc, Nat.cast_succ]
      change ∑ x ∈ inside c z (k*2), w x ≤ _
      rw [← sum_sdiff sub (f := w)]
      change ∑ x ∈ inside c z k, w x ≤ _ at ih
      linarith only [hdiff, ih]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hp).2 (min_le_right h R)) (show (1:ℝ)<2 by norm_num)
  have hcut : R ≤ 2*t*2^j := by
    have h' := (div_le_iff₀ hp).1 hj'.le
    rw [pow_succ] at h'
    linarith
  have hloc : ∑ x ∈ inside c z (2*t*2^j), w x = ∑ x : Square n, w x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hnot : ¬ nearRadius c x (x+z) ≤ 2*t*2^j := fun he => hx (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact single_off R c x (x+z) (hcut.trans (lt_of_not_ge hnot).le)
  have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hjlog := (le_div_iff₀ hlog).2 (Real.le_log_of_pow_le (by norm_num) hj)
  rw [← hloc]
  exact (dyad j).trans (by dsimp only [t] at *; gcongr)

/-- The factor 2π converts the physical logarithmic probe to turns for the angular integral. -/
def outerTurns {n : ℕ} (R b : ℝ) (c d : Square n) (i : XYContour.Sites (n*(n+2))) :=
  b*(logPeak R c (XYIteration.squareLabel n i)-logPeak R d (XYIteration.squareLabel n i))/(2*Real.pi)

theorem outerRadians {n : ℕ} (R b : ℝ) (c d x y : Square n) :
    XYContour.radians (outerTurns R b c d) ((XYIteration.squareLabel n).symm x)
      ((XYIteration.squareLabel n).symm y) = b*((logPeak R c x-logPeak R d x)-(logPeak R c y-logPeak R d y)) := by
  simp only [XYContour.radians, outerTurns, Equiv.apply_symm_apply]
  field_simp [Real.pi_ne_zero]
  ring

theorem outerDrop {n : ℕ} {R : ℝ} (b : ℝ) (c d : Square n) (hR : 1 ≤ R) (hcd : R ≤ length c d) :
    XYContour.radians (outerTurns R b c d) ((XYIteration.squareLabel n).symm c)
      ((XYIteration.squareLabel n).symm d) = 2*b*Real.log R := by
  have hdc : R ≤ length d c := by rwa [length_symm]
  rw [outerRadians]
  simp [logPeak, base, length_self, hR, min_eq_right (hcd.trans (le_max_left ..)),
    min_eq_right (hdc.trans (le_max_left ..))]
  ring

abbrev cost {n : ℕ} (field : XYContour.Sites (n*(n+2)) → ℝ) (e : Square n × Square n) :=
  XYContour.twistCost (XYIteration.squareEnds n) field e

private theorem outerPoint {n : ℕ} (R b : ℝ) (c d x y : Square n) (hb : 0 ≤ b) (hb' : b ≤ 1/6) (m : ℕ) :
    (cost (outerTurns R b c d) (x,y))^m ≤
      ((6*b)^2)^m*((singleCost R c x y)^m+(singleCost R d x y)^m) := by
  let u := logPeak R c x-logPeak R c y
  let v := logPeak R d x-logPeak R d y
  have hc := XYTwist.twoProfileCost (u/6) (v/6)
  have hc' : Real.cosh (u/6-v/6)-1 ≤ (singleCost R c x y+singleCost R d x y)/2 := by
    simpa only [singleCost, show 2*(u/6)=u/3 by ring,show 2*(v/6)=v/3 by ring] using hc
  have hscale := XYMarginal.costScale (show 0 ≤ 6*b by positivity) (show 6*b ≤ 1 by linarith) (u/6-v/6)
  have harg : b*((logPeak R c x-logPeak R d x)-(logPeak R c y-logPeak R d y)) = 6*b*(u/6-v/6) := by
    dsimp [u,v]; ring
  have hmax : cost (outerTurns R b c d) (x,y) ≤ (6*b)^2*max (singleCost R c x y) (singleCost R d x y) := by
    simp only [cost, XYContour.twistCost, XYIteration.squareEnds, outerRadians, harg]
    refine hscale.trans (mul_le_mul_of_nonneg_left (hc'.trans ?_) (sq_nonneg _))
    linarith only [le_max_left (singleCost R c x y) (singleCost R d x y),
      le_max_right (singleCost R c x y) (singleCost R d x y)]
  have hm := pow_le_pow_left (XYContour.twistCost_nonneg ..) hmax m
  rw [mul_pow] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (singleCost R c x y) (singleCost R d x y) with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) _)

private theorem pairSum {n : ℕ} (R b : ℝ) (c d z : Square n) (hb : 0 ≤ b) (hb' : b ≤ 1/6)
    (m : ℕ) {B : ℝ} (hB : ∀ e : Square n, ∑ x, (singleCost R e x (x+z))^m ≤ B) :
    ∑ x, (cost (outerTurns R b c d) (x,x+z))^m ≤ ((6*b)^2)^m*(2*B) := by
  calc
    _ ≤ ∑ x, ((6*b)^2)^m*((singleCost R c x (x+z))^m+(singleCost R d x (x+z))^m) :=
      sum_le_sum (fun x _ => outerPoint R b c d x (x+z) hb hb' m)
    _ = _ := by rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((add_le_add (hB c) (hB d)).trans_eq (two_mul B).symm) (by positivity)

theorem outerMoment {n : ℕ} (R b : ℝ) (c d z : Square n) {h : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) (hb : 0 ≤ b) (hb' : b ≤ 1/6)
    (hm : 2 ≤ m) (hm' : m ≤ 3) :
    ∑ x, (cost (outerTurns R b c d) (x,x+z))^m ≤ ((6*b)^2)^m*(2200*(min h R)^2) := by
  convert pairSum R b c d z hb hb' m (fun e => singleMoment R e z hR hh hz hm hm') using 1
  ring

theorem outerFirst {n : ℕ} (R b : ℝ) (c d z : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) (hb : 0 ≤ b) (hb' : b ≤ 1/6) :
    ∑ x, cost (outerTurns R b c d) (x,x+z) ≤
      (6*b)^2*(2*((1000+50*(Real.log (R/min h R)/Real.log 2))*(min h R)^2)) := by
  simpa only [pow_one] using pairSum R b c d z hb hb' 1 (fun e => by
    simpa only [pow_one] using singleFirst R e z hR hh hz)

#print axioms outerDrop
#print axioms outerFirst
#print axioms outerMoment

end XYMarginalOuter
