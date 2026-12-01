import XYMarginalOuter

/-! Sums over physical displacements, including the zero displacement with radius one.
All bounds are independent of the side of the periodic square. -/

noncomputable section
open Finset XYMagnetization XYMarginalLattice
open scoped BigOperators
namespace XYMarginalShells

def radius {n : ℕ} (z : Square n) := base 0 z
theorem radius_one {n : ℕ} (z : Square n) : 1 ≤ radius z := le_max_right ..
theorem step_le {n : ℕ} (z : Square n) : length 0 z ≤ radius z := le_max_left ..

def level (r : ℝ) : ℕ :=
  if hr : 1 ≤ r then Classical.choose (exists_nat_pow_near hr (show (1:ℝ)<2 by norm_num)) else 0

theorem level_spec {r : ℝ} (hr : 1 ≤ r) :
    (2:ℝ)^level r ≤ r ∧ r < 2^(level r+1) := by
  simp only [level,dif_pos hr]
  exact Classical.choose_spec (exists_nat_pow_near hr (show (1:ℝ)<2 by norm_num))

def band (n j : ℕ) := univ.filter (fun z : Square n => level (radius z) = j)

theorem byLevel {n : ℕ} (f : Square n → ℝ) : ∃ N : ℕ,
    ∑ z, f z = ∑ j ∈ range N, ∑ z ∈ band n j, f z := by
  classical
  refine ⟨univ.sup (fun z : Square n => level (radius z))+1, ?_⟩
  simp only [band, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have hm : level (radius z) < univ.sup (fun u : Square n => level (radius u))+1 :=
    Nat.lt_succ_of_le (le_sup (f := fun u : Square n => level (radius u)) (mem_univ z))
  simp [hm]

private theorem bounds {n j : ℕ} {z : Square n} (hz : z ∈ band n j) :
    (2:ℝ)^j ≤ radius z ∧ radius z ≤ 2*2^j := by
  have h := level_spec (radius_one z)
  rw [(mem_filter.mp hz).2, pow_succ] at h
  exact ⟨h.1, by linarith only [h.2]⟩

private theorem card_band (n j : ℕ) : ((band n j).card:ℝ) ≤ 50*((2:ℝ)^j)^2 := by
  have hs : band n j ⊆ spatialShell (0 : Square n) 0 ((2:ℝ)^j) := by
    intro z hz
    apply mem_filter.mpr
    simpa [nearRadius, radius] using And.intro (mem_univ z) (bounds hz)
  have hc : ((band n j).card:ℝ) ≤ (↑(spatialShell (0 : Square n) 0 ((2:ℝ)^j)).card:ℝ) := by
    exact_mod_cast card_le_card hs
  exact hc.trans (spatialShell_card 0 0 (one_le_pow_of_one_le (by norm_num) j))

private theorem Htwo (j : ℕ) : H ((2:ℝ)^j) = 1+(j:ℝ)*Real.log 2 := by simp [H,Real.log_pow]
private theorem logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem oneBand (n j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ z ∈ band n j, 1/((radius z)^2*(H (radius z))^s) ≤ 50/(1+(j:ℝ)*Real.log 2)^s := by
  let k : ℝ := 2^j
  have hk : 1 ≤ k := one_le_pow_of_one_le (by norm_num) j
  have hp := zero_lt_one.trans_le hk
  have hH := Hpos hk
  rw [← Htwo]
  calc
    _ ≤ ∑ _z ∈ band n j, 1/(k^2*(H k)^s) := by
      apply sum_le_sum
      intro z hz
      have hkr : k ≤ radius z := (bounds hz).1
      apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hp) (Real.rpow_pos_of_pos hH _))
      exact mul_le_mul (pow_le_pow_left hp.le hkr 2) (Real.rpow_le_rpow hH.le (Hmono hk hkr) hs)
        (Real.rpow_nonneg hH.le _) (sq_nonneg _)
    _ = ((band n j).card:ℝ)*(1/(k^2*(H k)^s)) := by simp
    _ ≤ 50*k^2*(1/(k^2*(H k)^s)) := mul_le_mul_of_nonneg_right (card_band n j) (by positivity)
    _ = _ := by change _ = 50/(H k)^s; field_simp; ring

def fastBudget (p : ℝ) := (50/(Real.log 2)^(1+p))*∑' j : ℕ, 1/((j:ℝ)+1)^(1+p)

theorem fastBudget_nonneg (p : ℝ) : 0 ≤ fastBudget p := by
  have := logTwo
  exact mul_nonneg (by positivity) (tsum_nonneg (fun j => by positivity))

theorem fastSum (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ z : Square n, 1/((radius z)^2*(H (radius z))^(1+p)) ≤ fastBudget p := by
  have hc := logTwo
  have hc' : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hs : 0 ≤ 1+p := by linarith
  obtain ⟨N,hN⟩ := byLevel (n := n) (fun z => 1/((radius z)^2*(H (radius z))^(1+p)))
  rw [hN]
  calc
    _ ≤ ∑ j ∈ range N, (50/(Real.log 2)^(1+p))*(1/((j:ℝ)+1)^(1+p)) := by
      apply sum_le_sum
      intro j _
      refine (oneBand n j hs).trans ?_
      have hl : Real.log 2*((j:ℝ)+1) ≤ 1+(j:ℝ)*Real.log 2 := by linarith
      have hj : 0 < (j:ℝ)+1 := by positivity
      calc 50/(1+(j:ℝ)*Real.log 2)^(1+p) ≤ 50/(Real.log 2*((j:ℝ)+1))^(1+p) :=
             div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (mul_pos hc hj) _)
               (Real.rpow_le_rpow (mul_pos hc hj).le hl hs)
           _ = _ := by rw [Real.mul_rpow hc.le hj.le]; ring
    _ = (50/(Real.log 2)^(1+p))*∑ j ∈ range N, 1/((j:ℝ)+1)^(1+p) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_tsum _ (fun _ _ => by positivity)
      (XYMarginal.middleShellBudget hp)) (by positivity)

theorem squareSum (n : ℕ) : ∑ z : Square n, 1/((radius z)^2*(H (radius z))^2) ≤ fastBudget 1 := by
  simpa only [show (1:ℝ)+1=2 by norm_num,Real.rpow_two] using fastSum n (show (0:ℝ)<1 by norm_num)

private theorem harmonicLog {c : ℝ} (hc : 0<c) (k : ℕ) :
    ∑ j ∈ range (k+1), 1/(1+(j:ℝ)*c) ≤ 1+Real.log (1+(k:ℝ)*c)/c := by
  induction k with
  | zero => simp
  | succ k ih =>
    let X := 1+(k:ℝ)*c
    have hX : 0<X := by dsimp [X]; positivity
    have hXc := add_pos hX hc
    have hs : 1/(X+c) ≤ (Real.log (X+c)-Real.log X)/c := by
      apply (le_div_iff₀ hc).2
      rw [← Real.log_div hXc.ne' hX.ne']
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hXc hX))
      rw [inv_div]
      apply le_of_eq
      field_simp
    rw [sum_range_succ, Nat.cast_succ, show 1+((k:ℝ)+1)*c=X+c by dsimp [X]; ring]
    change ∑ j ∈ range (k+1), 1/(1+(j:ℝ)*c) ≤ 1+Real.log X/c at ih
    rw [sub_div] at hs
    linarith only [ih,hs]

theorem slowSum (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∑ z : Square n, (if radius z ≤ R then 1/((radius z)^2*H (radius z)) else 0) ≤
      50*(1+Real.log (H R)/Real.log 2) := by
  classical
  let f := fun z : Square n => if radius z ≤ R then 1/((radius z)^2*H (radius z)) else 0
  obtain ⟨N,hN⟩ := byLevel f
  let m := level R
  have hm := level_spec hR
  have hc := logTwo
  change ∑ z, f z ≤ _
  rw [hN]
  calc
    _ ≤ ∑ j ∈ range N, (if j ≤ m then 50/(1+(j:ℝ)*Real.log 2) else 0) := by
      apply sum_le_sum
      intro j _
      split_ifs with hj
      · have hbound : ∑ z ∈ band n j, f z ≤ ∑ z ∈ band n j, 1/((radius z)^2*H (radius z)) := by
          apply sum_le_sum
          intro z _
          have := Hpos (radius_one z)
          dsimp [f]
          split_ifs <;> first | rfl | positivity
        exact hbound.trans (by simpa only [Real.rpow_one] using oneBand n j (show (0:ℝ)≤1 by norm_num))
      · apply le_of_eq
        apply sum_eq_zero
        intro z hz
        have hpow : (2:ℝ)^(m+1) ≤ 2^j := pow_le_pow_right (by norm_num) (by omega)
        have hlt : R < radius z := hm.2.trans_le (hpow.trans (bounds hz).1)
        simp [f,not_le.mpr hlt]
    _ = 50*∑ j ∈ (range N).filter (fun j => j ≤ m), 1/(1+(j:ℝ)*Real.log 2) := by
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ ≤ 50*∑ j ∈ range (m+1), 1/(1+(j:ℝ)*Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))
        (fun j _ _ => by positivity)
    _ ≤ 50*(1+Real.log (1+(m:ℝ)*Real.log 2)/Real.log 2) := by gcongr; exact harmonicLog hc m
    _ ≤ _ := by
      have he : 1+(m:ℝ)*Real.log 2 ≤ H R := add_le_add_left (Real.le_log_of_pow_le (by norm_num) hm.1) 1
      gcongr

/-- Restore the full logarithm H(h) after a trial radius is clipped to t. -/
def gain (m : ℕ) : ℝ := (Nat.factorial (2*m):ℝ)*Real.exp 1

theorem gain_nonneg (m : ℕ) : 0 ≤ gain m := by unfold gain; positivity

theorem capGain {t h : ℝ} (ht : 1 ≤ t) (hth : t ≤ h) (m : ℕ) :
    (H h)^(2*m)*(t^2/(H t)^(2*m)) ≤ gain m*h^2 := by
  have tp := zero_lt_one.trans_le ht
  have hp := tp.trans_le hth
  have hH := Hpos ht
  have hHh := Hpos (ht.trans hth)
  have hs : 0 ≤ Real.log (h/t) := Real.log_nonneg ((one_le_div tp).2 hth)
  have hr : H h/H t ≤ 1+Real.log (h/t) := by
    apply (div_le_iff₀ hH).2
    have hhlog := Real.log_div hp.ne' tp.ne'
    have hHt : 1 ≤ H t := by unfold H; linarith only [Real.log_nonneg ht]
    have he : H h = H t+Real.log (h/t) := by rw [hhlog]; unfold H; ring
    rw [he]
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hHt)]
  have he := Real.pow_div_factorial_le_exp (1+Real.log (h/t)) (by linarith) (2*m)
  have hfac : (0:ℝ)<(Nat.factorial (2*m):ℝ) := by positivity
  have he' := (div_le_iff₀ hfac).1 he
  rw [Real.exp_add, Real.exp_log (div_pos hp tp)] at he'
  calc
    _ = (H h/H t)^(2*m)*t^2 := by rw [div_pow]; ring
    _ ≤ (1+Real.log (h/t))^(2*m)*t^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left (div_nonneg hHh.le hH.le) hr _) (sq_nonneg _)
    _ ≤ (Real.exp 1*(h/t)*(Nat.factorial (2*m):ℝ))*t^2 := mul_le_mul_of_nonneg_right he' (sq_nonneg _)
    _ = gain m*(h*t) := by unfold gain; field_simp; ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hth hp.le) (gain_nonneg m)

#print axioms fastSum
#print axioms slowSum
end XYMarginalShells
