import XYMarginalEnergies

/-! Physical interaction on the two sides of the trial radius M.  For h > M,
g h^(-4+δ) ≤ (G/M) h^(-3) whenever g M^δ = G and δ ≤ 1.  The displacement
sum of this majorant is O(G/M²), uniformly in the side of the periodic square. -/
noncomputable section
open Finset XYMagnetization XYMarginalLattice XYMarginalShells XYMarginalEnergies XYMarginal
open scoped BigOperators
namespace XYDetunedTail

private def thirdTail {n : ℕ} (M : ℝ) (z : Square n) : ℝ :=
  if M < radius z then 1/(radius z)^3 else 0

private theorem thirdNonneg {n : ℕ} (M : ℝ) (z : Square n) : 0 ≤ thirdTail M z := by
  have := radius_one z
  unfold thirdTail
  split_ifs <;> positivity

/-- On each annulus [k,2k] the displacement sum is at most 50/k.
The residual term 100/k telescopes over annuli starting at M. -/
private theorem thirdSum (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∑ z : Square n, thirdTail M z ≤ 100/M := by
  let o : Square n := 0
  have he (z : Square n) : nearRadius o z (z+o) = radius z := by
    simp [nearRadius, radius, o]
  have dyad (j : ℕ) :
      (∑ z ∈ inside o o (M*2^j), thirdTail M z) + 100/(M*2^j) ≤ 100/M := by
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      have hz : ∑ z ∈ inside o o M, thirdTail M z = 0 := by
        apply sum_eq_zero
        intro z hz
        have hle := (mem_filter.mp hz).2
        rw [he] at hle
        exact if_neg (not_lt.mpr hle)
      rw [hz, zero_add]
    | succ j ih =>
      let k := M*2^j
      have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hM (one_le_pow_of_one_le (by norm_num) j)
      have hp := zero_lt_one.trans_le hk
      obtain ⟨sub, diff⟩ := extend_disc o o hp.le
      have shell : ∑ z ∈ spatialShell o o k, thirdTail M z ≤ 50/k := by
        calc
          _ ≤ ∑ _z ∈ spatialShell o o k, 1/k^3 := by
            apply sum_le_sum
            intro z hz
            have hle := (mem_filter.mp hz).2.1
            rw [he] at hle
            unfold thirdTail
            split_ifs
            · exact one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left hp.le hle _)
            · positivity
          _ = ((spatialShell o o k).card:ℝ)*(1/k^3) := by simp
          _ ≤ 50*k^2*(1/k^3) := mul_le_mul_of_nonneg_right (spatialShell_card o o hk) (by positivity)
          _ = _ := by field_simp; ring
      have hd := (sum_le_sum_of_subset_of_nonneg diff (fun z _ _ => thirdNonneg M z)).trans shell
      rw [pow_succ, ← mul_assoc]
      change (∑ z ∈ inside o o (k*2), thirdTail M z) + 100/(k*2) ≤ 100/M
      rw [← sum_sdiff sub (f := thirdTail M), show 100/(k*2) = 50/k by ring]
      change (∑ z ∈ inside o o k, thirdTail M z) + 100/k ≤ 100/M at ih
      rw [show 100/k = 50/k + 50/k by ring] at ih
      linarith only [ih, hd]
  obtain ⟨j, hj⟩ := discs_exhaust o o hM
  have all := dyad (j+1)
  rw [show M*2^(j+1) = 2*M*2^j by rw [pow_succ]; ring, hj] at all
  exact (le_add_of_nonneg_right (by positivity)).trans all

theorem physicalNonneg {K g δ : ℝ} {n : ℕ} (hK : 0 ≤ K) (hg : 0 < g) (e : Edge n) :
    0 ≤ squareWeight K g δ e := by
  unfold squareWeight
  split_ifs <;> positivity

private theorem radius_eq {n : ℕ} (x z : Square n) :
    radius z = max (Real.sqrt (squareDistSq (x,x+z) : ℝ)) 1 := by
  rw [← stepSep x z]
  exact congrArg (fun u : ℝ => max u 1) (length_eq x (x+z))

private theorem longWeight {n : ℕ} (K g δ : ℝ) (x z : Square n)
    (hd : 1 < squareDistSq (x,x+z)) :
    squareWeight K g δ (x,x+z) = (g*(radius z)^δ/(radius z)^4)/2 := by
  have hp := zero_lt_one.trans_le (radius_one z)
  have hr : 1 ≤ (squareDistSq (x,x+z) : ℝ) := by exact_mod_cast hd.le
  have hs : (radius z)^2 = (squareDistSq (x,x+z) : ℝ) := by
    have hroot : 1 ≤ Real.sqrt (squareDistSq (x,x+z) : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
    rw [radius_eq x z, max_eq_left hroot, Real.sq_sqrt (zero_le_one.trans hr)]
  rw [squareWeight, if_neg (ne_of_gt hd), if_pos hd, ← hs, ← Real.rpow_two,
      ← Real.rpow_mul hp.le, show (2:ℝ)*((-4+δ)/2) = δ-4 by ring,
      Real.rpow_sub hp, show (radius z)^(4:ℝ) = (radius z)^4 by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (radius z) 4]
  ring

/-- The short displacements satisfy the marginal envelope.  The nonnegative
majorant on all longer displacements is independent of the bond origin. -/
theorem physicalTail {K g G δ M : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/8) (hM : 1 ≤ M) (hscale : g*M^δ = G) (n : ℕ) :
    TailBound (fun e : Edge n => if sep e ≤ M then squareWeight K g δ e else 0) (K+G) ∧
    ∃ w : Square n → ℝ, (∀ z, 0 ≤ w z) ∧
      (∀ x z, M < radius z → squareWeight K g δ (x,x+z) ≤ w z) ∧
      (∑ z, w z)*M^2 ≤ 1000*(K+G) := by
  have mp := zero_lt_one.trans_le hM
  have hG : 0 < G := hscale ▸ mul_pos hg (Real.rpow_pos_of_pos mp δ)
  constructor
  · constructor
    · intro e
      split_ifs
      · exact physicalNonneg hK hg e
      · exact le_rfl
    · intro x z
      have hp := zero_lt_one.trans_le (radius_one z)
      rw [stepSep]
      split_ifs with h
      · by_cases hd : 1 < squareDistSq (x,x+z)
        · rw [longWeight K g δ x z hd]
          have he : g*(radius z)^δ ≤ G :=
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le h hδ.le) hg.le).trans_eq hscale
          exact (half_le_self (by positivity : 0 ≤ g*(radius z)^δ/(radius z)^4)).trans
            (div_le_div_of_nonneg_right (he.trans (le_add_of_nonneg_left hK)) (by positivity))
        · unfold squareWeight
          simp only [if_neg hd]
          split_ifs with he
          · rw [radius_eq x z, he]
            simp only [Nat.cast_one, Real.sqrt_one, max_self, one_pow, div_one]
            linarith
          · positivity
      · positivity
  · refine ⟨fun z => G/M * thirdTail M z, fun z => mul_nonneg (by positivity) (thirdNonneg M z), ?_, ?_⟩
    · intro x z h
      have hp := mp.trans h
      have hd : 1 < squareDistSq (x,x+z) := by
        by_contra hf
        have hle : (squareDistSq (x,x+z) : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hf
        have hs : Real.sqrt (squareDistSq (x,x+z) : ℝ) ≤ 1 := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hle
        rw [radius_eq x z, max_eq_right hs] at h
        exact h.not_le hM
      have he : (radius z)^δ/radius z ≤ M^δ/M := by
        simpa only [Real.rpow_sub hp, Real.rpow_sub mp, Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_nonpos mp h.le (show δ-1 ≤ 0 by linarith)
      change squareWeight K g δ (x,x+z) ≤ G/M * thirdTail M z
      rw [longWeight K g δ x z hd, thirdTail, if_pos h]
      calc
        _ ≤ g*(radius z)^δ/(radius z)^4 := half_le_self (by positivity)
        _ = (g*((radius z)^δ/radius z)) * (1/(radius z)^3) := by ring
        _ ≤ (g*(M^δ/M)) * (1/(radius z)^3) := by gcongr
        _ = _ := by rw [← hscale]; ring
    · rw [← mul_sum]
      calc
        _ ≤ G/M * (100/M) * M^2 := by gcongr; exact thirdSum n hM
        _ = 100*G := by field_simp; ring
        _ ≤ _ := by linarith

#print axioms physicalTail
end XYDetunedTail
