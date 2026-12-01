import XYMarginalEnergies

/-! Algebraic decay of the physical zero-field angular integral on the square torus.
The constants are chosen before the volume, the couplings in that volume, and the sources. -/
noncomputable section
open Finset Filter XYMagnetization XYMarginalLattice XYMarginalOuter XYMarginalShells
open XYMarginalEnergies XYContour XYMarginal
open XYResponse
open scoped BigOperators Topology
namespace XYMarginalTheorem

private abbrev probe {n : ℕ} (ε : ℝ) (e : Edge n) := probeTurns (sep e) ε e.1 e.2
private abbrev outer {n : ℕ} (b : ℝ) (e : Edge n) := outerTurns (sep e) b e.1 e.2

private theorem probeSource {n : ℕ} (ε : ℝ) (e : Edge n) :
    radians (probe ε e) ((XYIteration.squareEnds n e).1) ((XYIteration.squareEnds n e).2)
      = ε*(2*Real.log (H (sep e))) := by
  by_cases h : 1 ≤ length e.1 e.2
  · exact probeDrop ε e.1 e.2 (sep_one e) (max_eq_left h).le
  · have he : sep e = 1 := max_eq_right (le_of_not_ge h)
    have hz (x y : Square n) : peak 1 x y = 0 := by
      rw [peak,min_eq_right (show 1 ≤ base x y from le_max_right ..),sub_self]
    simp only [probe,he,XYIteration.squareEnds,probeRadians,hz,H,Real.log_one,add_zero,
      sub_self,mul_zero,Real.log_one]

private theorem outerSource {n : ℕ} (b : ℝ) (e : Edge n) :
    radians (outer b e) ((XYIteration.squareEnds n e).1) ((XYIteration.squareEnds n e).2)
      = 2*b*Real.log (sep e) := by
  by_cases h : 1 ≤ length e.1 e.2
  · exact outerDrop b e.1 e.2 (sep_one e) (max_eq_left h).le
  · have he : sep e = 1 := max_eq_right (le_of_not_ge h)
    have hz (x y : Square n) : logPeak 1 x y = 0 := by
      rw [logPeak,min_eq_right (show 1 ≤ base x y from le_max_right ..),sub_self]
    simp only [outer,he,XYIteration.squareEnds,outerRadians,hz,sub_self,mul_zero,Real.log_one]

private theorem expShift (U p : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.exp (U-p*Real.log r) = Real.exp U/r^p := by
  rw [Real.exp_sub,Real.rpow_def_of_pos hr,mul_comm p]

private def pairBudget (G : ℝ) := G*((2*momentC 2)*fastBudget 1)
private def tripleBudget (G : ℝ) := G*((3*momentC 3)*fastBudget 1)
private def innerBudget (G : ℝ) := bareConst G+2*pairBudget G+tripleBudget G
private def middleBudget (G A p : ℝ) := G*((A*(nearC+farC))*fastBudget p)+A*pairBudget G

private theorem tiltFactor {t c : ℝ} (ht : t ≤ 1) (hc : 0 ≤ c) : 1+t*c ≤ 1+c :=
  add_le_add_left (mul_le_of_le_one_left hc ht) _

private theorem innerTilt {n : ℕ} {J : Edge n → ℝ} {G : ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    (a w : Field n) (ha2 : Plain a 2) (ha3 : Plain a 3) (hw2 : Plain w 2) (hw3 : Plain w 3)
    {t u ε : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (f : Edge n) :
    ∑ k, tilted (XYIteration.squareEnds n) (tilted (XYIteration.squareEnds n) J a t) w u k*cost (probe ε f) k
      ≤ innerBudget G + seedCoeff G*ε^2*Real.log (H (sep f)) := by
  let v := probe ε f
  have hv2 := innerWeighted (sep f) ε f.1 f.2 (sep_one f) hε hε' (m := 2) le_rfl
  have hv3 := innerWeighted (sep f) ε f.1 f.2 (sep_one f) hε hε' (m := 3) (by decide)
  calc
    _ ≤ ∑ k, (J k*cost v k + J k*(cost a k*cost v k) + J k*(cost w k*cost v k) +
        J k*(cost a k*cost w k*cost v k)) := by
      apply sum_le_sum
      intro k _
      have ha := twistCost_nonneg (XYIteration.squareEnds n) a k
      have hw := twistCost_nonneg (XYIteration.squareEnds n) w k
      have hv := twistCost_nonneg (XYIteration.squareEnds n) v k
      change J k*(1+t*cost a k)*(1+u*cost w k)*cost v k ≤ _
      have hh := mul_le_mul (tiltFactor ht.2.le ha) (tiltFactor hu.2.le hw)
        (add_nonneg zero_le_one (mul_nonneg hu.1.le hw)) (add_nonneg zero_le_one ha)
      calc
        _ = J k*((1+t*cost a k)*(1+u*cost w k))*cost v k := by ring
        _ ≤ J k*((1+cost a k)*(1+cost w k))*cost v k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (hJ.nonneg k)) hv
        _ = _ := by ring
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ ε^2*(bareConst G+seedCoeff G*Real.log (H (sep f)))+pairBudget G+pairBudget G+tripleBudget G :=
      add_le_add (add_le_add (add_le_add (bareEnergy hG hJ _ ε f.1 f.2 (sep_one f) hε hε')
        (pairEnergy hG hJ ha2 hv2)) (pairEnergy hG hJ hw2 hv2)) (tripleEnergy hG hJ ha3 hw3 hv3)
    _ ≤ _ := by
      have hbare := mul_le_of_le_one_left (bareConst_pos hG) (pow_le_one 2 hε hε')
      unfold innerBudget
      linarith only [show ε^2*bareConst G ≤ bareConst G from hbare]

private theorem middleTilt {n : ℕ} {J : Edge n → ℝ} {G : ℝ} (hG : 0 ≤ G) (hJ : TailBound J G)
    (a : Field n) (ha : Plain a 2) {t A p : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hA : 0 ≤ A) (hp : 0 < p) (e : Edge n) :
    ∑ k, tilted (XYIteration.squareEnds n) J a t k*cost (probe 1 e) k*heat A p k ≤ middleBudget G A p := by
  let w := probe 1 e
  have hw := innerWeighted (sep e) 1 e.1 e.2 (sep_one e) zero_le_one le_rfl (m := 2) le_rfl
  calc
    _ ≤ ∑ k, (J k*(cost w k*heat A p k) + A*(J k*(cost a k*cost w k))) := by
      apply sum_le_sum
      intro k _
      have ha' := twistCost_nonneg (XYIteration.squareEnds n) a k
      have hw' := twistCost_nonneg (XYIteration.squareEnds n) w k
      have hq : t*heat A p k ≤ A :=
        (mul_le_of_le_one_left (heat_nonneg hA p k) ht.2.le).trans (heat_le hA hp.le k)
      change J k*(1+t*cost a k)*cost w k*heat A p k ≤ _
      calc
        _ = J k*(cost w k*heat A p k)+(t*heat A p k)*(J k*(cost a k*cost w k)) := by ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hq
          (mul_nonneg (hJ.nonneg k) (mul_nonneg ha' hw'))) _
    _ = _ := by rw [sum_add_distrib,← mul_sum]
    _ ≤ _ := add_le_add (middleSingle hG hJ _ e.1 e.2 (sep_one e) hA hp)
      (mul_le_mul_of_nonneg_left (pairEnergy hG hJ ha hw) hA)

/-- A common inverse fourth-power envelope implies volume-uniform algebraic decay.
No site-translation symmetry or deterministic field estimates are hypotheses. -/
theorem algebraicOfEnvelope (G : ℝ) (hG : 0 ≤ G) :
    ∃ b : ℝ, 0 < b ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (J : Edge n → ℝ), TailBound J G → ∀ e : Edge n,
      |corr (XYIteration.squareEnds n) J ((XYIteration.squareEnds n e).1) ((XYIteration.squareEnds n e).2)|
        ≤ A/(sep e)^b := by
  let ε := (1+seedCoeff G)⁻¹
  let p := ε+ε^2
  obtain ⟨hε,hε',hmargin,hp⟩ := seedMargin (seedCoeff_pos hG)
  let A₀ := Real.exp (innerBudget G)
  let A₁ := Real.exp (middleBudget G A₀ p)
  let D := G*(A₁*outerC*fastBudget 1)
  have hD : 0 ≤ D := mul_nonneg hG (mul_nonneg (mul_nonneg (Real.exp_nonneg _) outerC_nonneg) (fastBudget_nonneg 1))
  let b : ℝ := min (1/6) (1/(1+D))
  have hd : 0 < 1+D := by linarith
  have hb : 0 < b := lt_min (by norm_num) (one_div_pos.mpr hd)
  have hb' : b ≤ 1/6 := min_le_left ..
  have hbD : D*b ≤ 1 := by
    have h := (le_div_iff₀ hd).mp (min_le_right (1/6) (1/(1+D)))
    change b*(1+D) ≤ 1 at h
    nlinarith only [h,hb.le]
  refine ⟨b,hb,Real.exp (D*b^2),Real.exp_pos _,?_⟩
  intro n J hJ s
  let a := outer b s
  have ha2 := outerPlain (sep s) b s.1 s.2 (sep_one s) hb.le hb' (m := 2) le_rfl (by decide)
  have ha3 := outerPlain (sep s) b s.1 s.2 (sep_one s) hb.le hb' (m := 3) (by decide) le_rfl
  have hcorr := threeContours (XYIteration.squareEnds n) J (heat A₀ p) (heat A₁ 2) hJ.nonneg a
    ((XYIteration.squareEnds n s).1) ((XYIteration.squareEnds n s).2)
  apply (hcorr ?_).trans
  · rw [← expShift _ _ (zero_lt_one.trans_le (sep_one s))]
    apply Real.exp_le_exp.mpr
    have he := outerEnergy hG hJ (sep s) b s.1 s.2 (sep_one s) hb.le hb' (Real.exp_nonneg (middleBudget G A₀ p))
    have hsum : ∑ e, J e*cost a e*heat A₁ 2 e ≤ D*b^2*(1+Real.log (sep s)) := by
      simpa only [D,A₁,a,mul_assoc] using he
    change -radians (outer b s) _ _ + _ ≤ _
    rw [outerSource]
    have hlog := Real.log_nonneg (sep_one s)
    nlinarith only [hsum,mul_nonneg (sub_nonneg.mpr hbD) (mul_nonneg hb.le hlog)]
  · intro t ht e
    let w := probe 1 e
    have hw2 := weightedPlain (innerWeighted (sep e) 1 e.1 e.2 (sep_one e) zero_le_one le_rfl (m := 2) le_rfl)
    have hw3 := weightedPlain (innerWeighted (sep e) 1 e.1 e.2 (sep_one e) zero_le_one le_rfl (m := 3) (by decide))
    refine ⟨w,?_,?_⟩
    · intro u hu f
      refine ⟨probe ε f,?_⟩
      change Real.exp _ ≤ Real.exp (innerBudget G)/(H (sep f))^p
      rw [← expShift _ _ (Hpos (sep_one f)),probeSource]
      apply Real.exp_le_exp.mpr
      have hin := innerTilt hG hJ a w ha2 ha3 hw2 hw3 ht hu (show 0 ≤ ε from hε.le) hε' f
      have hm : (2*ε-seedCoeff G*ε^2)*Real.log (H (sep f)) = p*Real.log (H (sep f)) :=
        congrArg (fun v : ℝ => v*Real.log (H (sep f))) hmargin
      linarith only [hin,hm]
    · change Real.exp (-radians (probe 1 e) _ _ + _) ≤ Real.exp (middleBudget G A₀ p)/(H (sep e))^(2:ℝ)
      rw [← expShift _ _ (Hpos (sep_one e)),probeSource,one_mul]
      apply Real.exp_le_exp.mpr
      linarith only [middleTilt hG hJ a ha2 ht (Real.exp_nonneg (innerBudget G)) (show 0 < p from hp) e]

theorem physicalEnvelope {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (n : ℕ) :
    TailBound (squareWeight (s := n) K g 0) (K+g) := by
  constructor
  · intro e
    unfold squareWeight
    split_ifs <;> positivity
  · intro x z
    let d := squareDistSq (x,x+z)
    have hh : radius z = max (Real.sqrt (d : ℝ)) 1 := by rw [← stepSep x z]; exact congrArg (fun u : ℝ => max u 1) (length_eq x (x+z))
    rw [hh]
    change (if d = 1 then K/2 else if 1 < d then g*(d : ℝ)^(((-4:ℝ)+0)/2)/2 else 0) ≤ _
    by_cases h : d = 1
    · simp [h]; linarith
    · by_cases hl : 1 < d
      · have hd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hl.le
        have hr : 1 ≤ Real.sqrt (d:ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
        have hpow : (Real.sqrt (d:ℝ))^4 = (d:ℝ)^2 := by
          rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg d)]
        rw [if_neg h,if_pos hl,max_eq_left hr,hpow,show (((-4:ℝ)+0)/2)= -(2:ℝ) by norm_num,
          Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_two]
        have hle : g/2 ≤ K+g := by linarith
        calc _ = (g/2)/(d:ℝ)^2 := by ring
             _ ≤ _ := div_le_div_of_nonneg_right hle (sq_nonneg _)
      · rw [if_neg h,if_neg hl]
        exact div_nonneg (add_nonneg hK hg) (pow_nonneg (le_trans zero_le_one (le_max_right ..)) _)

/-- Uniform bound for the actual two-angle observable of the compact cosine model,
with the ordered-bond half weights in its finite-volume Hamiltonian. -/
theorem physicalAlgebraicDecay {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) :
    ∃ b : ℝ, 0 < b ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (i j : Square n),
      |expectation (angleMeasure _) (energy n K g 0) 0 (bond i j) 0| ≤ A/(base i j)^b := by
  obtain ⟨b,hb,A,hA,h⟩ := algebraicOfEnvelope (K+g) (add_nonneg hK hg)
  refine ⟨b,hb,A,hA,?_⟩
  intro n i j
  unfold energy
  rw [XYIteration.squareCorrelation_reindex]
  exact h n _ (physicalEnvelope hK hg n) (i,j)

/-- Every fixed power of log(distance) times the correlation goes to zero,
also along source pairs and periodic volumes that vary together. -/
theorem excludesLogarithmicDecay {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (η : ℝ)
    (vol : ℕ → ℕ) (i j : (k : ℕ) → Square (vol k))
    (hr : Tendsto (fun k => base (i k) (j k)) atTop atTop) :
    Tendsto (fun k => (Real.log (base (i k) (j k)))^η *
      |expectation (angleMeasure _) (energy (vol k) K g 0) 0 (bond (i k) (j k)) 0|) atTop (𝓝 0) := by
  obtain ⟨b,hb,A,_,h⟩ := physicalAlgebraicDecay hK hg
  let r := fun k => base (i k) (j k)
  have hlim : Tendsto (fun k => A*((Real.log (r k))^η/(r k)^b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop η hb).tendsto_div_nhds_zero.comp hr).const_mul A)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro k
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (sep_one (i k,j k))) _) (abs_nonneg _)
  · intro k
    exact (mul_le_mul_of_nonneg_left (h (vol k) (i k) (j k))
      (Real.rpow_nonneg (Real.log_nonneg (sep_one (i k,j k))) η)).trans_eq (by dsimp [r,sep]; ring)

private theorem scaledRow {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (n : ℕ) (i : Square n) :
    ∑ j, (((n:ℝ)+1)/base i j)^α ≤ 1001*((n:ℝ)+1)^2 := by
  let L : ℝ := (n:ℝ)+1
  let S := inside i 0 (2*L)
  have hL : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hnear : ∑ j ∈ S, (1+L/base i j) ≤ 1000*L^2 := by
    simpa only [S,add_zero,nearRadius,min_self] using nearWeight i (0 : Square n) hL
  have hc : (Fintype.card (Square n):ℝ) = L^2 := by simp [L,Square,pow_two]
  calc
    _ ≤ ∑ j : Square n, (1 + if j ∈ S then 1+L/base i j else 0) := by
      apply sum_le_sum
      intro j _
      have hr : 0 < base i j := zero_lt_one.trans_le (sep_one (i,j))
      have hx : 0 ≤ L/base i j := div_nonneg (zero_le_one.trans hL) hr.le
      by_cases hin : j ∈ S
      · rw [if_pos hin]
        by_cases h : 1 ≤ L/base i j
        · have ht := Real.rpow_le_rpow_of_exponent_le h hα'
          rw [Real.rpow_one] at ht
          exact ht.trans (by linarith)
        · exact (Real.rpow_le_one hx (le_of_not_ge h) hα).trans (by linarith)
      · rw [if_neg hin,add_zero]
        have hout : ¬ base i j ≤ 2*L := by
          intro h
          exact hin (mem_filter.mpr ⟨mem_univ _,by simpa only [add_zero,nearRadius,min_self] using h⟩)
        apply Real.rpow_le_one hx _ hα
        exact (div_le_one hr).mpr (by linarith only [lt_of_not_ge hout,hL])
    _ = (Fintype.card (Square n):ℝ)+∑ j ∈ S, (1+L/base i j) := by
      rw [sum_add_distrib]
      simp
    _ ≤ _ := by rw [hc]; linarith only [hnear]

/-- The same positive exponent controls the two-point function and the finite-size
magnetization. The row sum uses the periodic disc count for the actual source sites. -/
theorem finiteSizeDecay {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) :
    ∃ α : ℝ, 0 < α ∧ ∃ A : ℝ, 0 < A ∧
      (∀ (n : ℕ) (i j : Square n),
        |expectation (angleMeasure _) (energy n K g 0) 0 (bond i j) 0| ≤ A/(base i j)^α) ∧
      ∀ n : ℕ, expectation (angleMeasure _) (energy n K g 0) 0 (squaredMag (Square n)) 0
        ≤ (1001*A)/((n:ℝ)+1)^α := by
  obtain ⟨b,hb,A,hA,h⟩ := physicalAlgebraicDecay hK hg
  let α : ℝ := min b 1
  have hα : 0 < α := lt_min hb zero_lt_one
  have hpair (n : ℕ) (i j : Square n) :
      |expectation (angleMeasure _) (energy n K g 0) 0 (bond i j) 0| ≤ A/(base i j)^α :=
    (h n i j).trans (div_le_div_of_nonneg_left hA.le
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (sep_one (i,j))) α)
      (Real.rpow_le_rpow_of_exponent_le (sep_one (i,j)) (min_le_left ..)))
  refine ⟨α,hα,A,hA,hpair,?_⟩
  intro n
  let L : ℝ := (n:ℝ)+1
  let N : ℝ := Fintype.card (Square n)
  let C := fun i j : Square n => expectation (angleMeasure _) (energy n K g 0) 0 (bond i j) 0
  have hL : 0 < L := by dsimp [L]; positivity
  have hP := Real.rpow_pos_of_pos hL α
  have hc : N = L^2 := by simp [N,L,Square,pow_two]
  have hrow (i : Square n) : ∑ j, C i j ≤ (A/L^α)*(1001*L^2) := calc
    _ ≤ ∑ j, (A/L^α)*(L/base i j)^α := by
      apply sum_le_sum
      intro j _
      have hr : 0 < base i j := zero_lt_one.trans_le (sep_one (i,j))
      refine ((le_abs_self _).trans (hpair n i j)).trans_eq ?_
      rw [Real.div_rpow hL.le hr.le]
      field_simp
    _ = (A/L^α)*∑ j, (L/base i j)^α := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaledRow hα.le (min_le_right ..) n i) (div_nonneg hA.le hP.le)
  have hsum : ∑ i, ∑ j, C i j ≤ N*((A/L^α)*(1001*L^2)) := calc
    _ ≤ ∑ _i : Square n, (A/L^α)*(1001*L^2) := sum_le_sum fun i _ => hrow i
    _ = _ := by simp [N]
  simp only [squaredMag,expectation_smul,expectation_sum]
  calc
    _ ≤ (N^2)⁻¹*(N*((A/L^α)*(1001*L^2))) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg N))
    _ = _ := by change _ = 1001*A/L^α; rw [hc]; field_simp; ring

/-- In particular a logarithmic finite-size law for the squared magnetization
is excluded for every positive logarithmic exponent. -/
theorem excludesLogarithmicMagnetization {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (η : ℝ) :
    Tendsto (fun n : ℕ => (Real.log ((n:ℝ)+1))^η *
      expectation (angleMeasure _) (energy n K g 0) 0 (squaredMag (Square n)) 0) atTop (𝓝 0) := by
  obtain ⟨α,hα,A,_,_,hmag⟩ := finiteSizeDecay hK hg
  have hside : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (1001*A)*((Real.log ((n:ℝ)+1))^η/((n:ℝ)+1)^α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop η hα).tendsto_div_nhds_zero.comp hside).const_mul (1001*A))
  have hlog (n : ℕ) : 0 ≤ (Real.log ((n:ℝ)+1))^η :=
    Real.rpow_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))) η
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    apply mul_nonneg (hlog n)
    apply expectation_nonneg
    intro θ
    rw [squaredMag_value]
    positivity
  · intro n
    exact (mul_le_mul_of_nonneg_left (hmag n) (hlog n)).trans_eq (by ring)

/-- Along periodic squares the full sequence of squared-magnetization expectations tends to zero. -/
theorem magnetizationVanishes {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) :
    Tendsto (fun n => expectation (angleMeasure _) (energy n K g 0) 0 (squaredMag (Square n)) 0) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero,one_mul] using excludesLogarithmicMagnetization hK hg 0

/-- The thermodynamic limsup of the squared vector magnetization is zero. -/
theorem noLongRangeOrder {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) : order K g 0 = 0 :=
  (magnetizationVanishes hK hg).limsup_eq

#print axioms algebraicOfEnvelope
#print axioms physicalAlgebraicDecay
#print axioms excludesLogarithmicDecay
#print axioms finiteSizeDecay
#print axioms excludesLogarithmicMagnetization
#print axioms noLongRangeOrder
#print axioms magnetizationVanishes
end XYMarginalTheorem
