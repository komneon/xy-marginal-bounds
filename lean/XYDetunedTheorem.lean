import XYDetunedEnergies
import XYDetunedTail
import XYCappedMag

/-! Capped algebraic decay and suppression of the squared magnetization near the marginal exponent.
The constants are chosen before the volume, the cap, the detuning and the sources. -/
noncomputable section
open Finset Filter XYMagnetization XYMarginalLattice XYMarginalOuter XYMarginalShells
open XYMarginalEnergies XYContour XYMarginal
open XYResponse XYCappedFields XYDetunedEnergies XYDetunedTail XYCappedMag
open scoped BigOperators Topology
namespace XYDetunedTheorem

private abbrev probe {n : ℕ} (M ε : ℝ) (e : Edge n) := probeTurns (cap M e) ε e.1 e.2
private abbrev outer {n : ℕ} (M b : ℝ) (e : Edge n) := outerTurns (cap M e) b e.1 e.2

private theorem probeSource {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (ε : ℝ) (e : Edge n) :
    radians (probe M ε e) ((XYIteration.squareEnds n e).1) ((XYIteration.squareEnds n e).2)
      = ε*(2*Real.log (H (cap M e))) := by
  by_cases h : 1 ≤ length e.1 e.2
  · exact probeDrop ε e.1 e.2 (cap_one hM e) ((min_le_right M (sep e)).trans (max_eq_left h).le)
  · have he : cap M e = 1 := by
      rw [cap,show sep e = 1 from max_eq_right (le_of_not_ge h),min_eq_right hM]
    have hz (x y : Square n) : peak 1 x y = 0 := by
      rw [peak,min_eq_right (show 1 ≤ base x y from le_max_right ..),sub_self]
    simp only [probe,he,XYIteration.squareEnds,probeRadians,hz,H,Real.log_one,add_zero,
      sub_self,mul_zero,Real.log_one]

private theorem outerSource {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (b : ℝ) (e : Edge n) :
    radians (outer M b e) ((XYIteration.squareEnds n e).1) ((XYIteration.squareEnds n e).2)
      = 2*b*Real.log (cap M e) := by
  by_cases h : 1 ≤ length e.1 e.2
  · exact outerDrop b e.1 e.2 (cap_one hM e) ((min_le_right M (sep e)).trans (max_eq_left h).le)
  · have he : cap M e = 1 := by
      rw [cap,show sep e = 1 from max_eq_right (le_of_not_ge h),min_eq_right hM]
    have hz (x y : Square n) : logPeak 1 x y = 0 := by
      rw [logPeak,min_eq_right (show 1 ≤ base x y from le_max_right ..),sub_self]
    simp only [outer,he,XYIteration.squareEnds,outerRadians,hz,sub_self,mul_zero,Real.log_one]

private theorem expShift (U p : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.exp (U-p*Real.log r) = Real.exp U/r^p := by
  rw [Real.exp_sub,Real.rpow_def_of_pos hr,mul_comm p]

private def innerBudget (G : ℝ) := bareConst G+farCoef 1*(1000*G)+2*pairBudget G+tripleBudget G
private def middleBudget (G A p : ℝ) := G*((A*(nearC+farC))*fastBudget p)+(farCoef 1*A)*(1000*G)+A*pairBudget G

private theorem tiltFactor {t c : ℝ} (ht : t ≤ 1) (hc : 0 ≤ c) : 1+t*c ≤ 1+c :=
  add_le_add_left (mul_le_of_le_one_left hc ht) _

private theorem innerTilt {n : ℕ} {J : Edge n → ℝ} {G M : ℝ} (hG : 0 ≤ G) (hM : 1 ≤ M) (hJ : Split J G M)
    (a w : Field n) (ha2 : Plain a 2) (ha3 : Plain a 3) (hw2 : Plain w 2) (hw3 : Plain w 3)
    (fa2 : Far M a 2) (fa3 : Far M a 3) (fw2 : Far M w 2) (fw3 : Far M w 3)
    {t u ε : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (f : Edge n) :
    ∑ k, tilted (XYIteration.squareEnds n) (tilted (XYIteration.squareEnds n) J a t) w u k*cost (probe M ε f) k
      ≤ innerBudget G + seedCoeff G*ε^2*Real.log (H (cap M f)) := by
  let v := probe M ε f
  have hv2 := innerWeighted (cap M f) ε f.1 f.2 (cap_one hM f) hε hε' (m := 2) le_rfl
  have hv3 := innerWeighted (cap M f) ε f.1 f.2 (cap_one hM f) hε hε' (m := 3) (by decide)
  have fv2 := farProbe f.1 f.2 (cap_one hM f) (cap_le M f) hε hε' (m := 2) (by decide)
  have fv3 := farProbe f.1 f.2 (cap_one hM f) (cap_le M f) hε hε' (m := 3) (by decide)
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
    _ ≤ ε^2*(bareConst G+seedCoeff G*Real.log (H (cap M f)))+farCoef 1*(1000*G)+
        pairBudget G+pairBudget G+tripleBudget G :=
      add_le_add (add_le_add (add_le_add (bareBound hG hJ _ ε f.1 f.2 (cap_one hM f) (cap_le M f) hε hε')
        (pairBound hG hJ ha2 hv2 fa2 fv2)) (pairBound hG hJ hw2 hv2 fw2 fv2)) (tripleBound hG hJ ha3 hw3 hv3 fa3 fw3 fv3)
    _ ≤ _ := by
      have hbare := mul_le_of_le_one_left (bareConst_pos hG) (pow_le_one 2 hε hε')
      unfold innerBudget
      linarith only [show ε^2*bareConst G ≤ bareConst G from hbare]

private theorem middleTilt {n : ℕ} {J : Edge n → ℝ} {G M : ℝ} (hG : 0 ≤ G) (hM : 1 ≤ M) (hJ : Split J G M)
    (a : Field n) (ha : Plain a 2) (fa : Far M a 2) {t A p : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hA : 0 ≤ A) (hp : 0 < p) (e : Edge n) :
    ∑ k, tilted (XYIteration.squareEnds n) J a t k*cost (probe M 1 e) k*weight M A p k ≤ middleBudget G A p := by
  let w := probe M 1 e
  have hw := innerWeighted (cap M e) 1 e.1 e.2 (cap_one hM e) zero_le_one le_rfl (m := 2) le_rfl
  have fw := farProbe e.1 e.2 (cap_one hM e) (cap_le M e) zero_le_one le_rfl (m := 2) (by decide)
  calc
    _ ≤ ∑ k, (J k*(cost w k*weight M A p k) + A*(J k*(cost a k*cost w k))) := by
      apply sum_le_sum
      intro k _
      have ha' := twistCost_nonneg (XYIteration.squareEnds n) a k
      have hw' := twistCost_nonneg (XYIteration.squareEnds n) w k
      have hq : t*weight M A p k ≤ A :=
        (mul_le_of_le_one_left (weight_nonneg hM hA p k) ht.2.le).trans (weight_le hM hA hp.le k)
      change J k*(1+t*cost a k)*cost w k*weight M A p k ≤ _
      calc
        _ = J k*(cost w k*weight M A p k)+(t*weight M A p k)*(J k*(cost a k*cost w k)) := by ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hq
          (mul_nonneg (hJ.nonneg k) (mul_nonneg ha' hw'))) _
    _ = _ := by rw [sum_add_distrib,← mul_sum]
    _ ≤ _ := add_le_add (middleBound hG hJ _ e.1 e.2 (cap_one hM e) (cap_le M e) hA hp)
      (mul_le_mul_of_nonneg_left (pairBound hG hJ ha hw fa fw) hA)

/-- Only the estimates split the interaction into two ranges. The contour identity
is applied to the full coupling at all three stages. -/
theorem cappedOfSplit (G : ℝ) (hG : 0 ≤ G) :
    ∃ b : ℝ, 0 < b ∧ ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (M : ℝ), 1 ≤ M →
      ∀ J : Edge n → ℝ, Split J G M → ∀ e : Edge n,
      |corr (XYIteration.squareEnds n) J ((XYIteration.squareEnds n e).1) ((XYIteration.squareEnds n e).2)|
        ≤ A/(cap M e)^b := by
  let ε := (1+seedCoeff G)⁻¹
  let p := ε+ε^2
  obtain ⟨hε,hε',hmargin,hp⟩ := seedMargin (seedCoeff_pos hG)
  let A₀ := Real.exp (innerBudget G)
  let A₁ := Real.exp (middleBudget G A₀ p)
  let D := G*(A₁*outerC*fastBudget 1)+(farCoef 1*A₁)*(1000*G)
  have hD : 0 ≤ D :=
    add_nonneg (mul_nonneg hG (mul_nonneg (mul_nonneg (Real.exp_nonneg _) outerC_nonneg)
      (fastBudget_nonneg 1))) (mul_nonneg (mul_nonneg (farCoef_pos 1) (Real.exp_nonneg _))
        (mul_nonneg (by norm_num) hG))
  let b : ℝ := min (1/6) (1/(1+D))
  have hd : 0 < 1+D := by linarith
  have hb : 0 < b := lt_min (by norm_num) (one_div_pos.mpr hd)
  have hb' : b ≤ 1/6 := min_le_left ..
  have hbD : D*b ≤ 1 := by
    have h := (le_div_iff₀ hd).mp (min_le_right (1/6) (1/(1+D)))
    change b*(1+D) ≤ 1 at h
    nlinarith only [h,hb.le]
  refine ⟨b,hb,Real.exp (D*b^2),Real.exp_pos _,?_⟩
  intro n M hM J hJ s
  let a := outer M b s
  have ha2 := outerPlain (cap M s) b s.1 s.2 (cap_one hM s) hb.le hb' (m := 2) le_rfl (by decide)
  have ha3 := outerPlain (cap M s) b s.1 s.2 (cap_one hM s) hb.le hb' (m := 3) (by decide) le_rfl
  have fa2 := farOuter s.1 s.2 (cap_one hM s) (cap_le M s) hb.le hb' (m := 2) le_rfl (by decide)
  have fa3 := farOuter s.1 s.2 (cap_one hM s) (cap_le M s) hb.le hb' (m := 3) (by decide) le_rfl
  have hcorr := threeContours (XYIteration.squareEnds n) J (weight M A₀ p) (weight M A₁ 2) hJ.nonneg a
    ((XYIteration.squareEnds n s).1) ((XYIteration.squareEnds n s).2)
  apply (hcorr ?_).trans
  · rw [← expShift _ _ (zero_lt_one.trans_le (cap_one hM s))]
    apply Real.exp_le_exp.mpr
    have he := outerBound hG hJ (cap M s) b s.1 s.2 (cap_one hM s) (cap_le M s) hb.le hb' (Real.exp_nonneg (middleBudget G A₀ p))
    have hsum : ∑ e, J e*cost a e*weight M A₁ 2 e ≤ D*b^2*(1+Real.log (cap M s)) := by
      simpa only [D,A₁,a,mul_assoc] using he
    change -radians (outer M b s) _ _ + _ ≤ _
    rw [outerSource hM]
    have hlog := Real.log_nonneg (cap_one hM s)
    nlinarith only [hsum,mul_nonneg (sub_nonneg.mpr hbD) (mul_nonneg hb.le hlog)]
  · intro t ht e
    let w := probe M 1 e
    have hw2 := weightedPlain (innerWeighted (cap M e) 1 e.1 e.2 (cap_one hM e) zero_le_one le_rfl (m := 2) le_rfl)
    have hw3 := weightedPlain (innerWeighted (cap M e) 1 e.1 e.2 (cap_one hM e) zero_le_one le_rfl (m := 3) (by decide))
    have fw2 := farProbe e.1 e.2 (cap_one hM e) (cap_le M e) zero_le_one le_rfl (m := 2) (by decide)
    have fw3 := farProbe e.1 e.2 (cap_one hM e) (cap_le M e) zero_le_one le_rfl (m := 3) (by decide)
    refine ⟨w,?_,?_⟩
    · intro u hu f
      refine ⟨probe M ε f,?_⟩
      change Real.exp _ ≤ Real.exp (innerBudget G)/(H (cap M f))^p
      rw [← expShift _ _ (Hpos (cap_one hM f)),probeSource hM]
      apply Real.exp_le_exp.mpr
      have hin := innerTilt hG hM hJ a w ha2 ha3 hw2 hw3 fa2 fa3 fw2 fw3 ht hu
        (show 0 ≤ ε from hε.le) hε' f
      have hm : (2*ε-seedCoeff G*ε^2)*Real.log (H (cap M f)) = p*Real.log (H (cap M f)) :=
        congrArg (fun v : ℝ => v*Real.log (H (cap M f))) hmargin
      linarith only [hin,hm]
    · change Real.exp (-radians (probe M 1 e) _ _ + _) ≤ Real.exp (middleBudget G A₀ p)/(H (cap M e))^(2:ℝ)
      rw [← expShift _ _ (Hpos (cap_one hM e)),probeSource hM,one_mul]
      apply Real.exp_le_exp.mpr
      linarith only [middleTilt hG hM hJ a ha2 fa2 ht (Real.exp_nonneg (innerBudget G)) (show 0 < p from hp) e]

private theorem scale {g G δ : ℝ} (hg : 0 < g) (hgG : g < G) (hδ : 0 < δ) :
    1 ≤ (G/g)^(1/δ) ∧ g*((G/g)^(1/δ))^δ = G := by
  obtain ⟨hM,hscale,_⟩ := cappedPower (b := 1) hg hgG hδ
  have h : (G/g)^(1/δ) = Real.exp (Real.log (G/g)/δ) := by
    rw [Real.rpow_def_of_pos (div_pos (hg.trans hgG) hg)]
    congr 1
    ring
  rw [h]
  exact ⟨hM,hscale⟩

/-- The inverse-power estimate holds up to (G/g)^(1/δ), uniformly on all periodic
squares and for all sources. The energy uses the original detuned weights. -/
theorem detunedPairs {K G : ℝ} (hK : 0 ≤ K) (hG : 0 < G) :
    ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ ∀ g δ : ℝ, 0 < g → g < G → 0 < δ → δ ≤ 1/8 →
      ∀ (n : ℕ) (i j : Square n),
        |expectation (angleMeasure _) (energy n K g δ) 0 (bond i j) 0| ≤
          A/(min ((G/g)^(1/δ)) (base i j))^α := by
  obtain ⟨α,hα,A,hA,h⟩ := cappedOfSplit (K+G) (add_nonneg hK hG.le)
  refine ⟨A,α,hA,hα,?_⟩
  intro g δ hg hgG hδ hδ' n i j
  obtain ⟨hM,hscale⟩ := scale hg hgG hδ
  obtain ⟨hs,hl⟩ := physicalTail hK hg hδ hδ' hM hscale n
  unfold energy
  rw [XYIteration.squareCorrelation_reindex]
  exact h n _ hM (squareWeight K g δ) ⟨physicalNonneg hK hg,hs,hl⟩ (i,j)

/-- The thermodynamic limsup of the squared magnetization is exponentially
small in 1/δ at fixed g. Both constants can be chosen using K and G alone. -/
theorem detunedOrder {K G : ℝ} (hK : 0 ≤ K) (hG : 0 < G) :
    ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ ∀ g δ : ℝ, 0 < g → g < G → 0 < δ → δ ≤ 1/8 →
      order K g δ ≤ A * Real.exp (-(α/δ) * Real.log (G/g)) := by
  obtain ⟨A,α,hA,hα,h⟩ := detunedPairs hK hG
  refine ⟨A,α,hA,hα,?_⟩
  intro g δ hg hgG hδ hδ'
  rw [← cap_exp hg hG]
  exact order_le_of_capped (scale hg hgG hδ).1 hA.le hα (h g δ hg hgG hδ hδ')

/-- At fixed positive g, the upper bound implies a one-sided limit of zero
after division by any real power of the detuning. -/
theorem detunedFlat {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (s : ℝ) :
    Tendsto (fun δ => order K g δ / δ^s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hgG : g < g+1 := lt_add_one _
  obtain ⟨A,α,_,hα,h⟩ := detunedOrder hK (hg.trans hgG)
  exact flat_of_exp hg hgG hα s (A := A) (fun δ hδ hδ' => h g δ hg hgG hδ hδ')

end XYDetunedTheorem

#print axioms XYDetunedTheorem.cappedOfSplit
#print axioms XYDetunedTheorem.detunedPairs
#print axioms XYDetunedTheorem.detunedOrder
#print axioms XYDetunedTheorem.detunedFlat
