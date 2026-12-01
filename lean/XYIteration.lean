import XYContour
import XYMagnetization
import XYOverlap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Iterated complex rotations at K = 6/5 and σ = 15/8. The finite-graph
theorem has only deterministic trial-field estimates as hypotheses. -/

noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace XYIteration
open XYContour XYResponse

def amplitude : ℝ := 11 / 100
def eta : ℝ := 2 * amplitude - 2 * Real.pi * (6 / 5) * amplitude ^ 2

theorem eta_lower : (16 / 125 : ℝ) < eta := by
  have hπ : Real.pi < 63 / 20 := Real.pi_lt_d2.trans_le (by norm_num)
  unfold eta amplitude
  linarith only [hπ]

theorem overlapMargins : 9 * amplitude < 1 ∧ (1 / 8 : ℝ) < 2 / 9 := by
  norm_num [amplitude]

def power : ℕ → ℝ
  | 0 => 0
  | m + 1 => 8 * eta * (1 + power m)

theorem power_nonneg (m : ℕ) : 0 ≤ power m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact mul_nonneg (by linarith only [eta_lower]) (by linarith)

private def lowerPower : ℕ → ℝ
  | 0 => 0
  | m + 1 => (128 / 125 : ℝ) * (1 + lowerPower m)

theorem power_nine_gt_ten : (10 : ℝ) < power 9 := by
  have hbase : (128 / 125 : ℝ) ≤ 8 * eta := by linarith only [eta_lower]
  have hlow (m : ℕ) : lowerPower m ≤ power m := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact mul_le_mul_of_nonneg_right hbase (by linarith only [power_nonneg m]) |>.trans'
        (mul_le_mul_of_nonneg_left (add_le_add_left ih 1) (by norm_num))
  exact (by norm_num [lowerPower] : (10 : ℝ) < lowerPower 9).trans_le (hlow 9)

def radiusPower (k : ℕ) : ℝ := 8 * (1 + power k)

def layerConstant (A B D : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.exp (A + layerConstant A B D k * (B * (1 + radiusPower k) + D))

theorem layerConstant_pos (A B D : ℝ) (k : ℕ) : 0 < layerConstant A B D k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact Real.exp_pos _

/-- Select the smaller of the tested separation and the weak-coupling
cutoff. The logarithmic term is bounded uniformly by g log(1/g) ≤ 1. -/
theorem selectRadius {x H g A B D T : ℝ} (k : ℕ) (hg : 0 < g) (hg1 : g ≤ 1)
    (hH : 1 ≤ H) (hB : 0 ≤ B) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (htrial : ∀ r : ℝ, 1 ≤ r → r ≤ H → x ≤ r ^ (-eta) *
      Real.exp (A + T * (B * (g * (1 + Real.log r)) + D * (g ^ (1 + power k) * r ^ (1 / 8 : ℝ))))) :
    x ≤ Real.exp (A + T * (B * (1 + radiusPower k) + D)) * (H ^ (-eta) + g ^ power (k + 1)) := by
  let cap := g ^ (-radiusPower k)
  have hp : 0 ≤ radiusPower k := by unfold radiusPower; linarith only [power_nonneg k]
  have hcap : 1 ≤ cap := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr hp)
  have hmul : g ^ (1 + power k) * cap ^ (1 / 8 : ℝ) = 1 := by
    dsimp [cap]
    rw [← Real.rpow_mul hg.le,
      show -radiusPower k * (1 / 8) = -(1 + power k) by unfold radiusPower; ring,
      Real.rpow_neg hg.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hg _).ne']
  have hlog : g * -Real.log g ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hg)) hg.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hg.ne', mul_one] at hh
    linarith
  let r := min H cap
  have hr : 1 ≤ r := le_min hH hcap
  have hrC : r ≤ cap := min_le_right .. 
  have hrg : g * (1 + Real.log r) ≤ 1 + radiusPower k := calc
    _ ≤ g * (1 + Real.log cap) := mul_le_mul_of_nonneg_left
      (add_le_add_left (Real.log_le_log (by linarith : 0 < r) hrC) _) hg.le
    _ = g + radiusPower k * (g * -Real.log g) := by dsimp only [cap]; rw [Real.log_rpow hg]; ring
    _ ≤ 1 + radiusPower k * 1 := add_le_add hg1 (mul_le_mul_of_nonneg_left hlog hp)
    _ = _ := by ring
  have hrg' : g ^ (1 + power k) * r ^ (1 / 8 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hrC (by norm_num : 0 ≤ (1 / 8 : ℝ)))
      (Real.rpow_nonneg hg.le (1 + power k))).trans_eq hmul
  have he := Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hrg hB)
      (show D * (g ^ (1 + power k) * r ^ (1 / 8 : ℝ)) ≤ D by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hrg' hD)) hT) A)
  have hcap' : cap ^ (-eta) = g ^ power (k + 1) := by
    dsimp [cap]
    rw [← Real.rpow_mul hg.le]
    congr 1
    change -(8 * (1 + power k)) * -eta = 8 * eta * (1 + power k)
    ring
  have hs : r ^ (-eta) ≤ H ^ (-eta) + g ^ power (k + 1) := by
    rcases le_total H cap with h | h
    · rw [show r = H from min_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hg.le _)
    · rw [show r = cap from min_eq_right h, hcap']
      exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
  exact (htrial r hr (min_le_left ..)).trans <| (mul_le_mul hs he (Real.exp_pos _).le
    (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hg.le _))).trans_eq (mul_comm ..)

variable {n : ℕ} {E : Type*} [Fintype E]

def extend (ends : E → Sites n × Sites n) (F : E → ℝ) (b : Sites n → ℝ) (t : ℝ) (e : E) :=
  F e * (1 + t * twistCost ends b e)

/-- Products of zero or more interpolated profile factors. -/
inductive Environment (ends : E → Sites n × Sites n) (fields : Set (Sites n → ℝ)) :
    ℕ → (E → ℝ) → Prop
  | empty : Environment ends fields 0 (fun _ => 1)
  | tilt {m F b t} (old : Environment ends fields m F) (hb : b ∈ fields) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Environment ends fields (m + 1) (extend ends F b t)

omit [Fintype E] in
theorem environment_nonneg {ends : E → Sites n × Sites n} {fields : Set (Sites n → ℝ)} {m F}
    (h : Environment ends fields m F) (e : E) : 0 ≤ F e := by
  induction h with
  | empty => exact zero_le_one
  | tilt _ _ ht ih =>
    exact mul_nonneg ih (add_nonneg zero_le_one (mul_nonneg ht.1.le (twistCost_nonneg ..)))

/-- All hypotheses of this certificate are estimates for deterministic sums
on the graph. None involves a Gibbs expectation or a weak-coupling limit. -/
structure TrialBounds (ends : E → Sites n × Sites n) (fields : Set (Sites n → ℝ))
    (scale : Sites n → Sites n → ℝ) (short tail : E → ℝ) (N : ℕ) (A B D : ℝ) : Prop where
  scale_one : ∀ i j, 1 ≤ scale i j
  short_nonneg : ∀ e, 0 ≤ short e
  tail_nonneg : ∀ e, 0 ≤ tail e
  log_nonneg : 0 ≤ B
  tail_budget_nonneg : 0 ≤ D
  trial : ∀ m F, Environment ends fields m F → m < N → ∀ i j r, 1 ≤ r → r ≤ scale i j →
    ∃ b ∈ fields,
      (-radians b i j + ∑ e, F e * short e * twistCost ends b e ≤ A - eta * Real.log r) ∧
      (∑ e, F e * tail e * twistCost ends b e * (scale (ends e).1 (ends e).2) ^ (-eta)
        ≤ B * (1 + Real.log r)) ∧
      (∑ e, F e * tail e * twistCost ends b e ≤ D * r ^ (1 / 8 : ℝ))

def coupling (short tail F : E → ℝ) (g : ℝ) (e : E) := F e * (short e + g * tail e)

theorem iteratedCorrelation {ends : E → Sites n × Sites n} {fields scale short tail N A B D}
    (G : TrialBounds ends fields scale short tail N A B D) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (k m : ℕ) (F : E → ℝ) (hF : Environment ends fields m F) (hdepth : m + k ≤ N)
    (i j : Sites n) :
    |corr ends (coupling short tail F g) i j| ≤
      layerConstant A B D k * ((scale i j) ^ (-eta) + g ^ power k) := by
  induction k generalizing m F i j with
  | zero =>
    simp only [layerConstant, power, Real.rpow_zero, one_mul]
    exact (abs_corr_le_one ..).trans (le_add_of_nonneg_left (Real.rpow_nonneg
      ((show (0 : ℝ) ≤ 1 by norm_num).trans (G.scale_one i j)) _))
  | succ k ih =>
    let T := layerConstant A B D k
    have hT : 0 ≤ T := (layerConstant_pos ..).le
    apply selectRadius k hg hg1 (G.scale_one i j) G.log_nonneg G.tail_budget_nonneg hT
    intro r hr hrH
    obtain ⟨b, hb, hshort, hweighted, htail⟩ := G.trial m F hF (by omega) i j r hr hrH
    let w := fun e : E => (scale (ends e).1 (ends e).2) ^ (-eta)
    let q := fun e : E => min 1 (T * (w e + g ^ power k))
    have hJ e : 0 ≤ coupling short tail F g e := mul_nonneg (environment_nonneg hF e)
      (add_nonneg (G.short_nonneg _) (mul_nonneg hg.le (G.tail_nonneg _)))
    have hobs (t) (ht : t ∈ Ioo (0 : ℝ) 1) (e : E) :
        corr ends (fun f => coupling short tail F g f * (1 + t * twistCost ends b f))
          (ends e).1 (ends e).2 ≤ q e := by
      apply le_min (corr_le_one ..)
      have heq : (fun f => coupling short tail F g f * (1 + t * twistCost ends b f)) =
          coupling short tail (extend ends F b t) g := by funext f; unfold coupling extend; ring
      rw [heq]
      exact (le_abs_self _).trans (ih (m+1) _ (.tilt hF hb ht) (by omega) (ends e).1 (ends e).2)
    have hc := finiteXYThermalBound ends _ hJ i j b q hobs
    let c := twistCost ends b
    let s := fun e => F e * short e * c e
    let l := fun e => F e * tail e * c e
    have hpoint (e : E) : coupling short tail F g e * c e * q e ≤
        s e + (g*T) * (l e * w e + g ^ power k * l e) := by
      have hs : 0 ≤ s e := mul_nonneg (mul_nonneg (environment_nonneg hF _) (G.short_nonneg _)) (twistCost_nonneg ..)
      have hl : 0 ≤ g * l e := mul_nonneg hg.le (mul_nonneg
        (mul_nonneg (environment_nonneg hF _) (G.tail_nonneg _)) (twistCost_nonneg ..))
      calc
        _ = s e * q e + (g * l e) * q e := by dsimp only [coupling, s, l]; ring
        _ ≤ s e * 1 + (g * l e) * (T * (w e + g ^ power k)) := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left ..) hs) (mul_le_mul_of_nonneg_left (min_le_right ..) hl)
        _ = _ := by ring
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpoint e)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hbnd := add_le_add hshort (mul_le_mul_of_nonneg_left
      (add_le_add hweighted (mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hg.le (power k)))) (mul_nonneg hg.le hT))
    have hgpow : g * g ^ power k = g ^ (1 + power k) := by rw [Real.rpow_add hg, Real.rpow_one]
    have he : -radians b i j + ∑ e, coupling short tail F g e * c e * q e ≤
        -eta * Real.log r + (A + T * (B * (g * (1 + Real.log r)) +
          D * (g ^ (1 + power k) * r ^ (1 / 8 : ℝ)))) := by
      change (-radians b i j + ∑ e, s e) + (g*T) *
        ((∑ e, l e * w e) + g ^ power k * ∑ e, l e) ≤ _ at hbnd
      rw [← hgpow]
      linarith only [hsum, hbnd]
    apply hc.trans ((Real.exp_le_exp.mpr he).trans_eq ?_)
    rw [Real.exp_add, show Real.exp (-eta * Real.log r) = r ^ (-eta) by
      rw [Real.rpow_def_of_pos (by linarith : 0 < r)]; congr 1; ring]

#print axioms iteratedCorrelation
#print axioms power_nine_gt_ten

section Square
open XYMagnetization MeasureTheory

def squareLabel (s : ℕ) : Sites (s*(s+2)) ≃ Square s :=
  (finCongr (by ring : s*(s+2)+1 = (s+1)*(s+1))).trans finProdFinEquiv.symm

def squareEnds (s : ℕ) (e : Square s × Square s) := ((squareLabel s).symm e.1, (squareLabel s).symm e.2)

theorem squareCorrelation_reindex (s : ℕ) (J : Square s × Square s → ℝ) (i j : Square s) :
    expectation (angleMeasure _) (bondSum id J) 0 (bond i j) 0 =
      corr (squareEnds s) J ((squareLabel s).symm i) ((squareLabel s).symm j) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : Square s => ℝ) (squareLabel s)
  have hp : MeasurePreserving f (angleMeasure _) (angleMeasure _) :=
    measurePreserving_piCongrLeft (fun _ => unitInterval) (squareLabel s)
  have hcoord (θ : Sites (s*(s+2)) → ℝ) (i : Square s) : f θ i = θ ((squareLabel s).symm i) := by
    obtain ⟨k,rfl⟩ := (squareLabel s).surjective i
    simpa [f] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Square s => ℝ) (squareLabel s) θ k
  have hH (θ) : bondSum (id : Square s × Square s → _) J (f θ) = bondSum (squareEnds s) J θ := by
    simp only [bondSum, BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro e _
    change _ * Real.cos (2 * Real.pi * (f θ e.1 - f θ e.2)) = _
    simp [hcoord, squareEnds, bond]
  have hn := hp.integral_comp' (fun θ => Real.cos (2*Real.pi*(θ i-θ j)) * Real.exp (bondSum id J θ))
  have hz := hp.integral_comp' (fun θ => Real.exp (bondSum id J θ))
  unfold corr expectation
  change (∫ θ, Real.cos (2*Real.pi*(θ i-θ j)) * Real.exp (bondSum id J θ + 0*_) ∂angleMeasure _) /
      (∫ θ, (1 : ℝ) * Real.exp (bondSum id J θ + 0*_) ∂angleMeasure _) =
    (∫ θ, Real.cos (2*Real.pi*(θ ((squareLabel s).symm i)-θ ((squareLabel s).symm j))) *
      Real.exp (bondSum (squareEnds s) J θ + 0*_) ∂angleMeasure _) /
      (∫ θ, (1 : ℝ) * Real.exp (bondSum (squareEnds s) J θ + 0*_) ∂angleMeasure _)
  simp only [zero_mul, add_zero, one_mul]
  rw [← hn, ← hz]
  simp only [hcoord, hH]

private lemma squareCorrelation (s : ℕ) (g : ℝ) (i j : Square s) :
    expectation (angleMeasure _) (squareHamiltonian s g) 0 (bond i j) 0 =
      corr (squareEnds s) (coupling squareShort squareTail (fun _ => 1) g)
        ((squareLabel s).symm i) ((squareLabel s).symm j) := by
  have weights : coupling squareShort squareTail (fun _ : Square s × Square s => 1) g =
      fun e => squareShort e + g*squareTail e := by
    funext e
    exact one_mul _
  rw [weights]
  exact squareCorrelation_reindex s _ i j

/-- The remaining assumptions for the explicit square model are three
geometry budgets in TrialBounds, with common constants across sizes. -/
def SquareTrialBounds (A B D : ℝ) : Prop := ∀ s : ℕ,
  ∃ fields, TrialBounds (squareEnds s) fields (fun i j => squareScale (squareLabel s i) (squareLabel s j))
    squareShort squareTail 9 A B D

theorem squareCorrelationBound {A B D : ℝ} (geom : SquareTrialBounds A B D) {g : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (s : ℕ) (i j : Square s) :
    |expectation (angleMeasure _) (squareHamiltonian s g) 0 (bond i j) 0| ≤
      layerConstant A B D 9 * ((squareScale i j)^(-eta) + g ^ power 9) := by
  obtain ⟨_,G⟩ := geom s
  rw [squareCorrelation]
  simpa only [Equiv.apply_symm_apply] using
    iteratedCorrelation G hg hg1 9 0 _ .empty (by decide) ((squareLabel s).symm i) ((squareLabel s).symm j)

/-- Up to the explicit weak-coupling radius, the power-law term controls
the whole upper bound, uniformly over square sizes. -/
theorem squareCorrelationBelowCutoff {A B D : ℝ} (geom : SquareTrialBounds A B D) {g : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (s : ℕ) (i j : Square s)
    (hscale : squareScale i j ≤ g ^ (-(power 9)/eta)) :
    |expectation (angleMeasure _) (squareHamiltonian s g) 0 (bond i j) 0| ≤
      2 * layerConstant A B D 9 * (squareScale i j)^(-eta) := by
  have hη : 0 < eta := by linarith only [eta_lower]
  have hpos : 0 < squareScale i j := zero_lt_one.trans_le (le_max_left ..)
  have hterm : g ^ power 9 ≤ (squareScale i j)^(-eta) := calc
    _ = (g ^ (-(power 9)/eta)) ^ (-eta) := by
      rw [← Real.rpow_mul hg.le]; congr 1; field_simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_nonpos hpos hscale (neg_nonpos.mpr hη.le)
  exact (squareCorrelationBound geom hg hg1 s i j).trans <| (mul_le_mul_of_nonneg_left
    (add_le_add_left hterm _) (layerConstant_pos ..).le).trans_eq (by ring)

theorem squareOrderBound {A B D : ℝ} (geom : SquareTrialBounds A B D) {g : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) :
    orderParameterSq g ≤ layerConstant A B D 9 * g ^ power 9 := by
  let T := layerConstant A B D 9
  have hT : 0 ≤ T := (layerConstant_pos ..).le
  have hall (R : ℝ) (hR : 1 ≤ R) : orderParameterSq g ≤ T * (R ^ (-eta) + g ^ power 9) := by
    apply squareLimit_of_farBound (fun s => squareHamiltonian s g)
      (fun s => squareCover s ⌈16*R⌉₊) ((4*⌈16*R⌉₊+3)^2)
    · exact mul_nonneg hT (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hg.le _))
    · exact Eventually.of_forall fun s i => squareCover_card .. 
    · apply Eventually.of_forall
      intro s i j hn
      have h := squareCorrelationBound geom hg hg1 s i j
      refine ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hT)
      exact Real.rpow_le_rpow_of_exponent_nonpos (by linarith) (squareScale_of_outside i j hn)
        (by linarith only [eta_lower])
  have hlim := ((tendsto_rpow_neg_atTop (by linarith only [eta_lower] : 0 < eta)).add_const
    (g ^ power 9)).const_mul T
  simp only [zero_add] at hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    ((eventually_ge_atTop (1 : ℝ)).mono fun R hR => hall R hR)

theorem squareOrderRatio {A B D : ℝ} (geom : SquareTrialBounds A B D) :
    Tendsto (fun g => orderParameterSq g / g ^ (10 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact XYTwist.ratio_of_powerBound _ _ power_nine_gt_ten (fun g hg =>
    ⟨orderParameterSq_nonneg g, squareOrderBound geom hg.1 hg.2⟩)

#print axioms squareCorrelationBelowCutoff
#print axioms squareOrderBound
#print axioms squareOrderRatio

end Square
end XYIteration
