import XYIteration
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Nested contour estimates for a marginal or near-marginal tail.
The fields are in turns. The energy inputs are deterministic lattice sums,
including costs in environments with one or two previous tilts. -/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology BoundedContinuousFunction

namespace XYMarginal
open XYResponse XYContour XYMagnetization

theorem innerMargin {G : ℝ} (hG : G ≤ 1/25) :
    (6/5 : ℝ) < 2 - 2*Real.pi^2*G := by
  have hπ : Real.pi < 63/20 := Real.pi_lt_d2.trans_le (by norm_num)
  have hsq : Real.pi ^ 2 < (63/20 : ℝ)^2 :=
    sq_lt_sq' (by linarith only [Real.pi_pos]) hπ
  have hmul := mul_le_mul_of_nonneg_left hG (sq_nonneg Real.pi)
  nlinarith only [hsq, hmul]

/-- A finite bare energy coefficient always permits a strictly positive
logarithmic decay exponent, even when the unit-amplitude estimate is void. -/
theorem seedMargin {c : ℝ} (hc : 0 ≤ c) :
    let ε := (1+c)⁻¹
    0 < ε ∧ ε ≤ 1 ∧ 2*ε-c*ε^2 = ε+ε^2 ∧ 0 < ε+ε^2 := by
  dsimp only
  have hd : 0 < 1+c := by linarith
  refine ⟨inv_pos.mpr hd, ?_, ?_, by positivity⟩
  · rw [inv_eq_one_div, div_le_one hd]
    linarith
  · field_simp [hd.ne']
    ring

/-- The small probe pays at most the square of its amplitude, on each
individual bond, including bonds across both sources. -/
theorem costScale {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (u : ℝ) :
    Real.cosh (ε*u)-1 ≤ ε^2*(Real.cosh u-1) := by
  have hs (v : ℝ) : HasSum (fun n : ℕ => v^(2*(n+1))/(Nat.factorial (2*(n+1)) : ℝ))
      (Real.cosh v-1) := by
    simpa using (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh v)
  refine hasSum_le (fun n => ?_) (hs (ε*u)) ((hs u).mul_left (ε^2))
  dsimp only
  rw [mul_pow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε hε' (by omega))
  rw [pow_mul]
  positivity

/-- The far spatial shells of a log-log peak have square-gradient mass
O(1/B) uniformly in the number of shells, with B = 1 + log h. -/
theorem farLogShells {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1/(B+((j:ℝ)+1)*c)^2 ≤ (1/B-1/(B+(n:ℝ)*c))/c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    let X := B+(n:ℝ)*c
    have hX : 0 < X := by dsimp [X]; positivity
    have hXc := add_pos hX hc
    have hstep : 1/(X+c)^2 ≤ (1/X-1/(X+c))/c := calc
      _ ≤ 1/(X*(X+c)) := one_div_le_one_div_of_le (mul_pos hX hXc)
        (by nlinarith only [mul_nonneg hc.le hXc.le])
      _ = _ := by field_simp [hX.ne', hXc.ne', hc.ne']
    rw [show B+((n:ℝ)+1)*c = X+c by dsimp [X]; ring]
    calc
      _ ≤ (1/B-1/X)/c + (1/X-1/(X+c))/c := add_le_add ih hstep
      _ = _ := by ring

/-- Hölder retains the log-log gradient factor even when the sources of
all the old and new probes coincide. For two old tilts take n = 2. -/
theorem mixedLogMoment {X : Type*} [Fintype X] (n : ℕ) {C r h H : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hh : 0 < h) (hH : 0 < H)
    (f : Fin (n+1) → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hfirst : (H^2)^(n+1) * ∑ x, (f 0 x)^(n+1) ≤ C*(min r h)^2)
    (hrest : ∀ i : Fin n, ∑ x, (f i.succ x)^(n+1) ≤ C*h^2) :
    (∑ x, ∏ i, f i x) ≤ C*(min r h)^(2/(n+1 : ℝ))*h^(2-2/(n+1 : ℝ))/H^2 := by
  let F (i : Fin (n+1)) (x : X) : ℝ := Fin.cases (H^2*f 0 x) (fun j => f j.succ x) i
  have hpos (i : Fin (n+1)) (x : X) : 0 ≤ F i x := Fin.cases
    (motive := fun k => 0 ≤ F k x) (mul_nonneg (sq_nonneg H) (hf 0 x)) (fun j => hf j.succ x) i
  have hhead : ∑ x, (F 0 x)^(n+1) ≤ C*(min r h)^2 := by
    simpa only [F, Fin.cases_zero, mul_pow, ← Finset.mul_sum] using hfirst
  have htail (i : Fin n) : ∑ x, (F i.succ x)^(n+1) ≤ C*h^2 := hrest i
  have hprod (x : X) : ∏ i, F i x = H^2 * ∏ i, f i x := by
    rw [Fin.prod_univ_succ (fun i => F i x), Fin.prod_univ_succ (fun i => f i x)]
    simp [F, mul_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hH)).2
  calc
    _ = ∑ x, ∏ i, F i x := by simp only [hprod, ← Finset.mul_sum, mul_comm]
    _ ≤ _ := XYOverlap.mixedAtJump n hC hr hh F hpos hhead htail

/-- The middle contour needs a summable shell weight of exponent 1+p.
Every strictly positive inner exponent p suffices. -/
theorem middleShellBudget {p : ℝ} (hp : 0 < p) :
    Summable (fun j : ℕ => 1/((j:ℝ)+1)^(1+p)) := by
  have h := (Real.summable_nat_rpow_inv (p := 1+p)).mpr (by linarith)
  simpa [Nat.cast_add, one_div] using (summable_nat_add_iff 1).mpr h

def responseExponent : ℝ := (XYIteration.eta+1/8)/2

theorem responseMargin : (1/8 : ℝ) < responseExponent ∧ responseExponent < XYIteration.eta := by
  unfold responseExponent
  constructor <;> linarith only [XYIteration.eta_lower]

theorem referenceThreshold {B : ℝ} (hB : 0 ≤ B) :
    ∃ gm : ℝ, 0 < gm ∧ gm ≤ 1/25 ∧ ∀ g, 0 ≤ g → g ≤ gm →
      responseExponent ≤ XYIteration.eta-B*g := by
  let gm := min (1/25 : ℝ) ((XYIteration.eta-responseExponent)/(1+B))
  refine ⟨gm, lt_min (by norm_num) (div_pos (sub_pos.mpr responseMargin.2) (by linarith)),
    min_le_left .., ?_⟩
  intro g hg hgm
  have h := (le_div_iff₀ (show 0 < 1+B by linarith)).mp (hgm.trans (min_le_right ..))
  nlinarith only [h, hg]

theorem responseShellBudget (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ)^(1/8-responseExponent))^j ≤
      1/(1-(2 : ℝ)^(1/8-responseExponent)) :=
  XYOverlap.negativeShellBudget (sub_neg.mpr responseMargin.1) n

/-- The shell with index j costs at most m+1 times its thermal weight. -/
theorem outerShellBudget {p : ℝ} (hp : 1 < p) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), (1+(m:ℝ)-j) / ((j:ℝ)+1)^p ≤
      (1+(m:ℝ)) * ∑' j : ℕ, 1 / ((j:ℝ)+1)^p := by
  have hs : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^p) := by
    have h := (Real.summable_nat_rpow_inv (p := p)).mpr hp
    simpa [Nat.cast_add, one_div] using (summable_nat_add_iff 1).mpr h
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), (1+(m:ℝ)) * (1/((j:ℝ)+1)^p) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) j])
        (Real.rpow_nonneg (by positivity) _)
    _ = (1+(m:ℝ)) * ∑ j ∈ Finset.range (m+1), 1/((j:ℝ)+1)^p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_tsum _ (fun _ _ => by positivity) hs) (by positivity)

private theorem radialIntegrable {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => 1/(t*(1+Real.log t)^n)) volume a b := by
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := by linarith only [ha, ht.1]
  have hlog (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ Real.log t := Real.log_nonneg (ha.trans ht.1)
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply continuousOn_const.div (continuousOn_id.mul
    ((continuousOn_const.add (Real.continuousOn_log.mono (fun t ht => (hpos t ht).ne'))).pow n))
  intro t ht
  exact mul_ne_zero (hpos t ht).ne' (pow_ne_zero _ (by linarith only [hlog t ht]))

theorem radialEnergy {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1/(t*(1+Real.log t)^2) = 1/(1+Real.log a)-1/(1+Real.log b) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -(1+Real.log t)⁻¹) (f' := fun t : ℝ => 1/(t*(1+Real.log t)^2))
    (a := a) (b := b) (fun t ht => by
      rw [uIcc_of_le hab] at ht
      have ht0 : 0 < t := by linarith only [ha, ht.1]
      have hd : 0 < 1+Real.log t := by linarith only [Real.log_nonneg (ha.trans ht.1)]
      convert (((Real.hasDerivAt_log ht0.ne').const_add 1).inv hd.ne').neg using 1
      field_simp [ht0.ne',hd.ne']) (radialIntegrable ha hab 2)
  simpa [one_div, sub_eq_add_neg, add_comm] using h

theorem radialLogLog {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1/(t*(1+Real.log t)) = Real.log (1+Real.log b)-Real.log (1+Real.log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.log (1+Real.log t))
  · intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith only [ha, ht.1]
    have hd : 0 < 1+Real.log t := by linarith only [Real.log_nonneg (ha.trans ht.1)]
    convert ((Real.hasDerivAt_log ht0.ne').const_add 1).log hd.ne' using 1
    field_simp [ht0.ne', hd.ne']
  · simpa using radialIntegrable ha hab 1

/-- The left side is the inverse-square mass of the square shell of radius m:
four axis points, four corners, and eight copies of each interior slope. -/
theorem squareShellInverseSquare (m : ℕ) (hm : 0 < m) :
    2/(m:ℝ)^2 + 8 * ∑ j ∈ Finset.range m, 1/((m:ℝ)^2 + ((j:ℝ)+1)^2) ≤
      2/(m:ℝ)^2 + 2*Real.pi/m := by
  let M : ℝ := m
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast hm
  let f := fun x : ℝ => 1/(M^2+x^2)
  have anti : AntitoneOn f (Icc 0 (0+(m:ℝ))) := by
    intro x hx y _ hxy
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (sq_le_sq' (by linarith only [hx.1, hxy]) hxy) _
  have hsum := anti.sum_le_integral
  have hc : Continuous f := continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun x => by change M^2+x^2 ≠ 0; positivity)
  have hi : (∫ x in (0:ℝ)..M, f x) = Real.pi/(4*M) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Real.arctan (x/M)/M)
      (f' := f) (a := 0) (b := M) (fun x _ => by
        have hd := ((Real.hasDerivAt_arctan (x/M)).comp x ((hasDerivAt_id x).div_const M)).div_const M
        convert hd using 1
        dsimp [f]
        field_simp [hM.ne']
        ring) (hc.intervalIntegrable _ _)
    simpa only [div_self hM.ne', zero_div, Real.arctan_one, Real.arctan_zero, sub_zero,
      div_div] using h
  change 2/M^2 + 8 * ∑ j ∈ Finset.range m, f ((j:ℝ)+1) ≤ 2/M^2+2*Real.pi/M
  have h' : ∑ j ∈ Finset.range m, f ((j:ℝ)+1) ≤ Real.pi/(4*M) := by
    rw [← hi]
    simpa [M] using hsum
  calc
    _ ≤ 2/M^2 + 8*(Real.pi/(4*M)) := by linarith only [h']
    _ = _ := by ring

def tilted {n : ℕ} {E : Type*} (ends : E → Sites n × Sites n) (J : E → ℝ)
    (a : Sites n → ℝ) (t : ℝ) (e : E) := J e * (1 + t * twistCost ends a e)

private theorem tilted_nonneg {n : ℕ} {E : Type*} (ends : E → Sites n × Sites n)
    {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (a : Sites n → ℝ) {t : ℝ} (ht : 0 ≤ t) (e : E) :
    0 ≤ tilted ends J a t e :=
  mul_nonneg (hJ e) (add_nonneg zero_le_one (mul_nonneg ht (twistCost_nonneg ..)))

/-- Apply the thermal identity twice and the bare contour once. The middle
field can depend on the outer tilt and the measured edge. The inner field
can also depend on the middle tilt and on the edge inside its energy sum. -/
theorem threeContours {n : ℕ} {E : Type*} [Fintype E]
    (ends : E → Sites n × Sites n) (J q₀ q₁ : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (a : Sites n → ℝ) (x y : Sites n)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∀ e : E, ∃ w : Sites n → ℝ,
      (∀ u ∈ Ioo (0:ℝ) 1, ∀ f : E, ∃ v : Sites n → ℝ,
        Real.exp (-radians v (ends f).1 (ends f).2 +
          ∑ k, tilted ends (tilted ends J a t) w u k * twistCost ends v k) ≤ q₀ f) ∧
      Real.exp (-radians w (ends e).1 (ends e).2 +
        ∑ f, tilted ends J a t f * twistCost ends w f * q₀ f) ≤ q₁ e) :
    |corr ends J x y| ≤ Real.exp (-radians a x y + ∑ e, J e * twistCost ends a e * q₁ e) := by
  apply finiteXYThermalBound ends J hJ x y a q₁
  intro t ht e
  obtain ⟨w, hin, hmid⟩ := h t ht e
  have htJ := tilted_nonneg ends hJ a ht.1.le
  apply (le_abs_self _).trans
  refine (finiteXYThermalBound ends (tilted ends J a t) htJ _ _ w q₀ ?_).trans hmid
  intro u hu f
  obtain ⟨v, hv⟩ := hin u hu f
  apply (le_abs_self _).trans
  exact (finiteXYBareBound ends _ (tilted_nonneg ends htJ w hu.1.le) _ _ v).trans hv

/-- The two finite-graph integrals are the physical compact XY integrals. -/
theorem nestedContour {n : ℕ} {E : Type*} [Fintype E]
    (ends : E → Sites n × Sites n) (J s : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (a : Sites n → ℝ) (x y : Sites n) {r b U p D : ℝ}
    (hr : 1 ≤ r) (hb : 0 ≤ b) (hDb : D*b ≤ 1)
    (hdrop : radians a x y = 2*b*Real.log r)
    (hin : ∀ t ∈ Ioo (0:ℝ) 1, ∀ e : E, ∃ v : Sites n → ℝ,
      -radians v (ends e).1 (ends e).2 + ∑ f, tilted ends J a t f * twistCost ends v f ≤
        U-p*Real.log (1+Real.log (s e)))
    (hout : ∑ e, J e * twistCost ends a e * min 1 (Real.exp (U-p*Real.log (1+Real.log (s e))))
      ≤ D * b^2 * (1+Real.log r)) :
    |corr ends J x y| ≤ Real.exp (D*b^2) * r^(-b) := by
  let q := fun e => min 1 (Real.exp (U-p*Real.log (1+Real.log (s e))))
  have hobs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (e : E) :
      corr ends (tilted ends J a t) (ends e).1 (ends e).2 ≤ q e := by
    obtain ⟨v,hv⟩ := hin t ht e
    have hpos (f : E) : 0 ≤ tilted ends J a t f :=
      mul_nonneg (hJ f) (add_nonneg zero_le_one (mul_nonneg ht.1.le (twistCost_nonneg ..)))
    apply le_min (corr_le_one ..)
    exact (le_abs_self _).trans ((finiteXYBareBound ends _ hpos (ends e).1 (ends e).2 v).trans
      (Real.exp_le_exp.mpr hv))
  have ht := finiteXYThermalBound ends J hJ x y a q hobs
  have hlog := Real.log_nonneg hr
  have hcost := mul_le_mul_of_nonneg_right hDb (mul_nonneg hb hlog)
  refine ht.trans ?_
  rw [hdrop, Real.rpow_def_of_pos (zero_lt_one.trans_le hr), ← Real.exp_add, Real.exp_le_exp]
  change - (2*b*Real.log r) +
    ∑ e, J e * twistCost ends a e * min 1 (Real.exp (U-p*Real.log (1+Real.log (s e)))) ≤ _
  nlinarith only [hout, hcost]

def squareWeight {s : ℕ} (K g δ : ℝ) (e : Square s × Square s) : ℝ :=
  if squareDistSq e = 1 then K/2 else
    if 1 < squareDistSq e then g * (squareDistSq e : ℝ)^((-4+δ)/2) / 2 else 0

def energy (s : ℕ) (K g δ : ℝ) :=
  bondSum (id : Square s × Square s → _) (squareWeight K g δ)

def order (K g δ : ℝ) := limsup (fun s =>
  expectation (angleMeasure (Square s)) (energy s K g δ) 0 (squaredMag (Square s)) 0) atTop

theorem targetEnergy (s : ℕ) (g : ℝ) : energy s (6/5) g (1/8) = squareHamiltonian s g := by
  unfold energy squareHamiltonian
  congr 1
  funext e
  by_cases h : squareDistSq e = 1
  · simp [squareWeight, squareShort, squareTail, h]
  · by_cases h' : 1 < squareDistSq e
    · simp [squareWeight, squareShort, squareTail, h, h']
      ring_nf
    · simp [squareWeight, squareShort, squareTail, h, h']

/-- The cutoff stays fixed while the square side goes to infinity. -/
theorem orderFromWindow {K g δ A b R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hpairs : ∀ s : ℕ, ∀ i j : Square s, R ≤ squareScale i j →
      expectation (angleMeasure _) (energy s K g δ) 0 (bond i j) 0 ≤ A*R^(-b)) :
    order K g δ ≤ A*R^(-b) := by
  apply squareLimit_of_farBound (fun s => energy s K g δ)
    (fun s => squareCover s ⌈16*R⌉₊) ((4*⌈16*R⌉₊+3)^2)
  · exact mul_nonneg hA (Real.rpow_nonneg (by linarith) _)
  · exact Eventually.of_forall fun s i => squareCover_card ..
  · exact Eventually.of_forall fun s i j hn => hpairs s i j (squareScale_of_outside i j hn)

/-- Data and deterministic energy estimates for a specified outer source. -/
structure FieldBounds {n : ℕ} {E : Type*} [Fintype E] (ends : E → Sites n × Sites n)
    (J : E → ℝ) (x y : Sites n) (R b U p D : ℝ) where
  field : Sites n → ℝ
  scale : E → ℝ
  drop : radians field x y = 2*b*Real.log R
  inner : ∀ t ∈ Ioo (0:ℝ) 1, ∀ e : E, ∃ v : Sites n → ℝ,
    -radians v (ends e).1 (ends e).2 + ∑ f, tilted ends J field t f * twistCost ends v f ≤
      U-p*Real.log (1+Real.log (scale e))
  outer : ∑ e, J e * twistCost ends field e * min 1 (Real.exp (U-p*Real.log (1+Real.log (scale e))))
    ≤ D*b^2*(1+Real.log R)

theorem squareOrderFromContours {K g δ R b U p D : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hR : 1 ≤ R) (hb : 0 ≤ b) (hDb : D*b ≤ 1)
    (hc : ∀ s : ℕ, ∀ i j : Square s, R ≤ squareScale i j → Nonempty
      (FieldBounds (XYIteration.squareEnds s) (squareWeight K g δ)
        ((XYIteration.squareLabel s).symm i) ((XYIteration.squareLabel s).symm j) R b U p D)) :
    order K g δ ≤ Real.exp (D*b^2) * R^(-b) := by
  apply orderFromWindow (Real.exp_nonneg _) hR
  intro s i j hij
  obtain ⟨c⟩ := hc s i j hij
  have hJ (e : Square s × Square s) : 0 ≤ squareWeight K g δ e := by
    unfold squareWeight
    split_ifs <;> positivity
  change expectation _ (bondSum id (squareWeight K g δ)) _ _ _ ≤ _
  rw [XYIteration.squareCorrelation_reindex]
  exact (le_abs_self _).trans
    (nestedContour _ _ c.scale hJ c.field _ _ hR hb hDb c.drop c.inner c.outer)

theorem zeroOfAllRadii {q A b : ℝ} (hq : 0 ≤ q) (hb : 0 < b)
    (h : ∀ R : ℝ, 1 ≤ R → q ≤ A*R^(-b)) : q = 0 := by
  have ht := (tendsto_rpow_neg_atTop hb).const_mul A
  simp only [mul_zero] at ht
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    ((eventually_ge_atTop (1:ℝ)).mono (fun R hR => h R hR))) hq

/-- Apply with u = -log C and s = log r when C is between two powers. -/
theorem powerCorrelationTransform {u s : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : Tendsto s atTop atTop) (hu : ∀ᶠ n in atTop, a*s n ≤ u n ∧ u n ≤ b*s n) :
    Tendsto (fun n => Real.log (u n)/Real.log (s n)) atTop (𝓝 1) := by
  have hlog := Real.tendsto_log_atTop.comp hs
  have hconst (c : ℝ) : Tendsto (fun n => c/Real.log (s n)+1) atTop (𝓝 1) := by
    have hz : Tendsto (fun n => c/Real.log (s n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
    simpa using hz.add_const 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst (Real.log a)) (hconst (Real.log b))
  · filter_upwards [hu, hs.eventually_gt_atTop 1] with n h hn
    have ht : 0 < s n := zero_lt_one.trans hn
    have hpos := Real.log_pos hn
    have hlow := Real.log_le_log (mul_pos ha ht) h.1
    rw [Real.log_mul ha.ne' ht.ne'] at hlow
    convert div_le_div_of_nonneg_right hlow hpos.le using 1
    rw [add_div, div_self hpos.ne']
  · filter_upwards [hu, hs.eventually_gt_atTop 1] with n h hn
    have ht : 0 < s n := zero_lt_one.trans hn
    have hpos := Real.log_pos hn
    have hhigh := Real.log_le_log (lt_of_lt_of_le (mul_pos ha ht) h.1) h.2
    rw [Real.log_mul hb.ne' ht.ne'] at hhigh
    convert div_le_div_of_nonneg_right hhigh hpos.le using 1
    rw [add_div, div_self hpos.ne']

/-- For a logarithmic correlation law the same transform tends to zero. -/
theorem logarithmicCorrelationTransform {u s : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : Tendsto s atTop atTop)
    (hu : ∀ᶠ n in atTop, a*Real.log (s n) ≤ u n ∧ u n ≤ b*Real.log (s n)) :
    Tendsto (fun n => Real.log (u n)/Real.log (s n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => Real.log (s n)) atTop atTop := Real.tendsto_log_atTop.comp hs
  have h₁ := powerCorrelationTransform ha hb hlog hu
  have hz : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hprod := h₁.mul (hz.comp hlog)
  simp only [mul_zero] at hprod
  apply hprod.congr'
  filter_upwards [hlog.eventually_gt_atTop 1] with n hn
  change Real.log (u n)/Real.log (Real.log (s n)) * (Real.log (Real.log (s n))/Real.log (s n)) = _
  field_simp [(Real.log_pos hn).ne', (zero_lt_one.trans hn).ne']

theorem cappedPower {G g δ b : ℝ} (hg : 0 < g) (hG : g < G) (hδ : 0 < δ) :
    let R := Real.exp (Real.log (G/g)/δ)
    1 ≤ R ∧ g*R^δ = G ∧ R^(-b) = Real.exp (-b*Real.log (G/g)/δ) := by
  have hratio : 1 < G/g := (one_lt_div hg).mpr hG
  have hpos := zero_lt_one.trans hratio
  dsimp only
  constructor
  · exact Real.one_le_exp (div_nonneg (Real.log_nonneg hratio.le) hδ.le)
  constructor
  · rw [← Real.exp_mul, div_mul_cancel₀ _ hδ.ne', Real.exp_log hpos]
    field_simp
  · rw [← Real.exp_mul]
    congr 1
    ring

/-- A bound uniform in the detuning excludes every positive algebraic onset. -/
theorem flatOnset {q : ℝ → ℝ} {A c : ℝ} (hc : 0 < c) (s : ℝ)
    (hbound : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ q δ ∧ q δ ≤ A*Real.exp (-c/δ)) :
    Tendsto (fun δ => q δ / δ^s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp
    (tendsto_inv_zero_atTop (𝕜 := ℝ))).const_mul A
  simp only [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hbound, self_mem_nhdsWithin] with δ h hδ
    exact div_nonneg h.1 (Real.rpow_nonneg (le_of_lt hδ) _)
  · filter_upwards [hbound, self_mem_nhdsWithin] with δ h hδ
    have hδ' : 0 < δ := hδ
    change q δ / δ^s ≤ A * ((δ⁻¹)^s * Real.exp (-c*δ⁻¹))
    rw [Real.inv_rpow hδ'.le, ← div_eq_mul_inv]
    calc
      _ ≤ (A*Real.exp (-c/δ))/δ^s :=
        div_le_div_of_nonneg_right h.2 (Real.rpow_nonneg hδ'.le _)
      _ = _ := by ring

#print axioms innerMargin
#print axioms seedMargin
#print axioms costScale
#print axioms farLogShells
#print axioms mixedLogMoment
#print axioms middleShellBudget
#print axioms responseMargin
#print axioms referenceThreshold
#print axioms responseShellBudget
#print axioms outerShellBudget
#print axioms radialEnergy
#print axioms radialLogLog
#print axioms squareShellInverseSquare
#print axioms nestedContour
#print axioms threeContours
#print axioms targetEnergy
#print axioms orderFromWindow
#print axioms squareOrderFromContours
#print axioms zeroOfAllRadii
#print axioms powerCorrelationTransform
#print axioms logarithmicCorrelationTransform
#print axioms cappedPower
#print axioms flatOnset

end XYMarginal
