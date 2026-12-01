import XYMarginal

/-! Concrete site-centred trial fields on the minimum-image square torus.
Lengths are Euclidean and the fields in this module are in radians. -/

noncomputable section
open Finset XYMagnetization
open scoped BigOperators

namespace XYMarginalLattice

private def components {n : ℕ} (x y : Square n) : ℂ :=
  ⟨axisDistance x.1 y.1, axisDistance x.2 y.2⟩

def length {n : ℕ} (x y : Square n) : ℝ := ‖components x y‖

theorem length_eq {n : ℕ} (x y : Square n) :
    length x y = Real.sqrt (squareDistSq (x,y) : ℝ) := by
  simp [length, components, squareDistSq, Complex.norm_eq_abs, Complex.abs_def,
    Complex.normSq_mk, pow_two]

theorem length_self {n : ℕ} (x : Square n) : length x x = 0 := by
  simp [length_eq, squareDistSq, axisDistance]

theorem length_symm {n : ℕ} (x y : Square n) : length x y = length y x := by
  simp only [length_eq, squareDistSq, axisDistance, max_comm x.1.val y.1.val,
    min_comm x.1.val y.1.val, max_comm x.2.val y.2.val, min_comm x.2.val y.2.val]

theorem length_triangle {n : ℕ} (x y z : Square n) :
    length x z ≤ length x y + length y z := by
  have h₁ : (axisDistance x.1 z.1 : ℝ) ≤ axisDistance x.1 y.1 + axisDistance y.1 z.1 := by
    exact_mod_cast axisDistance_triangle x.1 y.1 z.1
  have h₂ : (axisDistance x.2 z.2 : ℝ) ≤ axisDistance x.2 y.2 + axisDistance y.2 z.2 := by
    exact_mod_cast axisDistance_triangle x.2 y.2 z.2
  refine le_trans ?_ (norm_add_le (components x y) (components y z))
  rw [length, Complex.norm_eq_abs, Complex.norm_eq_abs, Complex.abs_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, components]
  exact add_le_add (mul_self_le_mul_self (by positivity) h₁) (mul_self_le_mul_self (by positivity) h₂)

theorem maxDistance_le_length {n : ℕ} (x y : Square n) : (squareDistance x y : ℝ) ≤ length x y := by
  rw [squareDistance, Nat.cast_max]
  exact max_le (Complex.re_le_abs (components x y)) (Complex.im_le_abs (components x y))

private theorem axis_step {n : ℕ} (a z : Fin (n+1)) :
    axisDistance a (a+z) = axisDistance 0 z := by
  have ha := a.isLt
  have hz := z.isLt
  simp only [axisDistance, Fin.val_add_eq_ite, Fin.val_zero]
  split <;> omega

theorem length_step {n : ℕ} (x z : Square n) : length x (x+z) = length 0 z := by
  simp only [length_eq, squareDistSq, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, axis_step]

def base {n : ℕ} (c x : Square n) : ℝ := max (length c x) 1
def H (k : ℝ) : ℝ := 1 + Real.log k
def peak {n : ℕ} (R : ℝ) (c x : Square n) : ℝ :=
  Real.log (H R) - Real.log (H (min (base c x) R))
def nearRadius {n : ℕ} (c x y : Square n) : ℝ := min (base c x) (base c y)
def bondCost {n : ℕ} (R : ℝ) (c x y : Square n) : ℝ :=
  Real.cosh (2*(peak R c x-peak R c y))-1

theorem Hpos {k : ℝ} (hk : 1 ≤ k) : 0 < H k := by
  unfold H
  linarith only [Real.log_nonneg hk]

theorem Hmono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : H x ≤ H y :=
  add_le_add_left (Real.log_le_log (zero_lt_one.trans_le hx) hxy) _

theorem peak_drop {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (x y : Square n) (hxy : R ≤ length x y) :
    let v := fun u => peak R x u - peak R y u
    v x - v y = 2*Real.log (H R) := by
  have hyx : R ≤ length y x := by rwa [length_symm]
  dsimp only
  simp [peak, base, length_self, hR, min_eq_right (hxy.trans (le_max_left ..)),
    min_eq_right (hyx.trans (le_max_left ..)), H]
  ring

private theorem scalarCost {x : ℝ} (hx : 1 ≤ x) :
    Real.cosh (2*Real.log x)-1 ≤ 2*(x-1)^2 := by
  have hp := zero_lt_one.trans_le hx
  have hid : Real.cosh (2*Real.log x)-1 = (x-1/x)^2/2 := by
    rw [show 2*Real.log x = Real.log (x^2) by rw [Real.log_pow]; norm_num,
      Real.cosh_log (sq_pos_of_pos hp)]
    field_simp [hp.ne']
    ring
  have hlo : 0 ≤ x-1/x := by
    have h := (div_le_one hp).2 hx
    linarith
  have hhi : x-1/x ≤ 2*(x-1) := by
    have h : 2*x-x^2 ≤ 1 := by nlinarith only [sq_nonneg (x-1)]
    have h' : 2-x ≤ 1/x := (le_div_iff₀ hp).2 (by nlinarith only [h])
    linarith
  rw [hid]
  nlinarith only [sq_le_sq' (by linarith) hhi]

private theorem scalarBond {p q t : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgap : q ≤ p+t) :
    Real.cosh (2*(Real.log (H q)-Real.log (H p)))-1 ≤
      2*(Real.log (1+t/p)/H p)^2 := by
  have hp₀ := zero_lt_one.trans_le hp
  have hq₀ := hp₀.trans_le hpq
  have hHp := Hpos hp
  have hHq := Hpos (hp.trans hpq)
  have hratio := (one_le_div hHp).2 (Hmono hp hpq)
  rw [← Real.log_div hHq.ne' hHp.ne']
  refine (scalarCost hratio).trans ?_
  have hq : q/p ≤ 1+t/p := (div_le_iff₀ hp₀).2 (by
    calc q ≤ p+t := hgap
         _ = (1+t/p)*p := by field_simp)
  have hl := Real.log_le_log (div_pos hq₀ hp₀) hq
  rw [Real.log_div hq₀.ne' hp₀.ne'] at hl
  have hsub : H q/H p-1 = (Real.log q-Real.log p)/H p := by
    field_simp [hHp.ne']
    unfold H
    ring
  have hlin : H q/H p-1 ≤ Real.log (1+t/p)/H p := by
    rw [hsub]
    exact div_le_div_of_nonneg_right hl hHp.le
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hlin) (by norm_num)

private theorem orderedBond {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ}
    (hh : length x y ≤ h) (hxy : base c x ≤ base c y) :
    bondCost R c x y ≤ 2*(Real.log (1+min h R/base c x)/H (base c x))^2 := by
  have hx : 1 ≤ base c x := le_max_right .. 
  have hh₀ : 0 ≤ h := (norm_nonneg (components x y)).trans hh
  by_cases hxR : base c x ≤ R
  · have hdiff : base c y ≤ base c x+h := by
      apply max_le
      · exact (length_triangle c x y).trans (add_le_add (le_max_left _ _) hh)
      · linarith only [hx, hh₀]
    have hgap : min (base c y) R ≤ base c x + min h R := by
      rcases le_total h R with hle | hle
      · rw [min_eq_left hle]; exact (min_le_left ..).trans hdiff
      · rw [min_eq_right hle]; exact (min_le_right ..).trans (by linarith)
    have hc := scalarBond hx (le_min hxy hxR) hgap
    have hid : peak R c x-peak R c y =
        Real.log (H (min (base c y) R))-Real.log (H (base c x)) := by
      unfold peak
      rw [min_eq_left hxR]
      ring
    simpa only [bondCost, hid] using hc
  · have hyR : R ≤ base c y := (le_of_not_ge hxR).trans hxy
    simp only [bondCost, peak, min_eq_right (le_of_not_ge hxR), min_eq_right hyR,
      sub_self, mul_zero, Real.cosh_zero]
    positivity

theorem logLogBond {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ}
    (hh : length x y ≤ h) :
    bondCost R c x y ≤ 2*(Real.log (1+min h R/nearRadius c x y)/H (nearRadius c x y))^2 := by
  rcases le_total (base c x) (base c y) with hxy | hyx
  · simpa only [nearRadius, min_eq_left hxy] using orderedBond R c x y hh hxy
  · have hs : length y x ≤ h := by rwa [length_symm y x]
    have hb := orderedBond R c y x hs hyx
    rw [nearRadius, min_eq_right hyx]
    convert hb using 1
    unfold bondCost
    rw [← Real.cosh_neg (2*(peak R c x-peak R c y))]
    ring_nf

/-- A starting site belongs to the shell when its nearer bond endpoint does. -/
def spatialShell {n : ℕ} (c z : Square n) (k : ℝ) : Finset (Square n) :=
  univ.filter (fun x => k ≤ nearRadius c x (x+z) ∧ nearRadius c x (x+z) ≤ 2*k)

theorem spatialShell_card {n : ℕ} (c z : Square n) {k : ℝ} (hk : 1 ≤ k) :
    ((spatialShell c z k).card : ℝ) ≤ 50*k^2 := by
  classical
  let B := univ.filter (fun x => squareDistance c x ≤ ⌊2*k⌋₊)
  let T := univ.filter (fun x : Square n => x+z ∈ B)
  have memB (x : Square n) (hx : base c x ≤ 2*k) : x ∈ B :=
    mem_filter.mpr ⟨mem_univ _, Nat.le_floor ((maxDistance_le_length c x).trans
      ((le_max_left (length c x) 1).trans hx))⟩
  have hsub : spatialShell c z k ⊆ B ∪ T := by
    intro x hx
    rcases min_le_iff.mp (mem_filter.mp hx).2.2 with h | h
    · exact mem_union_left _ (memB _ h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, memB _ h⟩)
  have hT : T.card ≤ B.card :=
    card_le_card_of_injOn (fun x => x+z) (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ h => add_right_cancel h)
  have hcount : (spatialShell c z k).card ≤ B.card+B.card :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hT _))
  have hB : (B.card : ℝ) ≤ 25*k^2 := calc
    _ ≤ (2*(⌊2*k⌋₊:ℝ)+1)^2 := by exact_mod_cast squareBall_card_sharp n ⌊2*k⌋₊ c
    _ ≤ (5*k)^2 := by
      apply pow_le_pow_left (by positivity)
      linarith only [Nat.floor_le (show 0 ≤ 2*k by linarith), hk]
    _ = _ := by ring
  have h' : ((spatialShell c z k).card : ℝ) ≤ (B.card:ℝ)+B.card := by exact_mod_cast hcount
  linarith

/-- An actual fixed-displacement moment on a square torus, uniform in support radius and size. -/
theorem shellMoment {n : ℕ} (R : ℝ) (c z : Square n) {k h : ℝ}
    (hR : 1 ≤ R) (hk : 1 ≤ k) (hh : length 0 z ≤ h) (m : ℕ) :
    ∑ x ∈ spatialShell c z k, (bondCost R c x (x+z))^m ≤
      50*k^2*(2*(h/(k*H k))^2)^m := by
  have hh₀ : 0 ≤ h := (norm_nonneg (components 0 z)).trans hh
  have hk₀ := zero_lt_one.trans_le hk
  have ht₀ : 0 ≤ min h R := le_min hh₀ (by linarith)
  have bound (x : Square n) (hx : x ∈ spatialShell c z k) :
      bondCost R c x (x+z) ≤ 2*(h/(k*H k))^2 := by
    let a := nearRadius c x (x+z)
    have hka : k ≤ a := (mem_filter.mp hx).2.1
    have ha := hk.trans hka
    have ha₀ := hk₀.trans_le hka
    have hp : 1 ≤ 1+min h R/a := by linarith only [div_nonneg ht₀ ha₀.le]
    have hl : Real.log (1+min h R/a) ≤ h/k := calc
      _ ≤ min h R/a := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hp)]
      _ ≤ h/a := div_le_div_of_nonneg_right (min_le_left ..) ha₀.le
      _ ≤ h/k := div_le_div_of_nonneg_left hh₀ hk₀ hka
    have hquot : Real.log (1+min h R/a)/H a ≤ h/(k*H k) := calc
      _ ≤ (h/k)/H a := div_le_div_of_nonneg_right hl (Hpos ha).le
      _ ≤ (h/k)/H k := div_le_div_of_nonneg_left (div_nonneg hh₀ hk₀.le) (Hpos hk) (Hmono hk hka)
      _ = _ := by ring
    have hstep : length x (x+z) ≤ h := by rwa [length_step]
    exact (logLogBond R c x (x+z) hstep).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left (div_nonneg (Real.log_nonneg hp) (Hpos ha).le) hquot 2) (by norm_num))
  calc
    _ ≤ ∑ _x ∈ spatialShell c z k, (2*(h/(k*H k))^2)^m := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_left (sub_nonneg.mpr (Real.one_le_cosh _)) (bound x hx) m
    _ = ((spatialShell c z k).card:ℝ)*(2*(h/(k*H k))^2)^m := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (spatialShell_card c z hk) (by positivity)

/-- Far sites with nearer radius at least 2h are covered by these dyadic shells.
The sum over any finite number of shells costs O(h²/H(h)), independently of the torus. -/
theorem farSpatialCost {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ} (hR : 1 ≤ R)
    (hh : 1 ≤ h) (hz : length 0 z ≤ h) (N : ℕ) :
    ∑ j ∈ range N, ∑ x ∈ spatialShell c z (h*2^(j+1)), bondCost R c x (x+z) ≤
      100*h^2*((1/H h)/Real.log 2) := by
  have hp := zero_lt_one.trans_le hh
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have single (j : ℕ) :
      ∑ x ∈ spatialShell c z (h*2^(j+1)), bondCost R c x (x+z) ≤
        100*h^2*(1/(H h+((j:ℝ)+1)*Real.log 2)^2) := by
    let k := h*2^(j+1)
    have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hh (one_le_pow_of_one_le (by norm_num) _)
    have hk₀ := zero_lt_one.trans_le hk
    have hH := Hpos hk
    have hid : H k = H h+((j:ℝ)+1)*Real.log 2 := by
      dsimp only [H, k]
      rw [Real.log_mul hp.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    rw [← hid]
    calc
      _ ≤ 50*k^2*(2*(h/(k*H k))^2)^1 := by simpa only [pow_one] using shellMoment R c z hR hk hz 1
      _ = _ := by field_simp [hk₀.ne', hH.ne']; ring
  have htail := XYMarginal.farLogShells (Hpos hh) hlog N
  have hlast : 0 ≤ 1/(H h+(N:ℝ)*Real.log 2) := by have := Hpos hh; positivity
  calc
    _ ≤ ∑ j ∈ range N, 100*h^2*(1/(H h+((j:ℝ)+1)*Real.log 2)^2) :=
      sum_le_sum (fun j _ => single j)
    _ = 100*h^2*∑ j ∈ range N, 1/(H h+((j:ℝ)+1)*Real.log 2)^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (htail.trans (div_le_div_of_nonneg_right (by linarith only [hlast]) hlog.le)) (by positivity)

theorem twoPeakCost {n : ℕ} (R : ℝ) (c d x y : Square n) :
    Real.cosh ((peak R c x - peak R d x) - (peak R c y - peak R d y)) - 1 ≤
      (bondCost R c x y + bondCost R d x y)/2 := by
  convert XYTwist.twoProfileCost (peak R c x - peak R c y) (peak R d x - peak R d y) using 3
  ring

def inside {n : ℕ} (c z : Square n) (u : ℝ) : Finset (Square n) :=
  univ.filter (fun x => nearRadius c x (x+z) ≤ u)

theorem near_one {n : ℕ} (c x y : Square n) : 1 ≤ nearRadius c x y :=
  le_min (le_max_right ..) (le_max_right ..)

theorem extend_disc {n : ℕ} (c z : Square n) {k : ℝ} (hk : 0 ≤ k) :
    inside c z k ⊆ inside c z (k*2) ∧
    inside c z (k*2) \ inside c z k ⊆ spatialShell c z k := by
  constructor
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (by linarith)⟩
  · intro x hx
    rcases mem_sdiff.mp hx with ⟨hin, hout⟩
    have hnot : ¬ nearRadius c x (x+z) ≤ k := fun he => hout (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact mem_filter.mpr ⟨mem_univ _, (lt_of_not_ge hnot).le, by simpa [mul_comm] using (mem_filter.mp hin).2⟩

theorem discs_exhaust {n : ℕ} (c z : Square n) {h : ℝ} (hh : 1 ≤ h) :
    ∃ j : ℕ, inside c z (2*h*2^j) = univ := by
  let M := ∑ x : Square n, nearRadius c x (x+z)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt M (show (1:ℝ)<2 by norm_num)
  have hrad : (2:ℝ)^j ≤ 2*h*2^j := le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨j, eq_univ_of_forall (fun x => ?_)⟩
  have hx : nearRadius c x (x+z) ≤ M := single_le_sum (f := fun u => nearRadius c u (u+z))
    (fun u _ => zero_le_one.trans (near_one ..)) (mem_univ x)
  exact mem_filter.mpr ⟨mem_univ _, hx.trans (hj.le.trans hrad)⟩

/-- Summing 1+t/a over both endpoint discs costs O(t²), where a is the nearer radius. -/
theorem nearWeight {n : ℕ} (c z : Square n) {t : ℝ} (ht : 1 ≤ t) :
    ∑ x ∈ inside c z (2*t), (1+t/nearRadius c x (x+z)) ≤ 1000*t^2 := by
  classical
  let w := fun x : Square n => 1+t/nearRadius c x (x+z)
  have ht₀ := zero_lt_one.trans_le ht
  have shell (k : ℝ) (hk : 1 ≤ k) (S : Finset (Square n)) (hs : S ⊆ spatialShell c z k) :
      ∑ x ∈ S, w x ≤ 50*(k^2+t*k) := by
    have hk₀ := zero_lt_one.trans_le hk
    have hcard : (S.card:ℝ) ≤ ((spatialShell c z k).card:ℝ) := by exact_mod_cast card_le_card hs
    calc
      _ ≤ ∑ _x ∈ S, (1+t/k) := sum_le_sum (fun x hx =>
        add_le_add_left (div_le_div_of_nonneg_left ht₀.le hk₀ (mem_filter.mp (hs hx)).2.1) 1)
      _ = (S.card:ℝ)*(1+t/k) := by simp; ring
      _ ≤ 50*k^2*(1+t/k) := mul_le_mul_of_nonneg_right (hcard.trans (spatialShell_card c z hk))
        (by positivity)
      _ = _ := by field_simp; ring
  have dyad (j : ℕ) : ∑ x ∈ inside c z (2^j), w x ≤ 50*((2^j:ℝ)^2+t*2^j) := by
    induction j with
    | zero =>
      simp only [pow_zero]
      apply shell 1 le_rfl
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, near_one .., (mem_filter.mp hx).2.trans (by norm_num)⟩
    | succ j ih =>
      let k : ℝ := 2^j
      have hk : 1 ≤ k := one_le_pow_of_one_le (by norm_num) _
      obtain ⟨sub, diff⟩ := extend_disc c z (zero_le_one.trans hk)
      rw [pow_succ]
      change ∑ x ∈ inside c z (k*2), w x ≤ 50*((k*2)^2+t*(k*2))
      rw [← sum_sdiff sub (f := w)]
      have he := add_le_add (shell k hk _ diff) ih
      exact he.trans (by change 50*(k^2+t*k) + 50*(k^2+t*k) ≤ _; nlinarith only [sq_nonneg k])
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (show 1 ≤ 2*t by linarith) (show (1:ℝ) < 2 by norm_num)
  have incl : inside c z (2*t) ⊆ inside c z (2^(j+1)) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hj'.le⟩
  have hw (x : Square n) : 0 ≤ w x := by
    have := near_one c x (x+z)
    dsimp [w]
    positivity
  have hd : (2:ℝ)^(j+1) ≤ 4*t := by rw [pow_succ]; linarith
  exact (sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => hw x)).trans ((dyad (j+1)).trans (calc
    _ ≤ 50*((4*t)^2+t*(4*t)) := by gcongr
    _ = _ := by ring))

def nearFactor (m : ℕ) : ℝ := 2^m*(Nat.factorial (4*m):ℝ)*Real.exp 1

/-- Exponential domination turns the logarithmic numerator into an integrable radial weight. -/
private theorem nearPoint {n : ℕ} (R : ℝ) (c x y : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length x y ≤ h) (m : ℕ) :
    (bondCost R c x y)^m*(H (min h R))^(2*m) ≤
      nearFactor m*(1+min h R/nearRadius c x y) := by
  let t := min h R
  let a := nearRadius c x y
  let s := Real.log (1+t/a)
  have ht : 1 ≤ t := le_min hh hR
  have ha : 1 ≤ a := near_one .. 
  have ha₀ := zero_lt_one.trans_le ha
  have ht₀ := zero_lt_one.trans_le ht
  have hHa : 1 ≤ H a := by unfold H; linarith only [Real.log_nonneg ha]
  have hhp := Hpos ha
  have hx : 1 ≤ 1+t/a := by linarith only [div_nonneg ht₀.le ha₀.le]
  have hs : 0 ≤ s := Real.log_nonneg hx
  have hHt := Hpos ht
  have hr : H t/H a ≤ 1+s := by
    have hta : t ≤ a*(1+t/a) := by field_simp; linarith
    have hl := Real.log_le_log ht₀ hta
    rw [Real.log_mul ha₀.ne' (zero_lt_one.trans_le hx).ne'] at hl
    apply (div_le_iff₀ hhp).2
    change H t ≤ (1+s)*H a
    have hbase : H t ≤ H a+s := by dsimp [H,s]; linarith only [hl]
    nlinarith only [hbase, mul_nonneg hs (sub_nonneg.mpr hHa)]
  have hsl : s*(H t/H a) ≤ (1+s)^2 :=
    (mul_le_mul_of_nonneg_left hr hs).trans (by nlinarith only [hs])
  have he := Real.pow_div_factorial_le_exp (1+s) (show 0 ≤ 1+s by linarith) (4*m)
  have hfac : (0:ℝ) < (Nat.factorial (4*m):ℝ) := by positivity
  have he' := (div_le_iff₀ hfac).1 he
  have hb := pow_le_pow_left (sub_nonneg.mpr (Real.one_le_cosh _)) (logLogBond R c x y hz) m
  calc
    _ ≤ (2*(s/H a)^2)^m*(H t)^(2*m) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (2:ℝ)^m*(s*(H t/H a))^(2*m) := by simp only [mul_pow, div_pow, ← pow_mul]; ring
    _ ≤ (2:ℝ)^m*((1+s)^2)^(2*m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left (by positivity) hsl _) (by positivity)
    _ = (2:ℝ)^m*(1+s)^(4*m) := by rw [← pow_mul, show 2*(2*m) = 4*m by omega]
    _ ≤ (2:ℝ)^m*(Real.exp (1+s)*(Nat.factorial (4*m):ℝ)) := by gcongr
    _ = _ := by rw [Real.exp_add, show Real.exp s = 1+t/a from Real.exp_log (zero_lt_one.trans_le hx)]
                dsimp [nearFactor,t,a]; ring

/-- Complete near-site moment for all positive bond lengths h ≥ 1, including h greater than R. -/
theorem nearSpatialMoment {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) (m : ℕ) :
    ∑ x ∈ inside c z (2*min h R), (bondCost R c x (x+z))^m ≤
      nearFactor m*(1000*(min h R)^2)/(H (min h R))^(2*m) := by
  let t := min h R
  have ht : 1 ≤ t := le_min hh hR
  have hden := pow_pos (Hpos ht) (2*m)
  apply (le_div_iff₀ hden).2
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ inside c z (2*t), nearFactor m*(1+t/nearRadius c x (x+z)) :=
      sum_le_sum (fun x _ => nearPoint R c x (x+z) hR hh (by rwa [length_step]) m)
    _ = nearFactor m*∑ x ∈ inside c z (2*t), (1+t/nearRadius c x (x+z)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (nearWeight c z ht) (by unfold nearFactor; positivity)

private theorem normalizedShell {n : ℕ} (R : ℝ) (c z : Square n) {k h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hk : h ≤ k) (hz : length 0 z ≤ h) {m : ℕ} (hm : 2 ≤ m) :
    (∑ x ∈ spatialShell c z k, (bondCost R c x (x+z))^m)*(H h)^(2*m) ≤
      50*2^m*h^2*(h/k)^2 := by
  have hk₁ := hh.trans hk
  have kp := zero_lt_one.trans_le hk₁
  have hhH := Hpos hh
  have hkH := Hpos hk₁
  have hq := (div_le_one kp).2 hk
  have hs : (h/k)*(H h/H k) ≤ h/k := mul_le_of_le_one_right (by positivity) ((div_le_one hkH).2 (Hmono hh hk))
  calc
    _ ≤ (50*k^2*(2*(h/(k*H k))^2)^m)*(H h)^(2*m) :=
      mul_le_mul_of_nonneg_right (shellMoment R c z hR hk₁ hz m) (by positivity)
    _ = 50*k^2*2^m*((h/k)*(H h/H k))^(2*m) := by simp only [mul_pow, div_pow, ← pow_mul]; ring
    _ ≤ 50*k^2*2^m*(h/k)^(2*m) := by gcongr
    _ ≤ 50*k^2*2^m*(h/k)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hq (by omega)) (by positivity)
    _ = _ := by field_simp; ring

theorem cost_off {n : ℕ} (R : ℝ) (c x y : Square n) (hx : R ≤ nearRadius c x y) :
    bondCost R c x y = 0 := by
  rcases le_min_iff.mp hx with ⟨h₁, h₂⟩
  simp [bondCost, peak, min_eq_right h₁, min_eq_right h₂]

private theorem supported_sum {n : ℕ} (R : ℝ) (c z : Square n) (hR : 1 ≤ R) {m : ℕ} (hm : m ≠ 0) :
    ∑ x ∈ inside c z (2*R), (bondCost R c x (x+z))^m = ∑ x : Square n, (bondCost R c x (x+z))^m := by
  apply sum_subset (subset_univ _)
  intro x _ hx
  have ho : ¬ nearRadius c x (x+z) ≤ 2*R := fun he => hx (mem_filter.mpr ⟨mem_univ _, he⟩)
  rw [cost_off R c x (x+z) (by linarith only [lt_of_not_ge ho, hR]), zero_pow hm]

/-- Unnormalised moments on *all* sites, with the logarithmic gain needed by Hölder.
This estimate holds for each integer m ≥ 2 and for every torus, cutoff and displacement. -/
theorem fullSpatialMoment {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) {m : ℕ} (hm : 2 ≤ m) :
    ∑ x : Square n, (bondCost R c x (x+z))^m ≤
      (1000*nearFactor m+100*2^m)*(min h R)^2/(H (min h R))^(2*m) := by
  classical
  have hn := nearSpatialMoment R c z hR hh hz m
  have hC : 0 ≤ nearFactor m := by unfold nearFactor; positivity
  by_cases hle : h ≤ R
  · rw [min_eq_left hle] at hn ⊢
    let w := fun x => (bondCost R c x (x+z))^m*(H h)^(2*m)
    let A := nearFactor m*(1000*h^2)
    let B := 100*(2:ℝ)^m*h^2
    have hp := zero_lt_one.trans_le hh
    have hden := pow_pos (Hpos hh) (2*m)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hw (x : Square n) : 0 ≤ w x :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) _) hden.le
    have hnear : ∑ x ∈ inside c z (2*h), w x ≤ A := by
      simpa only [w, ← sum_mul] using (le_div_iff₀ hden).mp hn
    have dyad (j : ℕ) : (∑ x ∈ inside c z (2*h*2^j), w x) + B*(h/(2*h*2^j))^2 ≤ A+B := by
      induction j with
      | zero =>
        simp only [pow_zero, mul_one]
        have he : h/(2*h) = 1/2 := by field_simp; ring
        rw [he]
        linarith only [hnear, hB]
      | succ j ih =>
        let k : ℝ := 2*h*2^j
        have hp2 : (1:ℝ) ≤ 2^j := one_le_pow_of_one_le (by norm_num) _
        have hk : h ≤ k := by dsimp [k]; nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hp2), hp.le]
        have kp := hp.trans_le hk
        obtain ⟨sub, diff⟩ := extend_disc c z kp.le
        have hsub := sum_le_sum_of_subset_of_nonneg diff (fun x _ _ => hw x)
        have hshell : ∑ x ∈ spatialShell c z k, w x ≤ (B/2)*(h/k)^2 := by
          dsimp only [w, B]
          rw [← sum_mul]
          convert normalizedShell R c z hR hh hk hz hm using 1
          ring
        have hdiff := hsub.trans hshell
        rw [pow_succ, ← mul_assoc]
        change (∑ x ∈ inside c z (k*2), w x) + B*(h/(k*2))^2 ≤ A+B
        rw [← sum_sdiff sub (f := w)]
        change (∑ x ∈ inside c z k, w x) + B*(h/k)^2 ≤ A+B at ih
        rw [show h/(k*2) = (h/k)/2 by ring]
        nlinarith only [ih, hdiff, mul_nonneg hB (sq_nonneg (h/k))]
    obtain ⟨j, hall⟩ := discs_exhaust c z hh
    have hend := dyad j
    rw [hall] at hend
    have hsum : ∑ x, w x ≤ A+B := (le_add_of_nonneg_right (mul_nonneg hB (sq_nonneg _))).trans hend
    apply (le_div_iff₀ hden).2
    rw [sum_mul]
    exact hsum.trans_eq (by dsimp [A,B]; ring)
  · have hmin := min_eq_right (le_of_not_ge hle)
    rw [hmin] at hn ⊢
    rw [← supported_sum R c z hR (show m ≠ 0 by omega)]
    refine hn.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg (Hpos hR).le _))
    calc nearFactor m*(1000*R^2) = 1000*nearFactor m*R^2 := by ring
         _ ≤ _ := by gcongr; linarith only [show (0:ℝ) ≤ 100*2^m by positivity]

/-- The first moment retains one power of H(h) in the far field. For h > R the far part is zero. -/
theorem fullFirstMoment {n : ℕ} (R : ℝ) (c z : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) :
    ∑ x : Square n, bondCost R c x (x+z) ≤
      nearFactor 1*(1000*(min h R)^2)/(H (min h R))^2 +
        (if h ≤ R then 100*h^2*((1/H h)/Real.log 2) else 0) := by
  classical
  have hn := nearSpatialMoment R c z hR hh hz 1
  simp only [pow_one, Nat.mul_one] at hn
  split_ifs with hle
  · rw [min_eq_left hle] at hn ⊢
    let f := fun x => bondCost R c x (x+z)
    have hf (x : Square n) : 0 ≤ f x := sub_nonneg.mpr (Real.one_le_cosh _)
    have shells (j : ℕ) : ∑ x ∈ inside c z (2*h*2^j), f x ≤
        (∑ x ∈ inside c z (2*h), f x) + ∑ i ∈ range j, ∑ x ∈ spatialShell c z (h*2^(i+1)), f x := by
      induction j with
      | zero => simp
      | succ j ih =>
        let k : ℝ := 2*h*2^j
        have hk : 0 ≤ k := by dsimp [k]; positivity
        obtain ⟨sub, diff⟩ := extend_disc c z hk
        have hd := sum_le_sum_of_subset_of_nonneg diff (fun x _ _ => hf x)
        have hnext : 2*h*2^(j+1) = k*2 := by dsimp only [k]; rw [pow_succ]; ring
        have hcur : h*2^(j+1) = k := by dsimp only [k]; rw [pow_succ]; ring
        rw [hnext, sum_range_succ, hcur, ← sum_sdiff sub (f := f)]
        change ∑ x ∈ inside c z k, f x ≤ _ at ih
        linarith only [hd, ih]
    obtain ⟨j, hj⟩ := discs_exhaust c z hh
    have hall := shells j
    rw [hj] at hall
    exact hall.trans (add_le_add hn (farSpatialCost R c z hR hh hz j))
  · rw [min_eq_right (le_of_not_ge hle)] at hn ⊢
    have hloc := supported_sum R c z hR (show 1 ≠ 0 by decide)
    simp only [pow_one] at hloc
    simpa only [hloc, add_zero] using hn

def pairCost {n : ℕ} (R : ℝ) (c d x y : Square n) : ℝ :=
  Real.cosh ((peak R c x-peak R d x)-(peak R c y-peak R d y))-1

/-- Two arbitrary sources: the second and third moments used in the two tilted measures
are included without any hypothesis about the locations or overlap of other sources. -/
theorem twoPeakMoment {n : ℕ} (R : ℝ) (c d z : Square n) {h : ℝ}
    (hR : 1 ≤ R) (hh : 1 ≤ h) (hz : length 0 z ≤ h) {m : ℕ} (hm : 2 ≤ m) :
    ∑ x : Square n, (pairCost R c d x (x+z))^m ≤
      2*((1000*nearFactor m+100*2^m)*(min h R)^2/(H (min h R))^(2*m)) := by
  have pt (x : Square n) : (pairCost R c d x (x+z))^m ≤
      (bondCost R c x (x+z))^m+(bondCost R d x (x+z))^m := by
    have hpair := twoPeakCost R c d x (x+z)
    change pairCost R c d x (x+z) ≤ _ at hpair
    have hv : 0 ≤ pairCost R c d x (x+z) := sub_nonneg.mpr (Real.one_le_cosh _)
    have hpos (e : Square n) : 0 ≤ (bondCost R e x (x+z))^m := pow_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) _
    rcases le_total (bondCost R c x (x+z)) (bondCost R d x (x+z)) with hl | hl
    · exact (pow_le_pow_left hv (hpair.trans (by linarith only [hl])) m).trans (le_add_of_nonneg_left (hpos c))
    · exact (pow_le_pow_left hv (hpair.trans (by linarith only [hl])) m).trans (le_add_of_nonneg_right (hpos d))
  calc
    _ ≤ ∑ x : Square n, ((bondCost R c x (x+z))^m+(bondCost R d x (x+z))^m) :=
      sum_le_sum (fun x _ => pt x)
    _ = _ := sum_add_distrib
    _ ≤ _ := by rw [two_mul]; exact add_le_add (fullSpatialMoment R c z hR hh hz hm) (fullSpatialMoment R d z hR hh hz hm)

/-- The actual field in turns used by the finite compact-angle contour integral. -/
def probeTurns {n : ℕ} (R ε : ℝ) (c d : Square n) (i : XYContour.Sites (n*(n+2))) : ℝ :=
  ε*(peak R c (XYIteration.squareLabel n i)-peak R d (XYIteration.squareLabel n i))/(2*Real.pi)

theorem probeRadians {n : ℕ} (R ε : ℝ) (c d x y : Square n) :
    XYContour.radians (probeTurns R ε c d) ((XYIteration.squareLabel n).symm x)
      ((XYIteration.squareLabel n).symm y) = ε*((peak R c x-peak R d x)-(peak R c y-peak R d y)) := by
  simp only [XYContour.radians, probeTurns, Equiv.apply_symm_apply]
  field_simp [Real.pi_ne_zero]
  ring

theorem probeDrop {n : ℕ} {R : ℝ} (ε : ℝ) (c d : Square n) (hR : 1 ≤ R) (hcd : R ≤ length c d) :
    XYContour.radians (probeTurns R ε c d) ((XYIteration.squareLabel n).symm c)
      ((XYIteration.squareLabel n).symm d) = ε*(2*Real.log (H R)) := by
  rw [probeRadians, peak_drop hR c d hcd]

theorem contourMoment {n : ℕ} (R ε : ℝ) (c d z : Square n) {h : ℝ} (hR : 1 ≤ R) (hh : 1 ≤ h)
    (hz : length 0 z ≤ h) (hε : 0 ≤ ε) (hε' : ε ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    ∑ x : Square n, (XYContour.twistCost (XYIteration.squareEnds n) (probeTurns R ε c d) (x,x+z))^m ≤
      (ε^2)^m*(2*((1000*nearFactor m+100*2^m)*(min h R)^2/(H (min h R))^(2*m))) := by
  calc
    _ ≤ ∑ x : Square n, (ε^2)^m*(pairCost R c d x (x+z))^m := by
      apply sum_le_sum
      intro x _
      rw [← mul_pow]
      apply pow_le_pow_left (XYContour.twistCost_nonneg ..)
      simp only [XYContour.twistCost, XYIteration.squareEnds, probeRadians, pairCost]
      exact XYMarginal.costScale hε hε' _
    _ = (ε^2)^m*∑ x : Square n, (pairCost R c d x (x+z))^m := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (twoPeakMoment R c d z hR hh hz hm) (by positivity)

#print axioms probeDrop
#print axioms fullFirstMoment
#print axioms contourMoment

end XYMarginalLattice
