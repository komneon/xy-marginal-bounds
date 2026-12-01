import XYMagnetization
import Mathlib.Algebra.GeomSum

/-! Summation of the long jumps on a periodic square. A stretch of
nearest-neighbour edges can have arbitrary length between recorded jumps. -/

noncomputable section
open Finset
open scoped BigOperators
namespace XYPathSum
open XYMagnetization

def radial (D r : ℝ) : ℝ := (D/(D+r))^3
def envelope {n : ℕ} (D : ℕ) (x y : Square n) := radial D (squareDistance x y)

private lemma rnonneg {D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) : 0 ≤ radial D r :=
  pow_nonneg (div_nonneg hD (add_nonneg hD hr)) _

private lemma rone {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) : radial D r ≤ 1 :=
  pow_le_one _ (div_nonneg hD.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))

private lemma rhalf {D t r : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (hr : 0 ≤ r) (h : r ≤ 2*t) :
    radial D t ≤ 8*radial D r := by
  have hh : D/(D+t) ≤ 2*(D/(D+r)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff (by linarith) (by linarith)).mpr
    nlinarith [sq_nonneg D, mul_nonneg hD.le (sub_nonneg.mpr h)]
  calc
    _ ≤ (2*(D/(D+r)))^3 := by unfold radial; gcongr
    _ = _ := by unfold radial; ring

private lemma rball {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hh : r ≤ D) : 1 ≤ 8*radial D r := by
  have h : 1/2 ≤ D/(D+r) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  calc
    (1 : ℝ) = 8*(1/2:ℝ)^3 := by norm_num
    _ ≤ _ := by unfold radial; gcongr

private lemma rfar {D a r : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) (hr : D ≤ r) (h : r ≤ 2*a) :
    radial 1 a ≤ (64 / D^2)*radial D r := by
  have hpos : 0 < D := by linarith
  have hh : D/(1+a) ≤ 4*(D/(D+r)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg hpos.le (show 0 ≤ 4*(1+a)-(D+r) by linarith)]
  have hf : D^3 * radial 1 a ≤ 64*radial D r := calc
    _ = (D/(1+a))^3 := by unfold radial; ring
    _ ≤ (4*(D/(D+r)))^3 := by gcongr
    _ = _ := by unfold radial; ring
  have h23 : D^2 ≤ D^3 := by nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hD)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hpos)]
  rw [mul_comm (radial 1 a) (D^2)]
  exact (mul_le_mul_of_nonneg_right h23 (rnonneg zero_le_one ha)).trans hf

private lemma shellPoint {D : ℕ} (hD : 0 < D) (j r : ℕ) (hr : 2^j*D < r) :
    radial D r ≤ (1/(2:ℝ)^j)^3 := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have h : (2:ℝ)^j*D ≤ r := by exact_mod_cast hr.le
  have hq : (D:ℝ)/(D+r) ≤ 1/(2:ℝ)^j := by
    apply (div_le_div_iff (by positivity) (by positivity)).mpr
    nlinarith
  unfold radial
  gcongr

/-- The numerical constant uses only the periodic square-ball count. -/
theorem rowBound {n D : ℕ} (hD : 0 < D) (x : Square n) :
    ∑ y, envelope D x y ≤ 441*(D:ℝ)^2 := by
  let b := fun j : ℕ => univ.filter (fun y : Square n => squareDistance x y ≤ 2^j*D)
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hcard (j) : ((b j).card:ℝ) ≤ 49*((2:ℝ)^j * D)^2 := by
    have hh : 1 ≤ 2^j*D := Nat.mul_pos (by positivity) hD
    have hc := squareBall_card n (2^j*D) x
    have hbase : 4*(2^j*D)+3 ≤ 7*(2^j*D) := by omega
    have hsq := Nat.pow_le_pow_left hbase 2
    have hcast : ((b j).card:ℝ) ≤ ((7:ℝ)*((2:ℝ)^j*D))^2 := by exact_mod_cast hc.trans hsq
    nlinarith only [hcast]
  have hs (j : ℕ) : ∑ y ∈ b j, envelope D x y ≤
      (441-392*(1/2:ℝ)^j)*(D:ℝ)^2 := by
    induction j with
    | zero =>
      have h := sum_le_sum (s := b 0) (fun y _ => rone hd (Nat.cast_nonneg (squareDistance x y)))
      have hc := hcard 0
      norm_num only [pow_zero,mul_one,show (441:ℝ)-392=49 by norm_num]
      exact h.trans (by simpa using hc)
    | succ j ih =>
      have sub : b j ⊆ b (j+1) := by
        intro y hy
        apply mem_filter.mpr ⟨mem_univ _,?_⟩
        have h := (mem_filter.mp hy).2
        change squareDistance x y ≤ 2^j*D at h
        exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
      let shell := b (j+1) \ b j
      have hnew : ∑ y ∈ shell, envelope D x y ≤ (shell.card:ℝ)*(1/(2:ℝ)^j)^3 := by
        calc
          _ ≤ ∑ _y ∈ shell, (1/(2:ℝ)^j)^3 := by
            apply sum_le_sum
            intro y hy
            have ho := (mem_sdiff.mp hy).2
            apply shellPoint hD
            exact lt_of_not_ge fun h => ho (mem_filter.mpr ⟨mem_univ _,h⟩)
          _ = _ := by simp
      have hnum : (shell.card:ℝ) ≤ 49*((2:ℝ)^(j+1)*D)^2 :=
        (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (hcard _)
      have hex : 49*((2:ℝ)^(j+1)*D)^2*(1/(2:ℝ)^j)^3 = 196*(D:ℝ)^2*(1/2:ℝ)^j := by
        rw [pow_succ,one_div_pow]
        field_simp
        ring
      have hrem := hnew.trans ((mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq hex)
      rw [← sum_sdiff sub]
      change (∑ y ∈ shell, envelope D x y)+(∑ y ∈ b j, envelope D x y) ≤ _
      rw [pow_succ]
      linarith only [ih,hrem]
  let j := univ.sup (squareDistance x)
  have hb : b j = univ := by
    apply eq_univ_of_forall
    intro y
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (Finset.le_sup (f := squareDistance x) (mem_univ y)).trans
      ((Nat.lt_two_pow j).le.trans (Nat.le_mul_of_pos_right _ hD))
  have h := hs j
  rw [hb] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ (1/2:ℝ)^j by positivity])
    (sq_nonneg _))

def conv {X : Type*} [Fintype X] (A B : X → X → ℝ) (x z : X) := ∑ y, A x y * B y z

private lemma env_nonneg {n : ℕ} (D : ℕ) (x z : Square n) : 0 ≤ envelope D x z :=
  rnonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma colBound {n D : ℕ} (hD : 0 < D) (z : Square n) :
    ∑ y, envelope D y z ≤ 441*(D:ℝ)^2 := by
  calc
    _ = ∑ y, envelope D z y := sum_congr rfl fun y _ => congrArg
      (fun v : ℕ => radial (D:ℝ) v) (squareDistance_symm y z)
    _ ≤ _ := rowBound hD _

theorem sameScale {n D : ℕ} (hD : 0 < D) (x z : Square n) :
    conv (envelope D) (envelope D) x z ≤ (16*441*(D:ℝ)^2)*envelope D x z := by
  let V := @envelope n D
  have hR := env_nonneg D x z
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have h (y) : V x y*V y z ≤ (8*V x z)*(V x y+V y z) := by
    have ht : (squareDistance x z : ℝ) ≤ (squareDistance x y : ℝ) + squareDistance y z := by
      exact_mod_cast squareDistance_triangle x y z
    by_cases hr : (squareDistance x z : ℝ) ≤ 2*(squareDistance x y : ℝ)
    · have hf : V x y ≤ 8*V x z := rhalf hd (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr
      exact (mul_le_mul_of_nonneg_right hf (env_nonneg ..)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (env_nonneg ..)) (by positivity))
    · have hf : V y z ≤ 8*V x z := rhalf hd (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith)
      rw [mul_comm (V x y) (V y z)]
      exact (mul_le_mul_of_nonneg_right hf (env_nonneg ..)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (env_nonneg ..)) (by positivity))
  have hsum := sum_le_sum (s := univ) fun y _ => h y
  rw [← mul_sum,sum_add_distrib] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add (rowBound hD x) (colBound hD z))
    (by positivity : 0 ≤ 8*V x z)).trans_eq (by dsimp only [V]; ring))

theorem mixedScale {n D : ℕ} (hD : 0 < D) (x z : Square n) :
    conv (envelope 1) (envelope D) x z ≤ (72*441)*envelope D x z := by
  let V := @envelope n D
  let v := @envelope n 1
  let R : ℝ := squareDistance x z
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hVR : 0 ≤ V x z := env_nonneg ..
  have hdpos : (0:ℝ) < D := by linarith
  have hrow : ∑ y, v x y ≤ 441 := by simpa [v] using rowBound (by decide : 0 < 1) x
  by_cases hr : R ≤ D
  · have hball : 1 ≤ 8*V x z := rball hdpos hR hr
    have hp (y) : v x y*V y z ≤ v x y := mul_le_of_le_one_right (env_nonneg ..)
      (rone hdpos (Nat.cast_nonneg _))
    exact ((sum_le_sum (s := univ) fun y _ => hp y).trans hrow).trans (by linarith)
  · have hpt (y) : v x y*V y z ≤ (8*V x z)*v x y + ((64/(D:ℝ)^2)*V x z)*V y z := by
      have ht : R ≤ (squareDistance x y : ℝ) + squareDistance y z := by
        dsimp only [R]; exact_mod_cast squareDistance_triangle x y z
      by_cases hfar : R ≤ 2*(squareDistance y z : ℝ)
      · have hhalf : V y z ≤ 8*V x z := rhalf hdpos (Nat.cast_nonneg _) hR hfar
        rw [mul_comm (v x y) (V y z)]
        apply (mul_le_mul_of_nonneg_right hhalf (env_nonneg ..)).trans
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) hVR) (env_nonneg ..))
      · have hv : v x y ≤ (64/(D:ℝ)^2)*V x z := by
          simpa only [v,V,envelope,Nat.cast_one,R] using
            rfar hd (Nat.cast_nonneg (squareDistance x y)) (le_of_not_ge hr) (by linarith)
        apply (mul_le_mul_of_nonneg_right hv (env_nonneg ..)).trans
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hVR) (env_nonneg ..))
    have hsum := sum_le_sum (s := univ) fun y _ => hpt y
    simp only [sum_add_distrib,← mul_sum] at hsum
    apply hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 8*V x z))
      (mul_le_mul_of_nonneg_left (colBound hD z) (mul_nonneg (by positivity) hVR))).trans_eq ?_)
    dsimp only [V]; field_simp; ring

def pad {n : ℕ} (D : ℕ) (x y : Square n) : ℝ := if squareDistance x y ≤ D then 1 else 0

private lemma pad_le {n D : ℕ} (hD : 0 < D) (x y : Square n) : pad D x y ≤ 8*envelope D x y := by
  unfold pad
  split_ifs with h
  · exact rball (by exact_mod_cast hD) (Nat.cast_nonneg _) (by exact_mod_cast h)
  · exact mul_nonneg (by norm_num) (env_nonneg ..)

def jumpLayer {n : ℕ} (D : ℕ) (T : Square n → Square n → ℝ) : ℕ → Square n → Square n → ℝ
  | 0 => pad D
  | k+1 => conv (pad D) (conv T (jumpLayer D T k))

private lemma conv_nonneg {X : Type*} [Fintype X] {A B : X → X → ℝ}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z) (x z : X) : 0 ≤ conv A B x z :=
  sum_nonneg fun y _ => mul_nonneg (ha x y) (hb y z)

private lemma conv_majorant {X : Type*} [Fintype X] {A B U V : X → X → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hu : ∀ x z, 0 ≤ U x z) (hb : ∀ x z, 0 ≤ B x z)
    (hA : ∀ x z, A x z ≤ a*U x z) (hB : ∀ x z, B x z ≤ b*V x z) (x z : X) :
    conv A B x z ≤ (a*b)*conv U V x z := by
  unfold conv
  rw [mul_sum]
  exact sum_le_sum fun y _ => (mul_le_mul (hA x y) (hB y z) (hb y z)
    (mul_nonneg ha (hu x y))).trans_eq (by ring)

def stepConstant : ℝ := 256*(72*441)*(16*441)

/-- The endpoints of every intervening nearest-neighbour segment lie within
D. T is the actual nonuniform long-jump matrix or any pointwise majorant. -/
theorem jumpLayerBound {n D : ℕ} (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u)
    (T : Square n → Square n → ℝ) (hT : ∀ x z, 0 ≤ T x z)
    (hbound : ∀ x z, T x z ≤ (32*u)*envelope 1 x z) (k : ℕ) (x z : Square n) :
    jumpLayer D T k x z ≤ (8*(stepConstant*u*(D:ℝ)^2)^k)*envelope D x z := by
  let q := stepConstant*u*(D:ℝ)^2
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num [stepConstant]) hu) (sq_nonneg _)
  have hpad (y w : Square n) : 0 ≤ pad D y w := by unfold pad; split <;> norm_num
  have hnonneg (l : ℕ) : ∀ y w, 0 ≤ jumpLayer D T l y w := by
    induction l with
    | zero => exact hpad
    | succ l ih => exact conv_nonneg hpad (conv_nonneg hT ih)
  induction k generalizing x z with
  | zero => simpa [jumpLayer] using pad_le hD x z
  | succ k ih =>
    let b := (32*u)*(8*q^k)*(72*441)
    have hinner (y w) : conv T (jumpLayer D T k) y w ≤ b*envelope D y w := by
      apply (conv_majorant (by positivity : 0 ≤ 32*u) (env_nonneg _) (hnonneg k) hbound ih y w).trans
      calc
        _ ≤ ((32*u)*(8*q^k))*((72*441)*envelope D y w) :=
          mul_le_mul_of_nonneg_left (mixedScale hD y w) (by positivity)
        _ = _ := by dsimp only [b]; ring
    apply (conv_majorant (by norm_num : (0:ℝ) ≤ 8) (env_nonneg _) (conv_nonneg hT (hnonneg k))
      (pad_le hD) hinner x z).trans
    have hb : 0 ≤ 8*b := by dsimp only [b]; positivity
    apply (mul_le_mul_of_nonneg_left (sameScale hD x z) hb).trans_eq
    change _ = 8*q^(k+1)*_
    rw [pow_succ]; dsimp only [b,q,stepConstant]; ring

theorem jumpSumBound {n D : ℕ} (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u)
    (T : Square n → Square n → ℝ) (hT : ∀ x z, 0 ≤ T x z)
    (hbound : ∀ x z, T x z ≤ (32*u)*envelope 1 x z)
    (hsmall : stepConstant*u*(D:ℝ)^2 ≤ 1/2) (N : ℕ) (x z : Square n) :
    ∑ k ∈ range N, jumpLayer D T k x z ≤ 16*envelope D x z := by
  let q := stepConstant*u*(D:ℝ)^2
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num [stepConstant]) hu) (sq_nonneg _)
  have hp (k : ℕ) : q^k ≤ (1/2:ℝ)^k := by gcongr
  have hgeom : ∑ k ∈ range N, (1/2:ℝ)^k ≤ 2 := by
    have h := geom_sum_mul_neg (x := (1/2:ℝ)) N
    nlinarith only [h,show 0 ≤ (1/2:ℝ)^N by positivity]
  have hsum := sum_le_sum (s := range N) fun k _ => jumpLayerBound hD hu T hT hbound k x z
  simp only [← sum_mul,← mul_sum] at hsum
  apply hsum.trans
  have hle := (sum_le_sum (s := range N) fun k _ => hp k).trans hgeom
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 8))
    (env_nonneg D x z)).trans_eq (by norm_num)

#print axioms rowBound
#print axioms mixedScale
#print axioms jumpSumBound

def padSize (D : ℕ) : ℝ := (2*(D:ℝ)+1)^2

theorem padRow {n : ℕ} (D : ℕ) (x : Square n) : ∑ y, pad D x y ≤ padSize D := by
  classical
  have h := squareBall_card_sharp n D x
  rw [show (∑ y, pad D x y) = ((univ.filter (fun y => squareDistance x y ≤ D)).card:ℝ) by
    simp [pad,Finset.sum_boole]]
  dsimp only [padSize]
  exact_mod_cast h

private lemma convRow {X : Type*} [Fintype X] (A B : X → X → ℝ) {a b : ℝ}
    (hn : ∀ x y, 0 ≤ A x y) (hb : 0 ≤ b) (hA : ∀ x, ∑ y, A x y ≤ a)
    (hB : ∀ x, ∑ y, B x y ≤ b) (x : X) : ∑ y, conv A B x y ≤ a*b := by
  unfold conv
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left (hB z) (hn x z))).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hA x) hb

/-- The row estimate uses the total long-arc activity at each site.
It holds for every finite cutoff on the number of long jumps. -/
theorem jumpSumRow {n D : ℕ} (T : Square n → Square n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ x y, 0 ≤ T x y) (hrow : ∀ x, ∑ y, T x y ≤ t) (hsmall : padSize D*t < 1)
    (m : ℕ) (x : Square n) :
    ∑ k ∈ range m, ∑ y, jumpLayer D T k x y ≤ padSize D/(1-padSize D*t) := by
  let B := padSize D
  let ρ := B*t
  have hB : 0 ≤ B := sq_nonneg _
  have hρ : 0 ≤ ρ := mul_nonneg hB ht
  have hp (y z : Square n) : 0 ≤ pad D y z := by unfold pad; split <;> norm_num
  have h (k : ℕ) : ∀ y, ∑ z, jumpLayer D T k y z ≤ B*ρ^k := by
    induction k with
    | zero => simpa [jumpLayer,B] using padRow (n := n) D
    | succ k ih =>
      intro y
      exact (convRow _ _ hp (mul_nonneg ht (mul_nonneg hB (pow_nonneg hρ k))) (padRow D)
        (convRow _ _ hn (mul_nonneg hB (pow_nonneg hρ k)) hrow ih) y).trans_eq
        (by change B*(t*(B*ρ^k)) = B*ρ^(k+1); rw [pow_succ]; dsimp only [ρ]; ring)
  have hs := sum_le_sum (s := range m) fun k _ => h k x
  rw [← mul_sum] at hs
  apply hs.trans
  change B*(∑ k ∈ range m, ρ^k) ≤ B/(1-ρ)
  apply (le_div_iff₀ (by change 0 < 1-padSize D*t; linarith)).mpr
  rw [mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right hB (by linarith only [pow_nonneg hρ m])

#print axioms jumpSumRow

private lemma convRowEq {X : Type*} [Fintype X] (A B : X → X → ℝ) {a b : ℝ}
    (hA : ∀ x, ∑ y, A x y = a) (hB : ∀ x, ∑ y, B x y = b) (x : X) :
    ∑ y, conv A B x y = a*b := by
  unfold conv
  rw [sum_comm]
  simp_rw [← mul_sum,hB]
  rw [← sum_mul,hA]

/-- On a homogeneous torus the unrestricted walk sum has this exact
row mass. Increasing D can push its geometric ratio above one. -/
theorem jumpLayerRowExact {n D : ℕ} (T : Square n → Square n → ℝ) {b t : ℝ}
    (hp : ∀ x : Square n, ∑ y, pad D x y = b) (ht : ∀ x, ∑ y, T x y = t)
    (k : ℕ) : ∀ x, ∑ y, jumpLayer D T k x y = b*(b*t)^k := by
  induction k with
  | zero => simpa [jumpLayer] using hp
  | succ k ih =>
    intro x
    exact (convRowEq _ _ hp (convRowEq _ _ ht ih) x).trans
      (by rw [pow_succ]; ring)

#print axioms jumpLayerRowExact

end XYPathSum
