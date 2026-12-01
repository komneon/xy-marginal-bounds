import XYContour
import Mathlib.MeasureTheory.Integral.Periodic

/-! Cancellation of individual Ginibre expansion coefficients by reflecting
one group of continuous spins about a separating vertex. Angles are in turns. -/

noncomputable section
open MeasureTheory Set Function
open scoped BigOperators
namespace XYConnectivity
open XYContour XYResponse

private lemma unitReflect (F : ℝ → ℝ) (hf : Periodic F 1) (a : ℝ) :
    (∫ t, F (a-t) ∂unitInterval) = ∫ t, F t ∂unitInterval := by
  have h (u : ℝ → ℝ) : (∫ t, u t ∂unitInterval) = ∫ t in (0 : ℝ)..1, u t := by
    rw [XYResponse.unitInterval, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [h, h, intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using hf.intervalIntegral_add_eq (a-1) 0

variable {n : ℕ}
local notation "S" => Sites n

def reflectAt (p : S) (A : Finset S) (θ : S → ℝ) (k : S) : ℝ :=
  if k ∈ A then 2 * θ p - θ k else θ k

private lemma continuous_reflectAt (p : S) (A : Finset S) : Continuous (reflectAt p A) := by
  apply continuous_pi
  intro k
  by_cases hk : k ∈ A <;> simp only [reflectAt, hk, if_true, if_false] <;> fun_prop

/-- Conditional on the anchor, reflection of any collection of sites
preserves integrals of continuous, coordinate-periodic functions. -/
theorem integral_reflectAt (F : (S → ℝ) → ℝ) (hF : Continuous F)
    (hper : ∀ (i : S) (θ : S → ℝ), F (update θ i (θ i + 1)) = F θ)
    (p : S) (A : Finset S) (hp : p ∉ A) :
    (∫ θ, F (reflectAt p A θ) ∂angleMeasure S) = ∫ θ, F θ ∂angleMeasure S := by
  induction A using Finset.induction_on with
  | empty =>
    have hempty (θ : S → ℝ) : reflectAt p ∅ θ = θ := by funext k; simp [reflectAt]
    simp only [hempty]
  | @insert i A hi ih =>
    have hpi : p ≠ i := fun heq => hp (Finset.mem_insert.mpr (Or.inl heq))
    have hpA : p ∉ A := fun h => hp (Finset.mem_insert_of_mem h)
    apply Eq.trans _ (ih hpA)
    rw [integrateAngle i (fun θ => F (reflectAt p (insert i A) θ))
      (continuous_integrable_angles (hF.comp (continuous_reflectAt p (insert i A)))),
      integrateAngle i (fun θ => F (reflectAt p A θ)) (continuous_integrable_angles
        (hF.comp (continuous_reflectAt p A)))]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    let θ₀ := i.insertNth (α := fun _ => ℝ) 0 y
    let w := reflectAt p A θ₀
    have hins (t : ℝ) : i.insertNth t y = update θ₀ i t := by
      apply funext
      rw [Fin.forall_iff_succAbove i]
      exact ⟨by simp, fun j => by simp [θ₀, Fin.succAbove_ne]⟩
    have hA (t : ℝ) : reflectAt p A (i.insertNth t y) = update w i t := by
      rw [hins]
      funext j
      by_cases hj : j = i
      · subst j; simp [reflectAt, hi]
      · simp [reflectAt, w, hj, hpi]
    have hAi (t : ℝ) :
        reflectAt p (insert i A) (i.insertNth t y) = update w i (2*θ₀ p-t) := by
      rw [hins]
      funext j
      by_cases hj : j = i
      · subst j; simp [reflectAt, hpi]
      · simp [reflectAt, w, hj, hpi]
    let U := fun t => F (update w i t)
    have hU : Periodic U 1 := by
      intro t
      simpa [U] using hper i (update w i t)
    simp_rw [hAi, hA]
    exact unitReflect U hU (2*θ₀ p)

private def sinTurn (x : ℝ) := Real.sin (2 * Real.pi * x)
private def cosTurn (x : ℝ) := Real.cos (2 * Real.pi * x)

private lemma cosTurn_neg (x : ℝ) : cosTurn (-x) = cosTurn x := by
  simp only [cosTurn, mul_neg, Real.cos_neg]

private lemma sinTurn_neg (x : ℝ) : sinTurn (-x) = -sinTurn x := by
  simp only [sinTurn, mul_neg, Real.sin_neg]

lemma edgePeriodic {F : ℝ → ℝ} (hp : Periodic F 1)
    (i : S) (θ : S → ℝ) (u v : S) :
    F (update θ i (θ i+1) u - update θ i (θ i+1) v) = F (θ u - θ v) := by
  by_cases hu : u = i
  · subst u
    by_cases hv : v = i
    · subst v; simp
    · simpa only [update_same, update_noteq hv, add_sub_right_comm] using hp (θ i-θ v)
  · by_cases hv : v = i
    · subst v
      simpa only [update_noteq hu, update_same, sub_add_eq_sub_sub] using hp.sub_eq (θ u-θ i)
    · simp only [update_noteq hu, update_noteq hv]

variable {E : Type*} [Fintype E]

/-- Single-replica Haar integral whose square occurs in the positive
Taylor expansion of the connected bond correlation. -/
def coefficient (ends : E → S × S) (m : E → ℕ) (e f : S × S) : ℝ :=
  ∫ θ : S → ℝ, sinTurn (θ e.1-θ e.2) * sinTurn (θ f.1-θ f.2) *
    ∏ j, cosTurn (θ (ends j).1-θ (ends j).2)^(m j) ∂angleMeasure S

def inside (p : S) (A : Finset S) (b : S × S) : Prop :=
  (b.1 ∈ A ∨ b.1 = p) ∧ (b.2 ∈ A ∨ b.2 = p)

def outside (A : Finset S) (b : S × S) : Prop := b.1 ∉ A ∧ b.2 ∉ A

/-- Every occupied edge lies inside A together with p or outside A.
The two marked bonds lie on the specified sides. Their coefficient is zero
for any powers, angles, graph, and torus size. -/
theorem coefficient_zero_of_separator (ends : E → S × S) (m : E → ℕ)
    (e f : S × S) (p : S) (A : Finset S) (hp : p ∉ A)
    (he : inside p A e) (hf : outside A f)
    (hsplit : ∀ j, m j ≠ 0 → inside p A (ends j) ∨ outside A (ends j)) :
    coefficient ends m e f = 0 := by
  let F := fun θ : S → ℝ => sinTurn (θ e.1-θ e.2) * sinTurn (θ f.1-θ f.2) *
    ∏ j, cosTurn (θ (ends j).1-θ (ends j).2)^(m j)
  have hF : Continuous F := by dsimp [F, sinTurn, cosTurn]; fun_prop
  have hsin : Periodic sinTurn 1 := fun x => by
    simp [sinTurn, mul_add]
  have hcos : Periodic cosTurn 1 := fun x => by
    simp [cosTurn, mul_add]
  have hper (i : S) (θ : S → ℝ) : F (update θ i (θ i+1)) = F θ := by
    dsimp only [F]
    simp only [edgePeriodic hsin, edgePeriodic hcos]
  have hodd (θ : S → ℝ) : F (reflectAt p A θ) = -F θ := by
    have hin (k : S) (hk : k ∈ A ∨ k = p) : reflectAt p A θ k = 2*θ p-θ k := by
      rcases hk with hk | rfl
      · simp [reflectAt,hk]
      · simp [reflectAt,hp]; ring
    have hneg (b : S × S) (hb : inside p A b) :
        reflectAt p A θ b.1-reflectAt p A θ b.2 = -(θ b.1-θ b.2) := by
      rw [hin _ hb.1, hin _ hb.2]; ring
    have hpos (b : S × S) (hb : outside A b) :
        reflectAt p A θ b.1-reflectAt p A θ b.2 = θ b.1-θ b.2 := by
      simp [reflectAt,hb.1,hb.2]
    have hprod : (∏ j, cosTurn (reflectAt p A θ (ends j).1-reflectAt p A θ (ends j).2)^(m j)) =
        ∏ j, cosTurn (θ (ends j).1-θ (ends j).2)^(m j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : m j = 0
      · simp [hj]
      · rcases hsplit j hj with h | h
        · rw [hneg _ h, cosTurn_neg]
        · rw [hpos _ h]
    dsimp only [F]
    rw [hprod,hneg _ he,hpos _ hf]
    simp only [sinTurn_neg, neg_mul]
  have h := integral_reflectAt F hF hper p A hp
  simp_rw [hodd] at h
  rw [integral_neg] at h
  change (∫ θ, F θ ∂angleMeasure S) = 0
  linarith only [h]

#print axioms integral_reflectAt
#print axioms coefficient_zero_of_separator
end XYConnectivity
