module

public import HalfSpaceKPZ.Polymer.OConnellYorPitmanPair
public import HalfSpaceKPZ.Polymer.OConnellYorLineGauge

/-! # Finite paths through an adjacent geometric Pitman transform -/

noncomputable section

public section

open MeasureTheory Real Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

/-- A path partition only depends on the exponent coordinates on the lines it visits. -/
theorem oyPartition_eq_of_eqOn_exponents (β γ : ℝ) (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (s t : ℝ) (h : ∀ i, base ≤ i → i ≤ base+k → ∀ q, β*f i q = γ*g i q) :
    oyPartition β f base k s t = oyPartition γ g base k s t := by
  unfold oyPartition
  apply setIntegral_congr_fun (isOpen_oyJumpSimplex k s t).measurableSet
  intro w _
  dsimp only
  congr 1
  unfold lineEnsemblePathWeight
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let i := base+(k-j.val)
  have h₁ : base ≤ i := Nat.le_add_right _ _
  have h₂ : i ≤ base+k := Nat.add_le_add_left (Nat.sub_le _ _) _
  change β*(f i (oyPathTimes s t w j.succ)-f i (oyPathTimes s t w j.castSucc)) =
    γ*(g i (oyPathTimes s t w j.succ)-g i (oyPathTimes s t w j.castSucc))
  rw [mul_sub,mul_sub,h i h₁ h₂,h i h₁ h₂]

private theorem oyGeometricPitmanPair_apply_of_outside (β : ℝ) (f : ℕ → C(ℝ,ℝ))
    (p : ℕ) {a c : ℝ} (hac : a < c) {i : ℕ} (h₀ : i ≠ p) (h₁ : i ≠ p+1) (q : ℝ) :
    oyGeometricPitmanPair β f p hac i q = β*f i q := by
  simp [oyGeometricPitmanPair,h₀,h₁]

/-- The adjacent geometric transform preserves every path that traverses
both transformed lines, allowing any number of unchanged lines on either side. -/
theorem oyPartition_geometricPitmanPair_of_crossing (β : ℝ) (f : ℕ → C(ℝ,ℝ))
    (p base k : ℕ) {a c s t : ℝ} (hac : a < c) (hcs : c ≤ s) (hst : s ≤ t)
    (h₀ : base ≤ p) (h₁ : p+1 ≤ base+k) :
    oyPartition 1 (oyGeometricPitmanPair β f p hac) base k s t = oyPartition β f base k s t := by
  induction k generalizing base s t with
  | zero => omega
  | succ k ih =>
    let g := oyGeometricPitmanPair β f p hac
    change oyPartition 1 g base (k+1) s t = _
    by_cases hp : base = p
    · subst base
      cases k with
      | zero => exact oyPartition_one_geometricPitmanPair β f p hac hcs hst
      | succ k =>
        rw [oyPartition_succ,oyPartition_succ]
        apply setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo s t))
        intro v hv
        have hOut (q : ℝ) : g (p+(k+1+1)) q = β*f (p+(k+1+1)) q :=
          oyGeometricPitmanPair_apply_of_outside β f p hac (by omega) (by omega) q
        simp only [hOut,one_mul,← mul_sub]
        rw [show oyPartition 1 g p (k+1) v t = _ from ih p (hcs.trans hv.1.le) hv.2.le le_rfl (by omega)]
    · rw [oyPartition_succ_last,oyPartition_succ_last]
      apply setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo s t))
      intro v hv
      have hOut (q : ℝ) : g base q = β*f base q :=
        oyGeometricPitmanPair_apply_of_outside β f p hac hp (by omega) q
      simp only [hOut,one_mul,← mul_sub]
      rw [show oyPartition 1 g (base+1) k s v = _ from ih (base+1) hcs hv.1.le (by omega) (by omega)]

end HalfSpaceKPZ.Polymer
