module

public import HalfSpaceKPZ.Probability.BrownianBridgeShrinkingOrder
public import HalfSpaceKPZ.Probability.ConditionalWindowProbe
import Mathlib.Probability.Independence.Basic

/-! # The bottom dip in an ordered bridge family -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

theorem brownianProduct_eval_preimage {ι : Type*} [Fintype ι] (i : ι)
    (A : Set C(ℝ≥0,ℝ)) (mA : MeasurableSet A) :
    (Measure.pi (fun _ : ι ↦ brownianPathLaw)) ((fun p ↦ p i) ⁻¹' A) = brownianPathLaw A := by
  classical
  rw [← Measure.map_apply (measurable_pi_apply i) mA, Measure.pi_map_eval]
  simp

private theorem cond_brownianProduct_eval_other {ι : Type*} [Fintype ι] {i j : ι}
    (hij : i ≠ j) (A B : Set C(ℝ≥0,ℝ)) (mA : MeasurableSet A) (mB : MeasurableSet B)
    (hB : brownianPathLaw B ≠ 0) :
    let P := Measure.pi (fun _ : ι ↦ brownianPathLaw)
    P[((fun p ↦ p i) ⁻¹' A) | ((fun p ↦ p j) ⁻¹' B)] = brownianPathLaw A := by
  let P := Measure.pi (fun _ : ι ↦ brownianPathLaw)
  have hInd : IndepFun (fun p : ι → C(ℝ≥0,ℝ) ↦ p j) (fun p ↦ p i) P :=
    (iIndepFun_pi (μ := fun _ : ι ↦ brownianPathLaw) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun hij.symm
  change P[((fun p ↦ p i) ⁻¹' A) | ((fun p ↦ p j) ⁻¹' B)] = _
  rw [cond_apply (mB.preimage (measurable_pi_apply j)), hInd.measure_inter_preimage_eq_mul _ _ mB mA,
    brownianProduct_eval_preimage j B mB, brownianProduct_eval_preimage i A mA, ← mul_assoc,
    ENNReal.inv_mul_cancel hB (measure_ne_top _ _), one_mul]

private theorem cond_brownianProduct_eval_same {ι : Type*} [Fintype ι] (i : ι)
    (A B : Set C(ℝ≥0,ℝ)) (mA : MeasurableSet A) (mB : MeasurableSet B) :
    let P := Measure.pi (fun _ : ι ↦ brownianPathLaw)
    P[((fun p ↦ p i) ⁻¹' A) | ((fun p ↦ p i) ⁻¹' B)] = brownianPathLaw[A | B] := by
  dsimp only
  rw [cond_apply (mB.preimage (measurable_pi_apply i)), cond_apply mB,
    ← preimage_inter, brownianProduct_eval_preimage i B mB,
    brownianProduct_eval_preimage i _ (mB.inter mA)]

/-- Independent free bridges have strictly ordered paths with probability
tending to one when their two endpoint vectors approach the same strict row. -/
theorem tendsto_brownianProduct_ordered_short {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n) (hSmall : Tendsto T atTop (𝓝 0))
    {x y : ℕ → Fin (m+1) → ℝ} {z : Fin (m+1) → ℝ} (hz : StrictAnti z)
    (hx : ∀ i, Tendsto (fun n ↦ x n i) atTop (𝓝 (z i)))
    (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (z i))) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw)
      (brownianReferenceDriversOrdered m σ (T n) (x n) (y n))) atTop (𝓝 1) := by
  apply tendsto_brownianReferenceDriversOrdered_one hz
  · intro i _ r hr
    exact (tendsto_measure_brownianBridgeDip_zero hT hSmall hσ (hx i) (hy i) hr).congr fun n ↦
      (brownianProduct_eval_preimage i _ (measurableSet_brownianBridgeDip ..)).symm
  · intro i r hr
    exact (tendsto_measure_brownianBridgeRise_zero hT hSmall hσ (hx i) (hy i) hr).congr fun n ↦
      (brownianProduct_eval_preimage i _ (measurableSet_brownianBridgeRise ..)).symm

/-- In a shrinking window with strictly ordered limiting endpoints, the
normalized bottom dip under the wall-conditioned ordered bridges detects
the limiting lower wall. Only the scalar upward-excursion estimate under
the rare downward dip is needed in addition to the free bridge estimates. -/
theorem tendsto_brownianOrderedNormalizedDip_of_condRise {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n) (hSmall : Tendsto T atTop (𝓝 0))
    {x y : ℕ → Fin (m+1) → ℝ} {z : Fin (m+1) → ℝ} (hz : StrictAnti z)
    (hx : ∀ i, Tendsto (fun n ↦ x n i) atTop (𝓝 (z i)))
    (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (z i)))
    {ℓ r : ℝ} (hGap : ℓ < z (Fin.last m)) (hr : r < z (Fin.last m)) (hne : ℓ ≠ r)
    {lower : ℕ → C(ℝ≥0,ℝ)}
    (hlower : ∀ q > ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, lower n u ≤ q)
    (hupper : ∀ q < ℓ, ∀ᶠ n in atTop, ∀ u ≤ T n, q ≤ lower n u)
    (hCondRise : ∀ q > z (Fin.last m), Tendsto
      (fun n ↦ brownianPathLaw[
        brownianBridgeRise σ (T n) (x n (Fin.last m)) (y n (Fin.last m)) q |
        brownianBridgeDip σ (T n) (x n (Fin.last m)) (y n (Fin.last m)) r]) atTop (𝓝 0)) :
    let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
    let O (n) := brownianReferenceDriversOrdered m σ (T n) (x n) (y n)
    let L (n) := (fun p : BrownianBridgeFamily (m+1) ↦ p (Fin.last m)) ⁻¹'
      (brownianBridgeCrossesLower σ (T n) (x n (Fin.last m)) (y n (Fin.last m)) (lower n))ᶜ
    let D (n) := (fun p : BrownianBridgeFamily (m+1) ↦ p (Fin.last m)) ⁻¹'
      brownianBridgeDip σ (T n) (x n (Fin.last m)) (y n (Fin.last m)) r
    Tendsto (fun n ↦ P[D n | O n ∩ L n] / P[D n | O n]) atTop (𝓝 (if ℓ < r then 1 else 0)) := by
  let P := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
  let k := Fin.last m
  let O (n) := brownianReferenceDriversOrdered m σ (T n) (x n) (y n)
  let C (n) := (brownianBridgeCrossesLower σ (T n) (x n k) (y n k) (lower n))ᶜ
  let B (n) := brownianBridgeDip σ (T n) (x n k) (y n k) r
  let L (n) := (fun p : BrownianBridgeFamily (m+1) ↦ p k) ⁻¹' C n
  let D (n) := (fun p : BrownianBridgeFamily (m+1) ↦ p k) ⁻¹' B n
  have mB (n) : MeasurableSet (B n) := measurableSet_brownianBridgeDip ..
  have mC (n) : MeasurableSet (C n) := (measurableSet_brownianBridgeCrossesLower ..).compl
  have hB (n) : brownianPathLaw (B n) ≠ 0 := by
    dsimp only [B]
    rw [measure_brownianBridgeDip_eq_probability hσ (hT n)]
    exact brownianBridgeDipProbability_ne_zero σ (T n) (x n k) (y n k) r
  have hD (n) : P (D n) ≠ 0 := by
    rw [show P (D n) = brownianPathLaw (B n) from brownianProduct_eval_preimage k _ (mB n)]
    exact hB n
  let _ (n : ℕ) : IsProbabilityMeasure P[|D n] := cond_isProbabilityMeasure (hD n)
  have hO : Tendsto (fun n ↦ P (O n)) atTop (𝓝 1) :=
    tendsto_brownianProduct_ordered_short hσ hT hSmall hz hx hy
  have hL : Tendsto (fun n ↦ P (L n)) atTop (𝓝 1) :=
    (tendsto_bridgeAvoidsLower_one hT hSmall hσ (hx k) (hy k) hGap hlower).congr fun n ↦
      (brownianProduct_eval_preimage k _ (mC n)).symm
  have hLD : Tendsto (fun n ↦ P[L n | D n]) atTop (𝓝 (if ℓ < r then 1 else 0)) :=
    (tendsto_bridgeAvoidsLower_cond_dip hT hSmall hσ (hx k) (hy k) hr hne hlower hupper).congr fun n ↦
      (cond_brownianProduct_eval_same k _ _ (mC n) (mB n)).symm
  have hOD : Tendsto (fun n ↦ P[O n | D n]) atTop (𝓝 1) := by
    apply tendsto_brownianReferenceDriversOrdered_one hz (fun n ↦ P[|D n])
    · intro i hi q hq
      exact (tendsto_measure_brownianBridgeDip_zero hT hSmall hσ (hx i) (hy i) hq).congr fun n ↦
        (cond_brownianProduct_eval_other hi.ne _ _ (measurableSet_brownianBridgeDip ..) (mB n) (hB n)).symm
    · intro i q hq
      by_cases hk : i = k
      · subst i
        exact (hCondRise q hq).congr fun n ↦ (cond_brownianProduct_eval_same k _ _
          (measurableSet_brownianBridgeRise ..) (mB n)).symm
      · exact (tendsto_measure_brownianBridgeRise_zero hT hSmall hσ (hx i) (hy i) hq).congr fun n ↦
          (cond_brownianProduct_eval_other hk _ _ (measurableSet_brownianBridgeRise ..) (mB n) (hB n)).symm
  exact tendsto_conditionedProbeRatio_of_ordering P O L D
    (fun n ↦ measurableSet_brownianReferenceDriversOrdered ..)
    (fun n ↦ (mC n).preimage (measurable_pi_apply k))
    (fun n ↦ (mB n).preimage (measurable_pi_apply k)) hD hO hL hOD hLD

end HalfSpaceKPZ
