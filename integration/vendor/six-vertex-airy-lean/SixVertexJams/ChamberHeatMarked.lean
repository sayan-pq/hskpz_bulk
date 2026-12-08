import SixVertexJams.ChamberHeatChain

/-!
# Convolving a heat chain with one observed interior time
-/

namespace SixVertexJams.Dyson

open Matrix Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

def heatChainObservationIndex (l r : ℕ) : Fin (r + 1 + l) := ⟨l, by omega⟩

/-- Marginalizing all except one observed position in an equally spaced
heat chain gives the product of the two determinants adjacent to it. -/
theorem lintegral_chamberHeatChain_observe {n : ℕ} {t : ℝ} (ht : 0 < t)
    (l r : ℕ) (x y : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : Fin (r + 1 + l) → Fin n → ℝ,
      chamberHeatChain t x y (r + 1 + l) z * g (z (heatChainObservationIndex l r))) =
      ∫⁻ w : Fin n → ℝ, chamberHeat ((l + 1 : ℕ) * t) x w *
        chamberHeat ((r + 1 : ℕ) * t) w y * g w := by
  induction l generalizing x with
  | zero =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin n → ℝ) 0
    let F (w : (Fin n → ℝ) × (Fin r → Fin n → ℝ)) :=
      chamberHeat t x w.1 * chamberHeatChain t w.1 y r w.2 * g w.1
    have hF : Measurable F := ((measurable_chamberHeat_comp measurable_const measurable_fst).mul
      (measurable_chamberHeatChain measurable_fst measurable_const measurable_snd)).mul
        (hg.comp measurable_fst)
    have hv : MeasurePreserving e volume
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin r → Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove _ _
    change (∫⁻ z, F (e z)) = _
    rw [← hv.lintegral_map_equiv F e, lintegral_prod _ hF.aemeasurable]
    have hInner (z : Fin n → ℝ) : (∫⁻ w : Fin r → Fin n → ℝ, F (z, w)) =
        chamberHeat t x z * chamberHeat ((r + 1 : ℕ) * t) z y * g z := by
      change (∫⁻ w, chamberHeat t x z * chamberHeatChain t z y r w * g z) = _
      have hM : Measurable (fun w => chamberHeatChain t z y r w) :=
        measurable_chamberHeatChain measurable_const measurable_const measurable_id
      have hRight :
          (∫⁻ w, chamberHeat t x z * chamberHeatChain t z y r w * g z) =
            (∫⁻ w, chamberHeat t x z * chamberHeatChain t z y r w) * g z :=
        lintegral_mul_const _ (measurable_const.mul hM)
      have hLeft :
          (∫⁻ w, chamberHeat t x z * chamberHeatChain t z y r w) =
            chamberHeat t x z * ∫⁻ w, chamberHeatChain t z y r w :=
        lintegral_const_mul _ hM
      rw [hRight, hLeft, lintegral_chamberHeatChain ht]
    simp only [hInner, Nat.zero_add, Nat.cast_one, one_mul]
  | succ l ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1 + l + 1) => Fin n → ℝ) 0
    let F (w : (Fin n → ℝ) × (Fin (r + 1 + l) → Fin n → ℝ)) :=
      chamberHeat t x w.1 *
        (chamberHeatChain t w.1 y (r + 1 + l) w.2 * g (w.2 (heatChainObservationIndex l r)))
    have hF : Measurable F := (measurable_chamberHeat_comp measurable_const measurable_fst).mul
      ((measurable_chamberHeatChain measurable_fst measurable_const measurable_snd).mul
        (hg.comp ((measurable_pi_apply _).comp measurable_snd)))
    have hv : MeasurePreserving e volume
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (r + 1 + l) → Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove _ _
    have he : (fun z : Fin (r + 1 + (l + 1)) → Fin n → ℝ =>
        chamberHeatChain t x y (r + 1 + (l + 1)) z * g (z (heatChainObservationIndex (l + 1) r))) =
        fun z => F (e z) := by
      funext z
      have hI : heatChainObservationIndex (l + 1) r = (heatChainObservationIndex l r).succ := Fin.ext rfl
      simp only [F, e, hI, chamberHeatChain, mul_assoc]
      rfl
    rw [he, ← hv.lintegral_map_equiv F e, lintegral_prod _ hF.aemeasurable]
    let q := ((l + 1 : ℕ) : ℝ) * t
    let s := ((r + 1 : ℕ) : ℝ) * t
    let T (z w : Fin n → ℝ) :=
      chamberHeat t x z * (chamberHeat q z w * chamberHeat s w y * g w)
    have hT : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => T p.1 p.2) :=
      (measurable_chamberHeat_comp measurable_const measurable_fst).mul
        (((measurable_chamberHeat_comp measurable_fst measurable_snd).mul
          (measurable_chamberHeat_comp measurable_snd measurable_const)).mul (hg.comp measurable_snd))
    have hInner (z : Fin n → ℝ) : (∫⁻ w, F (z, w)) = ∫⁻ w, T z w := by
      change (∫⁻ w, chamberHeat t x z * (chamberHeatChain t z y _ w * g (w (heatChainObservationIndex l r)))) = _
      have hM : Measurable (fun w => chamberHeatChain t z y (r + 1 + l) w * g (w (heatChainObservationIndex l r))) :=
        (measurable_chamberHeatChain measurable_const measurable_const measurable_id).mul
          (hg.comp (measurable_pi_apply _))
      have hN : Measurable (fun w => chamberHeat q z w * chamberHeat s w y * g w) :=
        ((measurable_chamberHeat_comp measurable_const measurable_id).mul
          (measurable_chamberHeat_comp measurable_id measurable_const)).mul hg
      rw [lintegral_const_mul _ hM, ih]
      unfold T
      rw [lintegral_const_mul _ hN]
    simp only [hInner]
    rw [lintegral_lintegral_swap hT.aemeasurable]
    have hCollapse (w : Fin n → ℝ) : (∫⁻ z, T z w) =
        chamberHeat (((l + 1 + 1 : ℕ) : ℝ) * t) x w * chamberHeat s w y * g w := by
      unfold T
      simp_rw [← mul_assoc]
      have hM : Measurable (fun z => chamberHeat t x z * chamberHeat q z w) :=
        (measurable_chamberHeat_comp measurable_const measurable_id).mul
          (measurable_chamberHeat_comp measurable_id measurable_const)
      have hRight :
          (∫⁻ z, chamberHeat t x z * chamberHeat q z w * chamberHeat s w y * g w) =
            (∫⁻ z, chamberHeat t x z * chamberHeat q z w * chamberHeat s w y) * g w :=
        lintegral_mul_const _ (hM.mul measurable_const)
      have hInner :
          (∫⁻ z, chamberHeat t x z * chamberHeat q z w * chamberHeat s w y) =
            (∫⁻ z, chamberHeat t x z * chamberHeat q z w) * chamberHeat s w y :=
        lintegral_mul_const _ hM
      rw [hRight, hInner, lintegral_chamberHeat_mul ht (by dsimp [q]; positivity)]
      congr 3
      unfold q
      push_cast
      ring
    simp only [hCollapse, s]

end

end SixVertexJams.Dyson
