module

public import HalfSpaceKPZ.Polymer.BrownianRectangleClockBrackets
public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageOrder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Characteristic cut comparisons with infinite rectangle clocks -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At a characteristic cut, the clock bounds for two neighboring
rectangle sources are enough to recover the middle increment. The only
stochastic clock inputs are a left-source early bound and a right-source
late bound. Neither an almost-sure rate nor stabilization is needed. -/
theorem tendstoInMeasure_airySheetLastPassageIncrement_of_neighbor_clock_tails
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℕ → C(ℝ,ℝ)) (A : Ω → C(ℝ × ℝ,ℝ)) (mA : Measurable A)
    {I : Type*} (s : I → ℝ) (a b : ℕ → I) (C₁ C₂ : I → Ω → ℕ → ℝ)
    {x y z : ℝ} (hx : 0 < x) (hyz : y ≤ z)
    (ha : Tendsto (s ∘ a) atTop (𝓝 x)) (hb : Tendsto (s ∘ b) atTop (𝓝 x))
    (hBounds : ∀ i : I, ∀ k : ℕ, ∀ᵐ ω ∂μ,
      let r₁ := C₁ i ω (k+1)
      let r₂ := C₂ i ω (k+1)
      let D := landscapeRowIncrement (A ω) (s i) y z
      r₁ ≤ y ∧ (lineEnsembleLastPassage (f ω) 0 k r₁ z-lineEnsembleLastPassage (f ω) 0 k r₁ y ≤ D) ∧
        (r₂ < y → D ≤ lineEnsembleLastPassage (f ω) 0 k r₂ z-lineEnsembleLastPassage (f ω) 0 k r₂ y))
    (hLeft : ∀ m, Tendsto (fun k : ℕ ↦ μ {ω |
      airySheetLastPassageStart x k < C₂ (a m) ω (k+1)}) atTop (𝓝 0))
    (hRight : ∀ m, Tendsto (fun k : ℕ ↦ μ {ω |
      C₁ (b m) ω (k+1) < airySheetLastPassageStart x k}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun k ω ↦ airySheetLastPassageIncrement (f ω) x y z k) atTop
      (fun ω ↦ landscapeRowIncrement (A ω) x y z) := by
  let H (a : ℝ) (ω : Ω) := landscapeRowIncrement (A ω) a y z
  have mH (a : ℝ) : Measurable (H a) :=
    ((ContinuousMap.measurable_eval (a,z)).comp mA).sub ((ContinuousMap.measurable_eval (a,y)).comp mA)
  have cH (ω : Ω) : Continuous (fun a ↦ H a ω) :=
    ((A ω).continuous.comp (continuous_id.prodMk continuous_const)).sub
      ((A ω).continuous.comp (continuous_id.prodMk continuous_const))
  have hMa : TendstoInMeasure μ (fun n ↦ H (s (a n))) atTop (H x) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (mH (s (a n))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (cH ω).continuousAt.tendsto.comp ha)
  have hMb : TendstoInMeasure μ (fun n ↦ H (s (b n))) atTop (H x) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (mH (s (b n))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (cH ω).continuousAt.tendsto.comp hb)
  rw [tendstoInMeasure_iff_norm] at hMa hMb ⊢
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  have hδ₄ : 0 < δ/2/2 := ENNReal.half_pos (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨m,hma,hmb⟩ := ((hMa ε hε).eventually_le_const hδ₄).and
    ((hMb ε hε).eventually_le_const hδ₄) |>.exists
  let r := airySheetLastPassageStart x
  let S (k : ℕ) (ω : Ω) := airySheetLastPassageIncrement (f ω) x y z k
  let P (k : ℕ) := {ω | r k < C₂ (a m) ω (k+1)}
  let Q (k : ℕ) := {ω | C₁ (b m) ω (k+1) < r k}
  let U := {ω | ε ≤ ‖H (s (a m)) ω-H x ω‖}
  let V := {ω | ε ≤ ‖H (s (b m)) ω-H x ω‖}
  have hL := (hLeft m).eventually_le_const hδ₄
  have hR := (hRight m).eventually_le_const hδ₄
  have hEvt : ∀ᶠ k : ℕ in atTop, μ {ω | ε ≤ ‖S k ω-H x ω‖} ≤ δ := by
    filter_upwards [(tendsto_airySheetLastPassageStart_atBot hx).eventually_lt_atBot y,hL,hR]
      with k hCut hkL hkR
    have hSub : ∀ᵐ ω ∂μ, ω ∈ {ω | ε ≤ ‖S k ω-H x ω‖} → (ω ∈ (P k ∪ Q k) ∪ (U ∪ V)) := by
      filter_upwards [hBounds (a m) k,hBounds (b m) k] with ω haω hbω hBad
      by_contra hSafe
      have h₁ : C₂ (a m) ω (k+1) ≤ r k := le_of_not_gt fun h ↦ hSafe (Or.inl (Or.inl h))
      have h₂ : r k ≤ C₁ (b m) ω (k+1) := le_of_not_gt fun h ↦ hSafe (Or.inl (Or.inr h))
      have h₃ : |H (s (a m)) ω-H x ω| < ε := by
        rw [← Real.norm_eq_abs]
        exact lt_of_not_ge fun h ↦ hSafe (Or.inr (Or.inl h))
      have h₄ : |H (s (b m)) ω-H x ω| < ε := by
        rw [← Real.norm_eq_abs]
        exact lt_of_not_ge fun h ↦ hSafe (Or.inr (Or.inr h))
      have ha' := haω.2.2 (h₁.trans_lt hCut)
      have hb' := hbω.2.1
      have hP := lineEnsembleLastPassage_add_le_ordered (f ω) 0 k h₁ hCut.le hyz
      have hQ := lineEnsembleLastPassage_add_le_ordered (f ω) 0 k h₂ hbω.1 hyz
      change H (s (a m)) ω ≤ _ at ha'
      change _ ≤ H (s (b m)) ω at hb'
      have hS₁ : H (s (a m)) ω ≤ S k ω := by unfold S airySheetLastPassageIncrement; linarith only [ha',hP]
      have hS₂ : S k ω ≤ H (s (b m)) ω := by unfold S airySheetLastPassageIncrement; linarith only [hb',hQ]
      have hN : |S k ω-H x ω| < ε := abs_lt.mpr
        ⟨(abs_lt.mp h₃).1.trans_le (sub_le_sub_right hS₁ _),(sub_le_sub_right hS₂ _).trans_lt (abs_lt.mp h₄).2⟩
      exact hN.not_ge (by simpa only [mem_ofPred_eq,Real.norm_eq_abs] using hBad)
    refine (measure_mono_ae hSub).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add hkL hkR))
        ((measure_union_le _ _).trans (add_le_add hma hmb))).trans_eq ?_))
    simp only [ENNReal.add_halves]
  exact eventually_atTop.mp hEvt

end HalfSpaceKPZ.Polymer
