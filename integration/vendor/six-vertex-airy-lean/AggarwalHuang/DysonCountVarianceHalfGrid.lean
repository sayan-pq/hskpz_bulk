import AggarwalHuang.MonotoneHalfGridVariance
import AggarwalHuang.DysonCountMeanHalfGrid
import AggarwalHuang.ClosedDysonGeneralCountMean

/-!
# Actual Dyson variance at every threshold from half-quantiles

The finite counts are ordered pointwise. Half-integer quantiles of the
actual empirical free convolution, together with the two constant
endpoint counts, therefore suffice even when the limiting tail has a
plateau. The already proved count-mean estimate supplies the bias terms.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section

set_option maxHeartbeats 700000

theorem antitone_real_gueCountAbove {n : ℕ} (y : Fin n → ℝ) :
    Antitone (fun s => (gueCountAbove s y : ℝ)) := by
  intro s r hsr
  have h := dysonCountIn_mono_set (show Ioi r ⊆ Ioi s from fun _ h => hsr.trans_lt h) y
  simp only [dysonCountIn_Ioi] at h
  change (gueCountAbove r y:ℝ) ≤ (gueCountAbove s y:ℝ)
  exact_mod_cast h

theorem real_gueCountAbove_mem_Icc {n : ℕ} (s : ℝ) (y : Fin n → ℝ) :
    (gueCountAbove s y : ℝ) ∈ Icc 0 (n:ℝ) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  exact_mod_cast (show gueCountAbove s y ≤ n by simpa using gueCountAbove_le_card s y)

theorem dyson_empirical_tail_order_range {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    Antitone (fun s : ℝ => criticalCount m*ν.real (Ioi s)) ∧
      ∀ s : ℝ, criticalCount m*ν.real (Ioi s) ∈ Icc 0 ((m+1:ℕ):ℝ) := by
  intro μ hμ hτ ν
  let R := ∑ j, |x j|
  have hR (j : Fin (m+1)) : |x j| ≤ R :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
  have hSupport := ae_bound_dysonEmpiricalLaw hR
  letI : IsProbabilityMeasure ν := ⟨by
    change semicircleFreeConvolutionMeasure μ hμ hτ univ = 1
    rw [semicircleFreeConvolutionMeasure_univ μ hμ hτ hSupport]
    simp [μ]⟩
  constructor
  · intro s r hsr
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Ioi_subset_Ioi hsr))
      (criticalCount_pos m).le
  · intro s
    refine ⟨mul_nonneg (criticalCount_pos m).le ENNReal.toReal_nonneg,?_⟩
    have h := mul_le_mul_of_nonneg_left
      (measureReal_le_one (μ := ν) (s := Ioi s)) (criticalCount_pos m).le
    simpa only [mul_one,criticalCount,Nat.cast_add,Nat.cast_one] using h

/-- The actual half-quantile variances and mean biases control all
thresholds. This statement also permits repeated starting coordinates. -/
theorem closedDysonCountVariance_le_of_midquantile_control {m : ℕ}
    {t V E : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hV : 0 ≤ V) (hE : 0 ≤ E) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      closedDysonCountVariance t x q ≤ V ∧
        |closedDysonCountMean t x q-((i.val:ℝ)+1/2)| ≤ E) →
    ∀ s : ℝ, closedDysonCountVariance t x s ≤ 6*V+6*E^2+3 := by
  intro μ hμ hτ ν hGrid s
  let η := dysonMotionMeasure t x
  letI : IsProbabilityMeasure η := dysonMotionMeasure_isProbability ht x
  have hLp (r : ℝ) : MemLp (fun y : Fin (m+1) → ℝ => (gueCountAbove r y:ℝ)) 2 η := by
    simpa only [dysonCountIn_Ioi] using memLp_real_dysonCountIn η (measurableSet_Ioi (a := r))
  have hTail := dyson_empirical_tail_order_range x.val ht
  apply variance_le_of_antitone_halfGrid η (by omega : 0 < m+1)
    (fun r y => (gueCountAbove r y:ℝ)) (fun r => criticalCount m*ν.real (Ioi r))
    hLp antitone_real_gueCountAbove real_gueCountAbove_mem_Icc
    hTail.1 hTail.2 hV hE ?_ s
  intro i
  let q := upperTailQuantile (fun r => ν.real (Ici r)) (((i.val:ℝ)+1/2)/criticalCount m)
  refine ⟨q,?_,(hGrid i).1,(hGrid i).2⟩
  exact dyson_empirical_midquantile_tail_count x.val ht i

/-- The genuine general count-mean estimate leaves only half-quantile
variance estimates as an input to the uniform variance bound. -/
theorem closedDysonCountVariance_le_of_midquantile_variance_commonCap {m : ℕ}
    {t A P V : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i, |x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P)
    (hV : 0 ≤ V) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      closedDysonCountVariance t x q ≤ V) →
    ∀ s : ℝ, closedDysonCountVariance t x s ≤
      6*V+6*(24*(Real.log 768+6*Real.log (10*P))+313)^2+3 := by
  intro μ hμ hτ ν hVar
  let E := 24*(Real.log 768+6*Real.log (10*P))+313
  have hE : 0 ≤ E := by
    dsimp only [E]
    have hLog : 0 ≤ Real.log (10*P) := Real.log_nonneg (by linarith only [hP])
    have hLog768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
    positivity
  apply closedDysonCountVariance_le_of_midquantile_control ht x hV hE
  intro i
  refine ⟨hVar i,?_⟩
  have hMean := abs_closedDysonCountMean_error_le_commonCap ht x hA hX hP hN hT hInvT hAP
  have hQ := dyson_empirical_midquantile_tail_count x.val ht i
  dsimp only at hQ hMean ⊢
  have h := hMean (upperTailQuantile (fun s => ν.real (Ici s))
    (((i.val:ℝ)+1/2)/criticalCount m))
  rw [hQ] at h
  exact h

theorem closedDysonCountVariance_le_of_midquantile_variance_polynomial_sources {m : ℕ}
    {t D V : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i, |x.val i| ≤ (criticalCount m)^D)
    (hT : t ≤ (criticalCount m)^D) (hInvT : t⁻¹ ≤ (criticalCount m)^D)
    (hV : 0 ≤ V) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      closedDysonCountVariance t x q ≤ V) →
    ∀ s : ℝ, closedDysonCountVariance t x s ≤
      6*V+6*(4096*D*Real.log (criticalCount m))^2+3 := by
  intro μ hμ hτ ν hVar
  have hE : 0 ≤ 4096*D*Real.log (criticalCount m) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hN]))
  apply closedDysonCountVariance_le_of_midquantile_control ht x hV hE
  intro i
  refine ⟨hVar i,?_⟩
  have hMean := abs_closedDysonCountMean_error_le_polynomial_sources ht x hN hD hX hT hInvT
  have hQ := dyson_empirical_midquantile_tail_count x.val ht i
  dsimp only at hQ hMean ⊢
  have h := hMean (upperTailQuantile (fun s => ν.real (Ici s))
    (((i.val:ℝ)+1/2)/criticalCount m))
  rw [hQ] at h
  exact h

theorem deformedDysonCountVariance_le_of_midquantile_variance_commonCap {m : ℕ}
    {t A P V : ℝ} (ht : 0 < t) (x : strictChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i, |x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P)
    (hNlarge : 2 ≤ criticalCount m) (hV : 0 ≤ V) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      deformedDysonCountVariance t x.val q ≤ V) →
    ∀ s : ℝ, deformedDysonCountVariance t x.val s ≤
      6*V+6*(24*(Real.log 768+6*Real.log (10*P))+313)^2+3 := by
  intro μ hμ hτ ν hVar s
  let xC : closedChamber (m+1) := ⟨x.val,x.property.monotone⟩
  have hn : 2 ≤ m+1 := by
    have hReal : (2:ℝ) ≤ ((m+1:ℕ):ℝ) := by simpa [criticalCount] using hNlarge
    exact_mod_cast hReal
  have h := closedDysonCountVariance_le_of_midquantile_variance_commonCap
    ht xC hA hX hP hN hT hInvT hAP hV
  have hBound := h (by
    intro i
    simpa only [xC,closedDysonCountVariance_strict hn ht] using hVar i) s
  simpa only [xC,closedDysonCountVariance_strict hn ht] using hBound

theorem deformedDysonCountVariance_le_of_midquantile_variance_polynomial_sources {m : ℕ}
    {t D V : ℝ} (ht : 0 < t) (x : strictChamber (m+1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i, |x.val i| ≤ (criticalCount m)^D)
    (hT : t ≤ (criticalCount m)^D) (hInvT : t⁻¹ ≤ (criticalCount m)^D)
    (hV : 0 ≤ V) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s))
        (((i.val:ℝ)+1/2)/criticalCount m)
      deformedDysonCountVariance t x.val q ≤ V) →
    ∀ s : ℝ, deformedDysonCountVariance t x.val s ≤
      6*V+6*(4096*D*Real.log (criticalCount m))^2+3 := by
  intro μ hμ hτ ν hVar s
  let xC : closedChamber (m+1) := ⟨x.val,x.property.monotone⟩
  have hn : 2 ≤ m+1 := by
    have hReal : (2:ℝ) ≤ ((m+1:ℕ):ℝ) := by simpa [criticalCount] using hN
    exact_mod_cast hReal
  have h := closedDysonCountVariance_le_of_midquantile_variance_polynomial_sources
    ht xC hN hD hX hT hInvT hV
  have hBound := h (by
    intro i
    simpa only [xC,closedDysonCountVariance_strict hn ht] using hVar i) s
  simpa only [xC,closedDysonCountVariance_strict hn ht] using hBound

end
end AggarwalHuang
