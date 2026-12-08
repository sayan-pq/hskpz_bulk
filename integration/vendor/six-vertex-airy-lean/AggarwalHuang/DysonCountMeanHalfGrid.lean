import AggarwalHuang.MonotoneHalfGrid
import AggarwalHuang.DysonMidquantileHeight
import AggarwalHuang.DeformedDysonCountScaling
import AggarwalHuang.DeformedDysonRegionMoments
import AggarwalHuang.DeformedDysonCountCovariance

/-!
# Actual count-mean control at every threshold from the mid-quantiles

Only the error at the actual half-integer free-convolution quantiles is
needed. Count/tail monotonicity and their exact ranges fill every gap,
with an additional error of at most one.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory
open SixVertexJams.Dyson
noncomputable section

set_option maxHeartbeats 700000

theorem deformedDysonCountMean_order_range {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) :
    Antitone (deformedDysonCountMean t x.val) ∧
      ∀ s,deformedDysonCountMean t x.val s ∈ Icc 0 (n:ℝ) := by
  let μ := dysonMotionMeasure t (⟨x.val,x.property.monotone⟩ : closedChamber n)
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hI (s : ℝ) : Integrable (fun y : Fin n → ℝ => (gueCountAbove s y:ℝ)) μ := by
    simpa only [dysonCountIn_Ioi] using
      (memLp_real_dysonCountIn μ (measurableSet_Ioi (a := s))).integrable (by norm_num)
  have hEq (s : ℝ) : deformedDysonCountMean t x.val s=(∫ y,(gueCountAbove s y:ℝ) ∂μ) :=
    (integral_gueCountAbove_eq_deformedDysonCountMean hn ht x s).symm
  constructor
  · intro s r hsr
    rw [hEq r,hEq s]
    apply integral_mono (hI r) (hI s)
    intro y
    change (gueCountAbove r y:ℝ) ≤ (gueCountAbove s y:ℝ)
    exact_mod_cast (show gueCountAbove r y ≤ gueCountAbove s y by
      unfold gueCountAbove
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : r < y i
      · simp [hi,hsr.trans_lt hi]
      · rw [if_neg hi];exact Nat.zero_le _)
  · intro s
    rw [hEq s]
    constructor
    · exact integral_nonneg (fun _ => Nat.cast_nonneg _)
    · have h := integral_mono (hI s) (integrable_const (n:ℝ)) (fun y =>
        show (gueCountAbove s y:ℝ) ≤ (n:ℝ) by
          exact_mod_cast (show gueCountAbove s y ≤ n by simpa using gueCountAbove_le_card s y))
      simpa using h

theorem dyson_empirical_midquantile_tail_count {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    criticalCount m*ν.real (Ioi q)=(i.val:ℝ)+1/2 := by
  intro μ hμ hτ ν q
  let R := ∑ j,|x j|
  have hR (j : Fin (m+1)) : |x j| ≤ R :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
  have hSupport := ae_bound_dysonEmpiricalLaw hR
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSupport
  letI : NullSingletonClass ν := noAtoms_semicircleFreeConvolutionMeasure μ hμ hτ
  have hN := criticalCount_pos m
  have hLevel : ((i.val:ℝ)+1/2)/criticalCount m < μ.real univ := by
    rw [show μ.real univ=1 by simp [μ]]
    apply (div_lt_one hN).mpr
    have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    dsimp only [criticalCount]
    linarith only [hi]
  have hTail := semicircleFreeConvolutionMeasure_quantile_tail μ hμ hτ hSupport
    (div_pos (by positivity : 0 < (i.val:ℝ)+1/2) hN) hLevel
  change ν.real (Ici q)=((i.val:ℝ)+1/2)/criticalCount m at hTail
  have hTail' : ν.real (Ioi q)=((i.val:ℝ)+1/2)/criticalCount m := by
    rw [←hTail]
    change (ν (Ioi q)).toReal=(ν (Ici q)).toReal
    rw [measure_congr (Ioi_ae_eq_Ici (μ := ν) (a := q))]
  rw [hTail',mul_div_cancel₀ _ hN.ne']

theorem deformedDysonCountMean_error_le_of_midquantile_control {m : ℕ}
    {t : ℝ} (ht : 0 < t) (x : strictChamber (m+1)) {E : ℝ} (hE : 0 ≤ E) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    (∀ i : Fin (m+1),
      let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
      |deformedDysonCountMean t x.val q-((i.val:ℝ)+1/2)| ≤ E) →
    ∀ s : ℝ,|deformedDysonCountMean t x.val s-criticalCount m*ν.real (Ioi s)| ≤ E+1 := by
  intro μ hμ hτ ν hControl
  let R := ∑ j,|x.val j|
  have hR (j : Fin (m+1)) : |x.val j| ≤ R :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x.val k)) (Finset.mem_univ j)
  have hSupport := ae_bound_dysonEmpiricalLaw hR
  letI : IsProbabilityMeasure ν := ⟨by
    change semicircleFreeConvolutionMeasure μ hμ hτ univ=1
    rw [semicircleFreeConvolutionMeasure_univ μ hμ hτ hSupport]
    simp [μ]⟩
  have hOrder := deformedDysonCountMean_order_range (by omega : 1 ≤ m+1) ht x
  have hTailOrder : Antitone (fun s : ℝ => criticalCount m*ν.real (Ioi s)) := by
    intro s r hsr
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Ioi_subset_Ioi hsr)) (criticalCount_pos m).le
  have hTailRange (s : ℝ) : criticalCount m*ν.real (Ioi s) ∈ Icc 0 ((m+1:ℕ):ℝ) := by
    constructor
    · exact mul_nonneg (criticalCount_pos m).le ENNReal.toReal_nonneg
    · have h := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := ν) (s := Ioi s)) (criticalCount_pos m).le
      simpa only [mul_one,criticalCount,Nat.cast_add,Nat.cast_one] using h
  apply abs_sub_le_of_monotone_halfGrid hOrder.1 hTailOrder hOrder.2 hTailRange hE
  intro i
  let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
  have hQ := dyson_empirical_midquantile_tail_count x.val ht i
  change criticalCount m*ν.real (Ioi q)=(i.val:ℝ)+1/2 at hQ
  refine ⟨q,hQ,?_⟩
  rw [hQ]
  exact hControl i

end
end AggarwalHuang
