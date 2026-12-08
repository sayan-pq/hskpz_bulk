import SixVertexJams.GeometricContinuationTight
import SixVertexJams.GeometricCriticalUpperTight

/-! # Recovering continuation lower quantiles from one-time bulk exit laws -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

def centeredBulkExitLaw (q : ℝ) (n : ℕ) (a : AxisEntrance n n) (hd : ENNReal.ofReal q * ENNReal.ofReal q < 1) :
    ProbabilityMeasure ℝ :=
  ⟨(geometricBulkLaw (n+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)).map
      (fun w => centeredExitBulk q w a),
    by letI := isProbabilityMeasure_geometricBulkLaw (n+1) (n+1) hd
       exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- The one-time bulk exit convergence in a form sufficient for the lower
quantiles. The actual limiting scalar law may depend on the time. -/
def HasOneTimeBulkExitLimit (q : ℝ) (hd : ENNReal.ofReal q * ENNReal.ofReal q < 1) : Prop :=
  ∀ (sizes : ℕ → ℕ) (exits : ∀ i, AxisEntrance (sizes i) (sizes i)) {t : ℝ},
    Tendsto sizes atTop atTop →
    Tendsto (fun i => exitTime q (sizes i) (exits i)) atTop (𝓝 t) →
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (fun i => centeredBulkExitLaw q (sizes i) (exits i) hd) atTop (𝓝 ν)

private def rightExitCode (n k : ℕ) : AxisEntrance n n :=
  Sum.inr ⟨min n k, Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem eventually_uniform_rightBulkExit_lower (q : ℝ)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1} (h : HasOneTimeBulkExitLimit q hd)
    {T : ℝ} (_hT : 0 ≤ T) {p : ℝ≥0∞} (hp : p < 1) :
    ∃ A ≥ 0, ∀ᶠ n in atTop, ∀ k : ℕ, |exitTime q n (rightExitCode n k)| ≤ T →
      p ≤ (centeredBulkExitLaw q n (rightExitCode n k) hd : Measure ℝ) (Ici (-A)) := by
  let F (n k : ℕ) := centeredBulkExitLaw q n (rightExitCode n k) hd
  let D (n : ℕ) := {k : ℕ | |exitTime q n (rightExitCode n k)| ≤ T}
  refine SixVertexJams.exists_eventually_uniform_lower_of_weak_subsequences F D ?_ hp
  intro Ns Ks hN hK
  have hRange : ∀ i, exitTime q (Ns i) (rightExitCode (Ns i) (Ks i)) ∈ Icc (-T) T :=
    fun i => abs_le.mp (hK i)
  obtain ⟨t, _, φ, hφ, hTime⟩ := isCompact_Icc.tendsto_subseq hRange
  let sizes (i : ℕ) := Ns (φ i)
  let exits (i : ℕ) : AxisEntrance (sizes i) (sizes i) := rightExitCode (Ns (φ i)) (Ks (φ i))
  obtain ⟨ν,hν⟩ := h sizes exits (hN.comp hφ.tendsto_atTop) hTime
  exact ⟨φ,ν,hφ.tendsto_atTop,hν⟩

private theorem interiorHeight_row_prefix {n m : ℕ} (hnm : n ≤ m)
    (w : Fin (m+1) → Fin (m+1) → ℕ) :
    interiorHeight (gridWeight (restrictGeometricBulk (Function.Embedding.refl (Fin (m+1)))
      (Fin.castLEEmb (Nat.succ_le_succ hnm)) w)) m n =
      interiorHeight (gridWeight w) m n := by
  apply interiorHeight_congr_on
  intro i hi j hj
  let a : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let b : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  change gridWeight (restrictGeometricBulk (Function.Embedding.refl (Fin (m+1)))
    (Fin.castLEEmb (Nat.succ_le_succ hnm)) w) a b =
      gridWeight w a (Fin.castLEEmb (Nat.succ_le_succ hnm) b)
  rw [gridWeight_apply, gridWeight_apply]
  rfl

/-- A rectangle with a bounded characteristic-scale aspect displacement
is a one-time exit of a square. The one-time square limit therefore
supplies every quantile needed for short continuations. -/
theorem exists_eventually_lowerContinuation_of_oneTimeBulkExitLimit
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1} (hWeak : HasOneTimeBulkExitLimit q hd)
    (L : ℕ → ℕ) {B : ℝ} (hB : 0 < B)
    (hWidth : ∀ᶠ n in atTop, (L n : ℝ) ≤ B * exitFluctuationUnit n ^ 2)
    {p : ℝ≥0∞} (hp : p < 1) :
    ∃ A ≥ 0, ∀ᶠ n in atTop, lowerContinuation q n (L n) (A * exitFluctuationUnit n) p := by
  let Υ := 2 * geometricHorizontalScale q
  let χ := geometricCubicScale q
  have hΥ : 0 < Υ := mul_pos (by norm_num) (geometricHorizontalScale_pos hq hq₁)
  have hχ : 0 < χ := geometricCubicScale_pos hq hq₁
  have hμ : 0 ≤ geometricMean q 0 := by
    rw [geometricMean_zero_eq_boundary]
    exact div_nonneg hq.le (sub_pos.mpr hq₁).le
  let T := (B+1)/Υ
  obtain ⟨A, hA, hCut⟩ :=
    eventually_uniform_rightBulkExit_lower q hWeak (T := T) (by positivity) hp
  let C := A * χ * (1+B) + geometricMean q 0
  refine ⟨C, by positivity, ?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hCut
  filter_upwards [eventually_ge_atTop N₀, hWidth] with n hn hLn
  intro k hk
  let m := n+k
  let a := rightExitCode m k
  let X := exitFluctuationUnit n
  let Y := exitFluctuationUnit m
  let d := ENNReal.ofReal q * ENNReal.ofReal q
  let μ₀ := geometricMean q 0
  have hNm : n ≤ m := by dsimp [m]; omega
  have hK : k ≤ m := Nat.le_add_left _ _
  have hAcode : a = Sum.inr ⟨k,Nat.lt_succ_of_le hK⟩ := by simp [a,rightExitCode,min_eq_right hK]
  have hX : 1 ≤ X := exitFluctuationUnit_one_le n
  have hY : 1 ≤ Y := exitFluctuationUnit_one_le m
  have hXY : X ≤ Y := by
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast Nat.succ_le_succ hNm
    · norm_num
  have hX2 : 1 ≤ X^2 := one_le_pow₀ hX
  have hKbound : (k:ℝ)+1 ≤ (B+1)*X^2 := by
    have hK1 := (show (k:ℝ) ≤ (L n:ℝ) by exact_mod_cast hk).trans hLn
    nlinarith only [hK1,hX2]
  have hHoriz : geometricEdgeHorizontal q (m+1) = Υ * Y^2 := by
    unfold geometricEdgeHorizontal
    dsimp only [Υ,Y,exitFluctuationUnit]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hTime : |exitTime q m a| ≤ T := by
    rw [hAcode]
    simp only [exitTime, Sum.elim_inr, hHoriz]
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < Υ*Y^2)).mpr
    have hYX : X^2 ≤ Y^2 := pow_le_pow_left₀ (zero_le_one.trans hX) hXY _
    have hAB := mul_le_mul_of_nonneg_left hYX (show 0 ≤ B+1 by positivity)
    exact hKbound.trans (hAB.trans_eq (by dsimp [T]; field_simp))
  have hQuantile := hN₀ m (hn.trans hNm) k hTime
  change p ≤ (geometricBulkLaw (m+1) (m+1) d).map (fun w => centeredExitBulk q w a) (Ici (-A)) at hQuantile
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ici] at hQuantile
  let R := restrictGeometricBulk (Function.Embedding.refl (Fin (m+1))) (Fin.castLEEmb (Nat.succ_le_succ hNm))
  have hMap := measurePreserving_restrictGeometricBulk (Function.Embedding.refl (Fin (m+1)))
    (Fin.castLEEmb (Nat.succ_le_succ hNm)) hd
  let E := {w : Fin (n+1) → Fin (m+1) → ℕ |
    -(C*X) ≤ (interiorHeight (gridWeight w) m n : ℝ) - ((m+1:ℝ)+(n+1:ℝ))*μ₀}
  have hSet : (fun w => centeredExitBulk q w a) ⁻¹' Ici (-A) ⊆ R ⁻¹' E := by
    intro w hw
    have hW : -A ≤ centeredExitBulk q w a := hw
    have hH : geometricEdgeVertical q (m+1) = χ*Y := by
      simp only [geometricEdgeVertical, χ, Y, exitFluctuationUnit, Nat.cast_add, Nat.cast_one]
    have hYbound : Y ≤ (1+B)*X := by
      have hK1 := (show (k:ℝ) ≤ (L n:ℝ) by exact_mod_cast hk).trans hLn
      have hXN : X^2 ≤ (n:ℝ)+1 := by
        rw [← exitFluctuationUnit_cube n]
        change X^2 ≤ X^3
        simpa only [pow_succ] using le_mul_of_one_le_right (sq_nonneg X) hX
      have hTot : (m:ℝ)+1 ≤ (1+B)*((n:ℝ)+1) := by
        have hm : (m:ℝ)=(n:ℝ)+k := by push_cast [m]; norm_cast
        nlinarith only [hK1, mul_le_mul_of_nonneg_left hXN hB.le, hm]
      have hCB : 0 ≤ 1+B := by positivity
      have hCB3 : 1+B ≤ (1+B)^3 := by
        rw [show (1+B)^3 = (1+B)*(1+B)^2 by ring]
        exact le_mul_of_one_le_right hCB (one_le_pow₀ (by linarith only [hB]) )
      have hPow : Y^3 ≤ ((1+B)*X)^3 := by
        rw [exitFluctuationUnit_cube m, mul_pow, exitFluctuationUnit_cube n]
        exact hTot.trans (mul_le_mul_of_nonneg_right hCB3 (by positivity))
      exact (pow_le_pow_iff_left₀ (zero_le_one.trans hY) (by positivity) (by decide : 3 ≠ 0)).mp hPow
    rw [hAcode, centeredExitBulk, exitBulkHeight, exitIndex, Sum.elim_inr, hH,
      ← geometricMean_zero_eq_boundary] at hW
    simp only [Sum.elim_inr] at hW
    have hS : m-k=n := by dsimp [m]; omega
    rw [hS] at hW
    have hW' := (le_div_iff₀ (mul_pos hχ (zero_lt_one.trans_le hY))).mp hW
    have hScale := mul_le_mul_of_nonneg_left hYbound (mul_nonneg hA hχ.le)
    have hμX := le_mul_of_one_le_right hμ hX
    change R w ∈ E
    change -(C*X) ≤ (interiorHeight (gridWeight (R w)) m n : ℝ) -
      ((m+1:ℝ)+(n+1:ℝ))*μ₀
    rw [interiorHeight_row_prefix hNm w]
    have hCenter : 2*(m+1:ℝ) - ((k+1:ℕ):ℝ) = (m+1:ℝ)+(n+1:ℝ)-1 := by
      dsimp [m]
      push_cast
      ring
    rw [hCenter] at hW'
    dsimp only [C,μ₀]
    nlinarith only [hW', hScale, hμX]
  have hBound := hQuantile.trans (measure_mono hSet)
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  rw [← Measure.map_apply hMap.measurable hE, hMap.map_eq] at hBound
  simpa only [E, m, X, μ₀, Nat.cast_add, Nat.cast_one] using hBound

end

end SixVertexJams.GeometricLPP
