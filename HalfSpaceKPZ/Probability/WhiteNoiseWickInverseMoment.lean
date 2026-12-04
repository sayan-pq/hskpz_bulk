module

public import HalfSpaceKPZ.Probability.GaussianWickInverseMoment
public import HalfSpaceKPZ.Probability.GaussianChaosMoment
public import HalfSpaceKPZ.Probability.WickBridgeAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Uniform inverse moments for white-noise Wick mixtures -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ

/-- The bound for a normalized Wick mixture in terms of the second moment
at the original noise strength and at noise strength `√2`. -/
@[expose] def wickInverseMomentBound (C D : ℝ) (q : ℕ) : ℝ≥0∞ :=
  let L := 2*√(8*C*D)
  ENNReal.ofReal ((2:ℝ)^q * Real.exp ((q:ℝ)*L) *
    (Real.exp ((((q:ℝ)*L)*(Real.pi/2))^2/2) / (1/(8*C))))

private theorem norm_sq_sum_whiteNoiseWickExpL2 {J : Type*} [Fintype J]
    (m : J → ℝ) (f : J → NoiseTests) :
    ‖∑ j, m j • whiteNoiseWickExpL2 (f j)‖^2 =
      ∑ i, ∑ j, m i * m j * Real.exp ⟪f i,f j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right, inner_whiteNoiseWickExpL2,
    real_inner_comm (f j) (f i), mul_left_comm, mul_assoc]

private theorem ae_eq_whiteNoiseIntegral_basisSum (U : Submodule ℝ NoiseTests)
    [FiniteDimensional ℝ U] (u : U) :
    let b := stdOrthonormalBasis ℝ U
    let X (ω : NoiseTests → ℝ) := ∑ i, whiteNoiseIntegral (b i).val ω • b i
    ⇑(whiteNoiseIntegral u.val) =ᵐ[whiteNoiseLaw] fun ω ↦ ⟪u,X ω⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ U
  let e (i : Fin (Module.finrank ℝ U)) := ⟪b i,u⟫_ℝ
  have he : ∑ i, e i • (b i).val = u.val := by
    have h := congrArg U.subtype (b.sum_repr' u)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, e] using h
  let L := whiteNoiseIntegral.toLinearMap
  have hL : whiteNoiseIntegral u.val = ∑ i, e i • whiteNoiseIntegral (b i).val := by
    change L u.val = ∑ i, e i • L (b i).val
    rw [← he, map_sum]
    simp only [map_smul]
  rw [hL]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ e i • whiteNoiseIntegral (b i).val),
    ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (e i) (whiteNoiseIntegral (b i).val)] with ω h₁ h₂
  change (∑ i, e i • whiteNoiseIntegral (b i).val) ω =
    ⟪u,∑ i, whiteNoiseIntegral (b i).val ω • b i⟫_ℝ
  rw [h₁, Finset.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₂ i, Pi.smul_apply, smul_eq_mul]
  have h := real_inner_smul_right u (b i) (whiteNoiseIntegral (b i).val ω)
  rw [h]
  change ⟪b i,u⟫_ℝ * _ = _
  rw [real_inner_comm (b i) u]
  exact mul_comm _ _

/-- A finite mixture of white-noise Wick weights can be treated as a Wick
partition in the finite-dimensional span of its deterministic tests. -/
theorem inversePowerMoment_sum_whiteNoiseWickExpL2_le {J : Type*} [Fintype J]
    (m : J → ℝ) (f : J → NoiseTests) (hm : ∀ j, 0 ≤ m j) (hm₁ : ∑ j, m j = 1)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (h₂ : ‖∑ j, m j • whiteNoiseWickExpL2 (f j)‖^2 ≤ C)
    (h₄ : ‖∑ j, m j • whiteNoiseWickExpL2 (√(2:ℝ) • f j)‖^2 ≤ D) (q : ℕ) :
    inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(∑ j, m j • whiteNoiseWickExpL2 (f j))) ≤
      wickInverseMomentBound C D q := by
  let U := Submodule.span ℝ (range f)
  let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (finite_range f)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let g (j : J) : U := ⟨f j, Submodule.subset_span (mem_range_self j)⟩
  let b := stdOrthonormalBasis ℝ U
  have hb : Orthonormal ℝ (fun i ↦ (b i).val) := b.orthonormal
  let V (v : Fin (Module.finrank ℝ U) → ℝ) : U := ∑ i, v i • b i
  have hV : Measurable V := (continuous_finsetSum _ (fun i _ ↦
    (continuous_apply i).smul continuous_const)).measurable
  have hG : HasLaw V (stdGaussian U) (gaussianVectorLaw (Module.finrank ℝ U)) :=
    ⟨hV.aemeasurable, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  let X (ω : NoiseTests → ℝ) : U := ∑ i, whiteNoiseIntegral (b i).val ω • b i
  have hX : HasLaw X (stdGaussian U) whiteNoiseLaw :=
    hG.comp (hasLaw_whiteNoiseIntegral_orthonormal _ hb)
  have hEq : ⇑(∑ j, m j • whiteNoiseWickExpL2 (f j)) =ᵐ[whiteNoiseLaw]
      fun ω ↦ finiteWickPartition m g (X ω) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ m j • whiteNoiseWickExpL2 (f j)),
      ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (m j) (whiteNoiseWickExpL2 (f j)),
      ae_all_iff.mpr fun j ↦ coeFn_whiteNoiseWickExpL2 (f j),
      ae_all_iff.mpr fun j ↦ ae_eq_whiteNoiseIntegral_basisSum U (g j)] with ω hs hmω hw hl
    rw [hs, Finset.sum_apply, finiteWickPartition]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hmω j, Pi.smul_apply, smul_eq_mul, hw j]
      change m j * Real.exp (whiteNoiseIntegral (g j).val ω - ‖(g j).val‖^2/2) = _
      rw [hl j]
      rfl
  have hg₂ : (∫ x, finiteWickPartition m g x ^ 2 ∂stdGaussian U) ≤ C := by
    rw [(integrable_and_integral_sq_finiteWickPartition m g).2]
    exact (norm_sq_sum_whiteNoiseWickExpL2 m f).symm.le.trans h₂
  have hg₄ : (∫ x, ‖finiteWickGradient m g x‖ ^ 2 ∂stdGaussian U) ≤ D := by
    refine (integral_sq_finiteWickGradient_le m g hm).trans ?_
    rw [(integrable_and_integral_sq_finiteWickPartition m (fun j ↦ √(2:ℝ) • g j)).2]
    exact (norm_sq_sum_whiteNoiseWickExpL2 m (fun j ↦ √(2:ℝ) • f j)).symm.le.trans h₄
  let T (y : ℝ) := (ENNReal.ofReal y)⁻¹ ^ (q:ℝ)
  have hT : Measurable T := (ENNReal.continuous_rpow_const (y := (q:ℝ))).measurable.comp
    (measurable_inv.comp ENNReal.continuous_ofReal.measurable)
  unfold inversePowerMoment
  change (∫⁻ ω, T ((∑ j, m j • whiteNoiseWickExpL2 (f j)) ω) ∂whiteNoiseLaw) ≤ _
  have hTm : AEMeasurable (fun x ↦ T (finiteWickPartition m g x)) (stdGaussian U) :=
    (hT.comp (continuous_finiteWickPartition m g).measurable).aemeasurable
  rw [lintegral_congr_ae (hEq.mono fun _ h ↦ congrArg T h), hX.lintegral_comp hTm]
  exact inversePowerMoment_finiteWickPartition_le m g hm hm₁ hC hD hg₂ hg₄ q

private theorem integral_comp_simpleFunc_eq_sum {S G D : Type*} [MeasurableSpace D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {P : Measure D} [IsFiniteMeasure P] (s : SimpleFunc D S) (F : S → G) :
    (∫ d, F (s d) ∂P) =
      ∑ j : s.range, P.real (s ⁻¹' {j.val}) • F j.val := by
  classical
  let A (j : s.range) : Set D := s ⁻¹' {j.val}
  have hA (j : s.range) : MeasurableSet (A j) := s.measurableSet_fiber j.val
  have he (d : D) : F (s d) = ∑ j : s.range, (A j).indicator (fun _ ↦ F j.val) d := by
    let j : s.range := ⟨s d,s.mem_range_self d⟩
    have hs := Finset.sum_eq_single (s := Finset.univ)
      (f := fun i : s.range ↦ (A i).indicator (fun _ ↦ F i.val) d) j
      (fun i _ hi ↦ indicator_of_notMem (fun h ↦ hi (Subtype.ext (Eq.symm h))) _)
      (fun h ↦ (h (Finset.mem_univ j)).elim)
    rw [hs, indicator_of_mem (show d ∈ A j from mem_singleton _)]
  simp_rw [he]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hA j)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator (hA j),setIntegral_const]

private theorem inversePowerMoment_simpleFunc_wick_le {D : Type*} [MeasurableSpace D]
    {P : Measure D} [IsProbabilityMeasure P] (s : SimpleFunc D NoiseTests)
    {C D₀ : ℝ} (hC : 0 < C) (hD : 0 < D₀)
    (h₂ : ‖∫ d, whiteNoiseWickExpL2 (s d) ∂P‖^2 ≤ C)
    (h₄ : ‖∫ d, whiteNoiseWickExpL2 (√(2:ℝ) • s d) ∂P‖^2 ≤ D₀) (q : ℕ) :
    inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(∫ d, whiteNoiseWickExpL2 (s d) ∂P)) ≤
      wickInverseMomentBound C D₀ q := by
  classical
  let m (j : s.range) := P.real (s ⁻¹' {j.val})
  have hm : ∀ j, 0 ≤ m j := fun _ ↦ measureReal_nonneg
  have hm₁ : ∑ j, m j = 1 := by
    have h := congrArg ENNReal.toReal (s.sum_range_measure_preimage_singleton P)
    rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _), measure_univ, ENNReal.toReal_one] at h
    change (∑ j : s.range, (P (s ⁻¹' {j.val})).toReal) = 1
    exact (Finset.sum_coe_sort s.range (fun j ↦ (P (s ⁻¹' {j})).toReal)).trans h
  rw [integral_comp_simpleFunc_eq_sum s whiteNoiseWickExpL2] at h₂ ⊢
  rw [integral_comp_simpleFunc_eq_sum s (fun g ↦ whiteNoiseWickExpL2 (√(2:ℝ) • g))] at h₄
  exact inversePowerMoment_sum_whiteNoiseWickExpL2_le m Subtype.val hm hm₁ hC hD h₂ h₄ q

/-- Approximation by uniformly bounded simple tests transfers the
finite-dimensional inverse-moment estimate to a general Wick mixture. -/
theorem inversePowerMoment_integral_whiteNoiseWickExpL2_le
    {D : Type*} [MeasurableSpace D] {P : Measure D} [IsProbabilityMeasure P] {f : D → NoiseTests}
    (hf : StronglyMeasurable f) {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ᵐ d ∂P, ‖f d‖ ≤ K)
    {C D₀ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D₀)
    (h₂ : ‖∫ d, whiteNoiseWickExpL2 (f d) ∂P‖^2 ≤ C)
    (h₄ : ‖∫ d, whiteNoiseWickExpL2 (√(2:ℝ) • f d) ∂P‖^2 ≤ D₀) (q : ℕ) :
    inversePowerMoment whiteNoiseLaw (q:ℝ) (⇑(∫ d, whiteNoiseWickExpL2 (f d) ∂P)) ≤
      wickInverseMomentBound (C+1) (D₀+1) q := by
  let s := hf.approxBounded K
  let Y (c : ℝ) (n : ℕ) := ∫ d, whiteNoiseWickExpL2 (c • (s n) d) ∂P
  let Z (c : ℝ) := ∫ d, whiteNoiseWickExpL2 (c • f d) ∂P
  have hlim (c : ℝ) : Tendsto (Y c) atTop (𝓝 (Z c)) := by
    let M := Real.exp ((|c| * K)^2)
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    · exact fun n ↦ (continuous_whiteNoiseWickExpL2.comp_stronglyMeasurable
        ((s n).stronglyMeasurable.const_smul c)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun d ↦ ?_
      have hN : ‖c • s n d‖ ≤ |c| * K := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf.norm_approxBounded_le hK n d) (abs_nonneg _)
      apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
      rw [norm_sq_whiteNoiseWickExpL2]
      have h := Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hN 2)
      exact h.trans (le_self_pow₀ (Real.one_le_exp (sq_nonneg _)) (by decide))
    · exact (hf.tendsto_approxBounded_ae hBound).mono fun d hd ↦
        (continuous_whiteNoiseWickExpL2.tendsto _).comp (hd.const_smul c)
  have hY (n : ℕ) : Y 1 n = ∫ d, whiteNoiseWickExpL2 (s n d) ∂P := by simp [Y]
  have hZ : Z 1 = ∫ d, whiteNoiseWickExpL2 (f d) ∂P := by simp [Z]
  have h₂' : ∀ᶠ n in atTop, ‖Y 1 n‖^2 < C+1 :=
    (((hlim 1).norm.pow 2).eventually_lt_const (hZ ▸ h₂.trans_lt (lt_add_one C)))
  have h₄' : ∀ᶠ n in atTop, ‖Y √(2:ℝ) n‖^2 < D₀+1 :=
    ((hlim √(2:ℝ)).norm.pow 2).eventually_lt_const (h₄.trans_lt (lt_add_one D₀))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₂'.and h₄')
  have hS := (hlim 1).comp (tendsto_add_atTop_nat N)
  rw [hZ] at hS
  apply inversePowerMoment_le_of_tendstoInMeasure (X := fun n ↦ ⇑(Y 1 (n+N))) (q:ℝ)
    (fun _ ↦ (Lp.stronglyMeasurable _).measurable.aemeasurable)
  · exact tendstoInMeasure_of_tendsto_Lp hS
  · intro n
    obtain ⟨h₁,h₂⟩ := hN (n+N) (Nat.le_add_left N n)
    rw [hY]
    exact inversePowerMoment_simpleFunc_wick_le (s (n+N)) (by positivity) (by positivity)
      ((hY _ ▸ h₁).le) h₂.le q

end HalfSpaceKPZ
