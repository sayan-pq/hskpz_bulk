import AggarwalHuang.HermiteKernelDomination
import SixVertexJams.AiryFredholmGap
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Instances.Matrix

/-!
# Right-edge limit of Hermite correlation integrals

The bound on a right half-line is uniform over finitely many times.
Hadamard's estimate supplies both an integrable majorant for each
correlation integral and a summable majorant for the Fredholm series.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Matrix
open SixVertexJams.Airy
open scoped Topology

noncomputable section

private theorem measurable_rescaledHermiteKernel_comp {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) {s x t y : Ω → ℝ}
    (hs : Measurable s) (hx : Measurable x) (ht : Measurable t) (hy : Measurable y) :
    Measurable (fun z => rescaledExtendedHermiteKernel n (s z) (x z) (t z) (y z)) := by
  have hB : Measurable (fun z : Ω =>
      if s z*hermiteEdgeStep n < t z*hermiteEdgeStep n then
        mehlerKernel (Real.exp (s z*hermiteEdgeStep n-t z*hermiteEdgeStep n))
          (hermiteEdgeSpace n (x z)) (hermiteEdgeSpace n (y z)) else 0) := by
    refine Measurable.ite (measurableSet_lt (hs.mul_const _) (ht.mul_const _)) ?_ measurable_const
    unfold mehlerKernel hermiteEdgeSpace SixVertexJams.Dyson.heatDensity
    fun_prop
  have hP : Measurable (fun z : Ω =>
      hermiteTimeProjection n (s z*hermiteEdgeStep n-t z*hermiteEdgeStep n)
        (hermiteEdgeSpace n (x z)) (hermiteEdgeSpace n (y z))) := by
    unfold hermiteTimeProjection gaussianHermite hermiteEdgeSpace
    fun_prop
  have hK := hP.sub hB
  unfold rescaledExtendedHermiteKernel
  apply Measurable.mul _ hK
  unfold hermiteEdgeSpace SixVertexJams.Dyson.heatDensity
  fun_prop

def rescaledHermiteCorrelationDensity (T : Finset ℝ) (n k : ℕ) (z : Fin k → T × ℝ) : ℝ :=
  (Matrix.of fun i j => rescaledExtendedHermiteKernel n (z i).1.val (z i).2
    (z j).1.val (z j).2).det

theorem measurable_rescaledHermiteCorrelationDensity (T : Finset ℝ) (n k : ℕ) :
    Measurable (rescaledHermiteCorrelationDensity T n k) := by
  have h₁ (i : Fin k) : Measurable (fun z : Fin k → T × ℝ => (z i).1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply i))
  have h₂ (i : Fin k) : Measurable (fun z : Fin k → T × ℝ => (z i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  have h (i j : Fin k) := measurable_rescaledHermiteKernel_comp n (h₁ i) (h₂ i) (h₁ j) (h₂ j)
  unfold rescaledHermiteCorrelationDensity
  simp only [Matrix.det_apply',Matrix.of_apply]
  fun_prop

theorem tendsto_rescaledHermiteCorrelationDensity (T : Finset ℝ) (k : ℕ)
    (z : Fin k → T × ℝ) :
    Tendsto (fun n : ℕ => rescaledHermiteCorrelationDensity T n k z) atTop
      (𝓝 (correlationDensity T k z)) := by
  have h (i j : Fin k) := tendsto_rescaledExtendedHermiteKernel
    (z i).1.val (z i).2 (z j).1.val (z j).2
  let M (n : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    rescaledExtendedHermiteKernel n (z i).1.val (z i).2 (z j).1.val (z j).2
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2
  have hMat : Tendsto M atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hMat

theorem exists_rescaledHermiteKernel_finiteTime_bound (T : Finset ℝ) (a : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s t : T, ∀ x ≥ a, ∀ y ≥ a,
        |rescaledExtendedHermiteKernel n s.val x t.val y| ≤
          K * Real.exp (-c*x) * Real.exp (-c*y) := by
  let J := T × T
  have hb (i : J) := exists_rescaledExtendedHermiteKernel_exponential_bound i.1.val i.2.val a
  choose b hb d hd hB using hb
  let c := (1+∑ i : J, (d i)⁻¹)⁻¹
  have hcDen : 0 < 1+∑ i : J, (d i)⁻¹ := by
    have h : 0 ≤ ∑ i : J, (d i)⁻¹ := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (hd i).le)
    linarith only [h]
  have hc : 0 < c := inv_pos.mpr hcDen
  have hcd (i : J) : c ≤ d i := by
    apply (inv_le_comm₀ hcDen (hd i)).2
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j : J => (d j)⁻¹)
      (fun j _ => inv_nonneg.mpr (hd j).le) (Finset.mem_univ i)
    linarith only [h]
  let B (i : J) := b i * Real.exp (-(d i-c)*(2*a))
  have hB₀ (i : J) : 0 ≤ B i := mul_nonneg (hb i).le (Real.exp_nonneg _)
  let K := ∑ i : J, B i
  refine ⟨c,K,hc,Finset.sum_nonneg fun i _ => hB₀ i,?_⟩
  filter_upwards [eventually_all.mpr hB] with n hn s t x hx y hy
  let i : J := (s,t)
  have hK : B i ≤ K := Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ i)
  calc
    |rescaledExtendedHermiteKernel n s.val x t.val y| ≤ b i*Real.exp (-(d i)*(x+y)) :=
      hn i x hx y hy
    _ = b i*Real.exp (-(d i-c)*(x+y))*(Real.exp (-c*x)*Real.exp (-c*y)) := by
      rw [← Real.exp_add (-c*x),mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ K*(Real.exp (-c*x)*Real.exp (-c*y)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ hK
      apply mul_le_mul_of_nonneg_left _ (hb i).le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (by linarith only [hx,hy]) (by linarith only [hcd i])
    _ = _ := by ring

def rescaledHermiteRegionIntegral (T : Finset ℝ) (A : Set (T × ℝ)) (n k : ℕ) : ℝ :=
  ∫ z : Fin k → T × ℝ in Set.univ.pi (fun _ : Fin k => A), rescaledHermiteCorrelationDensity T n k z
    ∂Measure.pi (fun _ : Fin k => finiteTimeIntensity T)

theorem integrable_region_exponential (T : Finset ℝ) {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2)
    {c : ℝ} (hc : 0 < c) :
    Integrable (A.indicator fun z => Real.exp (-(2*c)*z.2)) (finiteTimeIntensity T) := by
  let J := Ioi (a-1)
  have hJ : MeasurableSet J := measurableSet_Ioi
  have hI : Integrable (J.indicator fun x : ℝ => Real.exp (-(2*c)*x)) volume :=
    (integrable_indicator_iff hJ).mpr (integrableOn_exp_mul_Ioi (by linarith only [hc]) _)
  haveI : IsFiniteMeasure (Measure.count : Measure T) := inferInstance
  refine (hI.comp_snd (Measure.count : Measure T)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      measurable_snd).indicator hA).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    by_cases hz : z ∈ A
    · have hzJ : z.2 ∈ J := (sub_lt_self a zero_lt_one).trans_le (hAbove z hz)
      simp [Set.indicator_of_mem hz,Set.indicator_of_mem hzJ]
    · simp only [Set.indicator_of_notMem hz,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

theorem abs_indicator_rescaledHermiteCorrelationDensity_le
    {T : Finset ℝ} {A : Set (T × ℝ)} {a c K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    (hAbove : ∀ z ∈ A, a ≤ z.2)
    (hB : ∀ s t : T, ∀ x ≥ a, ∀ y ≥ a, |rescaledExtendedHermiteKernel n s.val x t.val y| ≤
      K * Real.exp (-c*x) * Real.exp (-c*y)) (k : ℕ) (z : Fin k → T × ℝ) :
    |(Set.univ.pi (fun _ : Fin k => A)).indicator (rescaledHermiteCorrelationDensity T n k) z| ≤
      (Real.sqrt k*K)^k * ∏ i, A.indicator (fun z => Real.exp (-(2*c)*z.2)) (z i) := by
  by_cases hz : z ∈ Set.univ.pi (fun _ : Fin k => A)
  · have hZ (i : Fin k) : z i ∈ A := hz i (Set.mem_univ i)
    rw [Set.indicator_of_mem hz]
    have hD := abs_det_le_of_product_bound
      (Matrix.of fun i j : Fin k => rescaledExtendedHermiteKernel n (z i).1.val (z i).2
        (z j).1.val (z j).2)
      (fun i => Real.exp (-c*(z i).2)) (fun _ => Real.exp_pos _) hK
      (fun i j => hB (z i).1 (z j).1 (z i).2 (hAbove _ (hZ i)) (z j).2 (hAbove _ (hZ j)))
    have hEach (i : Fin k) : Real.exp (-c*(z i).2)^2 =
        A.indicator (fun z => Real.exp (-(2*c)*z.2)) (z i) := by
      rw [Set.indicator_of_mem (hZ i),pow_two,← Real.exp_add]
      congr 1
      ring
    simpa only [hEach,rescaledHermiteCorrelationDensity] using hD
  · rw [Set.indicator_of_notMem hz,abs_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)

/-- The correlation integrals converge, with a common Hadamard bound
on their (L^1) norms across all orders. -/
theorem rescaledHermiteRegionIntegral_L1_limit {T : Finset ℝ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2) :
    (∀ k, Tendsto (fun n : ℕ => rescaledHermiteRegionIntegral T A n k) atTop
      (𝓝 (regionCorrelationIntegral T A k))) ∧
    (∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ k,
      let μ := Measure.pi fun _ : Fin k => finiteTimeIntensity T
      let f := (Set.univ.pi fun _ : Fin k => A).indicator (rescaledHermiteCorrelationDensity T n k)
      Integrable f μ ∧ (∫ z, ‖f z‖ ∂μ) ≤ (Real.sqrt k*B)^k) := by
  obtain ⟨c,K,hc,hK,hB⟩ := exists_rescaledHermiteKernel_finiteTime_bound T a
  let I := finiteTimeIntensity T
  letI : SigmaFinite I := by unfold I finiteTimeIntensity; infer_instance
  let w := A.indicator fun z => Real.exp (-(2*c)*z.2)
  have hW : Integrable w I := integrable_region_exponential T hA hAbove hc
  have hWN (z : T × ℝ) : 0 ≤ w z := Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  let D (k : ℕ) := Set.univ.pi (fun _ : Fin k => A)
  have hD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.univ_pi fun _ => hA
  let μ (k : ℕ) := Measure.pi (fun _ : Fin k => I)
  let g (k : ℕ) (z : Fin k → T × ℝ) := (Real.sqrt k*K)^k * ∏ i, w (z i)
  have hg (k : ℕ) : Integrable (g k) (μ k) :=
    (Integrable.fintype_prod (fun _ : Fin k => hW)).const_mul _
  have hBound (n : ℕ) (hn : ∀ s t : T, ∀ x ≥ a, ∀ y ≥ a,
      |rescaledExtendedHermiteKernel n s.val x t.val y| ≤ K*Real.exp (-c*x)*Real.exp (-c*y))
      (k : ℕ) (z : Fin k → T × ℝ) :
      ‖(D k).indicator (rescaledHermiteCorrelationDensity T n k) z‖ ≤ g k z := by
    rw [Real.norm_eq_abs]
    exact abs_indicator_rescaledHermiteCorrelationDensity_le hK hAbove hn k z
  have hInd (k : ℕ) (n : ℕ) :
    (∫ z, (D k).indicator (rescaledHermiteCorrelationDensity T n k) z ∂μ k) =
      rescaledHermiteRegionIntegral T A n k := integral_indicator (hD k)
  have hAiry (k : ℕ) :
    (∫ z, (D k).indicator (correlationDensity T k) z ∂μ k) =
      regionCorrelationIntegral T A k := integral_indicator (hD k)
  refine ⟨?_,?_⟩
  · intro k
    simp_rw [← hInd,← hAiry]
    apply tendsto_integral_filter_of_dominated_convergence (μ := μ k) (g k)
    · exact Eventually.of_forall fun n => ((measurable_rescaledHermiteCorrelationDensity T n k).indicator
        (hD k)).aestronglyMeasurable
    · filter_upwards [hB] with n hn
      exact ae_of_all _ (hBound n hn k)
    · exact hg k
    · exact ae_of_all _ fun z => by
        by_cases hz : z ∈ D k
        · simpa only [Set.indicator_of_mem hz] using tendsto_rescaledHermiteCorrelationDensity T k z
        · simp only [Set.indicator_of_notMem hz]
          exact tendsto_const_nhds
  · let B := K*(∫ z, w z ∂I)
    refine ⟨B,mul_nonneg hK (integral_nonneg hWN),?_⟩
    filter_upwards [hB] with n hn k
    have hI := (hg k).mono' (((measurable_rescaledHermiteCorrelationDensity T n k).indicator
      (hD k)).aestronglyMeasurable) (ae_of_all _ (hBound n hn k))
    refine ⟨hI,?_⟩
    change (∫ z, ‖(D k).indicator (rescaledHermiteCorrelationDensity T n k) z‖ ∂μ k) ≤ _
    calc
      _ ≤ ∫ z, g k z ∂μ k := integral_mono_ae hI.norm (hg k) (ae_of_all _ (hBound n hn k))
      _ = _ := by
        dsimp only [g,B,μ]
        rw [integral_const_mul,integral_fintype_prod_eq_pow,Fintype.card_fin,← mul_pow]
        congr 1
        ring

/-- The correlation integrals converge with a common Hadamard bound. -/
theorem rescaledHermiteRegionIntegral_limit {T : Finset ℝ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2) :
    (∀ k, Tendsto (fun n : ℕ => rescaledHermiteRegionIntegral T A n k) atTop
      (𝓝 (regionCorrelationIntegral T A k))) ∧
    (∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ k, |rescaledHermiteRegionIntegral T A n k| ≤
      (Real.sqrt k*B)^k) := by
  obtain ⟨hPt,B,hB,hBound⟩ := rescaledHermiteRegionIntegral_L1_limit hA hAbove
  refine ⟨hPt,B,hB,?_⟩
  filter_upwards [hBound] with n hn k
  unfold rescaledHermiteRegionIntegral
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => hA),← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (hn k).2

/-- The complete time-ordered Hermite Fredholm series converges to the
Airy Fredholm series on every measurable region bounded below. -/
theorem tendsto_rescaledHermiteRegionFredholm {T : Finset ℝ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, (-1:ℝ)^k *
      (rescaledHermiteRegionIntegral T A n k/(k.factorial:ℝ))) atTop
      (𝓝 (∑' k : ℕ, (-1:ℝ)^k * (regionCorrelationIntegral T A k/(k.factorial:ℝ)))) := by
  obtain ⟨hPt,B,hB,hMaj⟩ := rescaledHermiteRegionIntegral_limit hA hAbove
  apply tendsto_tsum_of_dominated_convergence (summable_fredholmMajorant hB)
  · intro k
    exact ((hPt k).div_const _).const_mul _
  · filter_upwards [hMaj] with n hn k
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_div,Real.norm_eq_abs,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (hn k) (Nat.cast_nonneg _)

end

end AggarwalHuang
