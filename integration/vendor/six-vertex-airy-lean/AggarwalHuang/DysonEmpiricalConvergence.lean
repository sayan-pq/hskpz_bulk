import AHPortCompat
import AggarwalHuang.CriticalDysonScaling
import AggarwalHuang.DysonSquareRootRegularity
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import SixVertexJams.OrthantTightness

/-!
# Weak convergence of the normalized Dyson initial data
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

noncomputable section

def dysonEmpiricalLaw {n : ℕ} (x : Fin (n+1) → ℝ) : ProbabilityMeasure ℝ := by
  let U : Measure (Fin (n+1)) := Measure.uniformOfFinset Finset.univ
  have hCard : (Finset.univ : Finset (Fin (n+1))).card ≠ 0 := by simp
  haveI : IsProbabilityMeasure U := ⟨by
    unfold U
    rw [Measure.uniformOfFinset_apply]
    simpa [ENNReal.div_self, hCard]⟩
  exact ⟨U.map x, Measure.isProbabilityMeasure_map (Measurable.of_discrete (f := x)).aemeasurable⟩

theorem dysonEmpiricalLaw_real {n : ℕ} (x : Fin (n+1) → ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (dysonEmpiricalLaw x : Measure ℝ).real s =
      ((Finset.univ.filter fun i => x i ∈ s).card:ℝ)/(n+1) := by
  classical
  rw [measureReal_def]
  change ((Measure.uniformOfFinset Finset.univ).map x s).toReal = _
  have h := Measurable.of_discrete (f := x)
  rw [Measure.map_apply h hs, Measure.uniformOfFinset_apply]
  simp only [Finset.card_univ,Fintype.card_fin,ENNReal.toReal_div,ENNReal.toReal_natCast,
    mem_preimage,Nat.cast_add,Nat.cast_one]
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast,ENNReal.toReal_one]

theorem integral_dysonEmpiricalLaw_smul {n : ℕ} (x : Fin (n+1) → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f (dysonEmpiricalLaw x : Measure ℝ)) :
    (∫ y, f y ∂(dysonEmpiricalLaw x : Measure ℝ)) = ((n : ℝ) + 1)⁻¹ • ∑ i, f (x i) := by
  change (∫ y, f y ∂((Measure.uniformOfFinset Finset.univ).map x)) = _
  rw [integral_map (Measurable.of_discrete (f := x)).aemeasurable hf,
    Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.smul_sum]
    push_cast
    rfl
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure (by simp)

theorem integral_dysonEmpiricalLaw {n : ℕ} (x : Fin (n+1) → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    (∫ y, f y ∂(dysonEmpiricalLaw x : Measure ℝ)) = (∑ i, f (x i))/(n+1) := by
  rw [integral_dysonEmpiricalLaw_smul x hf.aestronglyMeasurable, smul_eq_mul, div_eq_inv_mul]

private theorem tendsto_probabilityMeasure_real_of_cdf
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ p, Tendsto (fun n => (μ n : Measure ℝ).real (Iic p)) atTop
      (𝓝 ((ν : Measure ℝ).real (Iic p)))) :
    Tendsto μ atTop (𝓝 ν) := by
  have hConst : Continuous (fun x : ℝ => fun _ : Fin 1 => x) :=
    continuous_pi fun _ => continuous_id
  let inj (ρ : ProbabilityMeasure ℝ) := ρ.map (fun x : ℝ => fun _ : Fin 1 => x)
  have hWeak : Tendsto (fun n => inj (μ n)) atTop (𝓝 (inj ν)) := by
    apply SixVertexJams.tendsto_probabilityMeasure_of_jointCDF
    intro p
    have hSet : (fun x : ℝ => fun _ : Fin 1 => x) ⁻¹' Iic p = Iic (p 0) := by
      ext x
      simp only [mem_preimage,mem_Iic]
      exact ⟨fun h => h 0, fun h i => (Subsingleton.elim i 0).symm ▸ h⟩
    simpa only [inj, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hConst.measurable measurableSet_Iic, hSet, measureReal_def] using h (p 0)
  have hEval : Continuous (fun x : Fin 1 → ℝ => x 0) := continuous_apply 0
  have hBack (ρ : ProbabilityMeasure ℝ) : (inj ρ).map (fun x : Fin 1 → ℝ => x 0) = ρ := by
    apply Subtype.ext
    change ((ρ : Measure ℝ).map (fun x : ℝ => fun _ : Fin 1 => x)).map
      (fun x : Fin 1 → ℝ => x 0) = (ρ : Measure ℝ)
    rw [Measure.map_map hEval.measurable hConst.measurable]
    exact Measure.map_id
  simpa only [hBack] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak hEval

theorem tendsto_squareRootDysonEmpiricalLaw {m : ℕ → ℕ} {η : ℕ → ℝ}
    (x : ∀ j, Fin (m j+1) → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j)) :
    Tendsto (fun j => dysonEmpiricalLaw (fun i => x j i/criticalCount (m j))) atTop
      (𝓝 (⟨squareRootEdgeMeasure,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  classical
  apply tendsto_probabilityMeasure_real_of_cdf
  intro p
  let B := min p (-dysonSquareRootCutoff-1)
  have hBp : B ≤ p := min_le_left _ _
  have hRef : squareRootEdgeMeasure.real (Icc B p) = squareRootEdgeMeasure.real (Iic p) := by
    apply measureReal_congr
    have hSup := Measure.support_mem_ae (μ := squareRootEdgeMeasure)
    rw [squareRootEdgeMeasure_support] at hSup
    filter_upwards [hSup] with y hy
    have hB : B ≤ y := (min_le_right _ _).trans (by linarith [hy.1])
    change (y ∈ Icc B p) ↔ y ∈ Iic p
    simp [hB]
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (a := η) ?_ hη
  filter_upwards [hη.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with j hj
  have hPoints (i : Fin (m j+1)) : B ≤ x j i/criticalCount (m j) := by
    obtain ⟨y,hy,he⟩ := (hx j).1 i
    rw [squareRootEdgeMeasure_support] at hy
    exact (min_le_right _ _).trans (by linarith [hy.1,(abs_le.mp he).1])
  have hSet : (Finset.univ.filter fun i => x j i/criticalCount (m j) ∈ Iic p) =
      (Finset.univ.filter fun i => x j i/criticalCount (m j) ∈ Icc B p) := by
    ext i
    simp [hPoints i]
  change ‖(dysonEmpiricalLaw _ : Measure ℝ).real (Iic p)-squareRootEdgeMeasure.real (Iic p)‖ ≤ η j
  rw [Real.norm_eq_abs,dysonEmpiricalLaw_real _ measurableSet_Iic,hSet,← hRef]
  simpa only [criticalCount] using (hx j).2 B p hBp

end

end AggarwalHuang
