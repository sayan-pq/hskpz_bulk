module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Probability generating functions determine finite vectors of counts -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def countTail {Ω : Type*} (X : Ω → ℕ) (F : Ω → ℝ) (n : ℕ) (z : ℝ) : Ω → ℝ :=
  {ω | n ≤ X ω}.indicator (fun ω ↦ F ω*z^(X ω-n))

private def countAtom {Ω : Type*} (X : Ω → ℕ) (F : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  {ω | X ω=n}.indicator F

private theorem countTail_step {Ω : Type*} (X : Ω → ℕ) (F : Ω → ℝ) (n : ℕ) (z : ℝ) (ω : Ω) :
    countTail X F n z ω = countAtom X F n ω + z*countTail X F (n+1) z ω := by
  by_cases h : n+1 ≤ X ω
  · have hn : n ≤ X ω := by omega
    have hne : X ω ≠ n := by omega
    have he : X ω-n = (X ω-(n+1))+1 := by omega
    simp only [countTail,countAtom,indicator_apply,mem_ofPred_eq,h,hn,hne,ite_true,ite_false,
      zero_add,he,pow_succ]
    ring
  · by_cases he : X ω=n
    · have hn' : ¬n+1 ≤ n := by omega
      simp only [countTail,countAtom,indicator_apply,mem_ofPred_eq,he,hn',ite_false,ite_true,le_refl,tsub_self,
        pow_zero,mul_one,mul_zero,add_zero]
    · have hn : ¬ n ≤ X ω := by omega
      simp only [countTail,countAtom,indicator_apply,mem_ofPred_eq,h,he,hn,ite_false,mul_zero,add_zero]

private theorem aestronglyMeasurable_countTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {F : Ω → ℝ} (mX : Measurable X) (mF : AEStronglyMeasurable F μ) (n : ℕ) (z : ℝ) :
    AEStronglyMeasurable (countTail X F n z) μ := by
  have hp : Measurable (fun ω ↦ z^(X ω-n)) :=
    (measurable_of_countable (fun i : ℕ ↦ z^(i-n))).comp mX
  exact (mF.mul hp.aestronglyMeasurable).indicator (measurableSet_le measurable_const mX)

private theorem norm_countTail_le {Ω : Type*} (X : Ω → ℕ) (F : Ω → ℝ) (n : ℕ)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ω : Ω) :
    ‖countTail X F n z ω‖ ≤ ‖F ω‖ := by
  by_cases h : n ≤ X ω
  · simp only [countTail,indicator_apply,mem_ofPred_eq,h,ite_true,norm_mul,norm_pow,Real.norm_of_nonneg hz.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hz.1 hz.2)
  · simp only [countTail,indicator_apply,mem_ofPred_eq,h,ite_false,norm_zero,norm_nonneg]

private theorem integrable_countTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {F : Ω → ℝ} (mX : Measurable X) (hF : Integrable F μ) (n : ℕ)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : Integrable (countTail X F n z) μ :=
  hF.norm.mono' (aestronglyMeasurable_countTail mX hF.aestronglyMeasurable n z)
    (Filter.Eventually.of_forall (norm_countTail_le X F n hz))

private theorem tendsto_integral_countTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {F : Ω → ℝ} (mX : Measurable X) (hF : Integrable F μ) (n : ℕ) :
    Tendsto (fun z : ℝ ↦ ∫ ω, countTail X F n z ω ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, countAtom X F n ω ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖F ω‖)
  · exact Filter.Eventually.of_forall (aestronglyMeasurable_countTail mX hF.aestronglyMeasurable n)
  · have h0 : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
    have h1 : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [h0,h1] with z hz hz'
    exact Filter.Eventually.of_forall (norm_countTail_le X F n ⟨hz.le,hz'.le⟩)
  · exact hF.norm
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases he : X ω=n
    · simp [countTail,countAtom,he]
    by_cases hn : n ≤ X ω
    · have hp : X ω-n ≠ 0 := by omega
      have hT : Tendsto (fun z : ℝ ↦ F ω*z^(X ω-n)) (𝓝[>] 0) (𝓝 (F ω*(0:ℝ)^(X ω-n))) :=
        (((continuous_pow (X ω-n)).continuousAt (x := (0:ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul (F ω)
      simpa only [countTail,countAtom,indicator_apply,mem_ofPred_eq,hn,he,ite_true,ite_false,zero_pow hp,mul_zero] using hT
    · simp only [countTail,countAtom,indicator_apply,mem_ofPred_eq,hn,he,ite_false,tendsto_const_nhds]

private theorem integral_countAtom_eq_of_countTail_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {X : Ω → ℕ} {Y : Ξ → ℕ} {F : Ω → ℝ} {G : Ξ → ℝ}
    (mX : Measurable X) (mY : Measurable Y) (hF : Integrable F μ) (hG : Integrable G ν)
    (n : ℕ) (h : ∀ z ∈ Ioo (0:ℝ) 1,
      (∫ ω, countTail X F n z ω ∂μ) = ∫ ω, countTail Y G n z ω ∂ν) :
      (∫ ω, countAtom X F n ω ∂μ) = ∫ ω, countAtom Y G n ω ∂ν := by
  refine tendsto_nhds_unique (tendsto_integral_countTail mX hF n) ((tendsto_integral_countTail mY hG n).congr' ?_)
  have h0 : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  have h1 : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [h0,h1] with z hz₀ hz₁
  exact (h z ⟨hz₀,hz₁⟩).symm

/-- A one-variable generating function of an integrably weighted count
determines the weighted mass at every integer. -/
theorem integral_on_count_eq_of_generating_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {X : Ω → ℕ} {Y : Ξ → ℕ} {F : Ω → ℝ} {G : Ξ → ℝ}
    (mX : Measurable X) (mY : Measurable Y) (hF : Integrable F μ) (hG : Integrable G ν)
    (h : ∀ z ∈ Ioo (0:ℝ) 1,
      (∫ ω, F ω*z^(X ω) ∂μ) = ∫ ω, G ω*z^(Y ω) ∂ν) (n : ℕ) :
    (∫ ω in {ω | X ω=n}, F ω ∂μ) = ∫ ω in {ω | Y ω=n}, G ω ∂ν := by
  have hTail (m : ℕ) : ∀ z ∈ Ioo (0:ℝ) 1,
      (∫ ω, countTail X F m z ω ∂μ) = ∫ ω, countTail Y G m z ω ∂ν := by
    induction m with
    | zero => simpa [countTail] using h
    | succ m ih =>
      intro z hz
      have hm := integral_countAtom_eq_of_countTail_eq mX mY hF hG m ih
      have hXm : Integrable (countAtom X F m) μ :=
        hF.indicator (mX (measurableSet_singleton m))
      have hYm : Integrable (countAtom Y G m) ν :=
        hG.indicator (mY (measurableSet_singleton m))
      have hh := ih z hz
      simp_rw [countTail_step _ _ m] at hh
      rw [integral_add hXm ((integrable_countTail mX hF (m+1) ⟨hz.1.le,hz.2.le⟩).const_mul z),
        integral_add hYm ((integrable_countTail mY hG (m+1) ⟨hz.1.le,hz.2.le⟩).const_mul z),
        integral_const_mul,integral_const_mul,hm] at hh
      exact mul_left_cancel₀ hz.1.ne' (add_left_cancel hh)
  have hE := integral_countAtom_eq_of_countTail_eq mX mY hF hG n (hTail n)
  have hXm : MeasurableSet {ω | X ω=n} := mX (measurableSet_singleton n)
  have hYm : MeasurableSet {ω | Y ω=n} := mY (measurableSet_singleton n)
  rw [countAtom,countAtom,integral_indicator hXm,integral_indicator hYm] at hE
  exact hE

/-- The joint probability generating function on the open unit cube
determines a finite measure's law of any finite count vector. -/
theorem map_eq_of_jointCountGenerating_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k : ℕ}
    {X : Ω → Fin k → ℕ} {Y : Ξ → Fin k → ℕ} (mX : Measurable X) (mY : Measurable Y)
    (h : ∀ z : Fin k → ℝ, (∀ j, z j ∈ Ioo (0:ℝ) 1) →
      (∫ ω, ∏ j, (z j)^(X ω j) ∂μ) = ∫ ω, ∏ j, (z j)^(Y ω j) ∂ν) :
    μ.map X = ν.map Y := by
  induction k generalizing μ ν with
  | zero =>
    apply Measure.ext_of_singleton
    intro p
    rw [Measure.map_apply mX (measurableSet_singleton p), Measure.map_apply mY (measurableSet_singleton p)]
    have hX : X ⁻¹' {p} = univ := Set.eq_univ_of_forall fun ω ↦ Subsingleton.elim (X ω) p
    have hY : Y ⁻¹' {p} = univ := Set.eq_univ_of_forall fun ω ↦ Subsingleton.elim (Y ω) p
    rw [hX,hY]
    have hm : (μ univ).toReal = (ν univ).toReal := by
      simpa [Measure.real] using h Fin.elim0 (fun j ↦ Fin.elim0 j)
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top ν _)]
      using congrArg ENNReal.ofReal hm
  | succ k ih =>
    apply Measure.ext_of_singleton
    intro p
    let A : Set Ω := {ω | X ω 0=p 0}
    let B : Set Ξ := {ω | Y ω 0=p 0}
    let X' (ω : Ω) (j : Fin k) := X ω j.succ
    let Y' (ω : Ξ) (j : Fin k) := Y ω j.succ
    have mX₀ : Measurable (fun ω ↦ X ω 0) := (measurable_pi_apply _).comp mX
    have mY₀ : Measurable (fun ω ↦ Y ω 0) := (measurable_pi_apply _).comp mY
    have mX' : Measurable X' := Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp mX
    have mY' : Measurable Y' := Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp mY
    have hL : (μ.restrict A).map X' = (ν.restrict B).map Y' := by
      apply ih mX' mY'
      intro z hz
      let F (ω : Ω) := ∏ j, (z j)^(X' ω j)
      let G (ω : Ξ) := ∏ j, (z j)^(Y' ω j)
      have mF : Measurable F := Finset.measurable_fun_prod _ fun j _ ↦
        (measurable_of_countable (fun v : ℕ ↦ (z j)^v)).comp ((measurable_pi_apply j).comp mX')
      have mG : Measurable G := Finset.measurable_fun_prod _ fun j _ ↦
        (measurable_of_countable (fun v : ℕ ↦ (z j)^v)).comp ((measurable_pi_apply j).comp mY')
      have hF : Integrable F μ := (integrable_const (1:ℝ)).mono' mF.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          unfold F
          rw [norm_prod]
          exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ by
            rw [norm_pow,Real.norm_of_nonneg (hz j).1.le]
            exact pow_le_one₀ (hz j).1.le (hz j).2.le))
      have hG : Integrable G ν := (integrable_const (1:ℝ)).mono' mG.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          unfold G
          rw [norm_prod]
          exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ by
            rw [norm_pow,Real.norm_of_nonneg (hz j).1.le]
            exact pow_le_one₀ (hz j).1.le (hz j).2.le))
      refine integral_on_count_eq_of_generating_eq mX₀ mY₀ hF hG (fun q hq ↦ ?_) (p 0)
      have hZ (j : Fin (k+1)) : Fin.cons (α := fun _ ↦ ℝ) q z j ∈ Ioo (0:ℝ) 1 := by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · exact hq
        · exact hz i
      simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,F,G,X',Y',mul_comm] using h _ hZ
    have hA : X' ⁻¹' {fun j ↦ p j.succ} ∩ A = X ⁻¹' {p} := by
      ext ω
      simp only [Set.mem_inter_iff,Set.mem_preimage,mem_singleton_iff,A,X',mem_ofPred_eq]
      rw [funext_iff,funext_iff,Fin.forall_fin_succ,and_comm]
    have hB : Y' ⁻¹' {fun j ↦ p j.succ} ∩ B = Y ⁻¹' {p} := by
      ext ω
      simp only [Set.mem_inter_iff,Set.mem_preimage,mem_singleton_iff,B,Y',mem_ofPred_eq]
      rw [funext_iff,funext_iff,Fin.forall_fin_succ,and_comm]
    have hP := congrArg (fun ρ : Measure (Fin k → ℕ) ↦ ρ {fun j ↦ p j.succ}) hL
    rw [Measure.map_apply mX' (measurableSet_singleton _),Measure.map_apply mY' (measurableSet_singleton _),
      Measure.restrict_apply (mX' (measurableSet_singleton _)),
      Measure.restrict_apply (mY' (measurableSet_singleton _)),hA,hB] at hP
    rw [Measure.map_apply mX (measurableSet_singleton p),Measure.map_apply mY (measurableSet_singleton p)]
    exact hP

end HalfSpaceKPZ.Polymer
