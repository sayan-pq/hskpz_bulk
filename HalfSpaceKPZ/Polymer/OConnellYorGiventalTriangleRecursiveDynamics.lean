module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTriangleRecursiveKernel
public import HalfSpaceKPZ.Polymer.OConnellYorFiniteStartFeynmanKacGrid

/-! # Full finite-start dynamics of the recursive triangle path kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A stopped Feynman–Kac law and its initial pin determine all
positive-time Toda grid densities. -/
theorem OYFiniteStartStoppedFeynmanKac.to_finiteStartTodaLaw {n : ℕ}
    {K : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))}
    (hK : OYFiniteStartStoppedFeynmanKac n K)
    (hInit : ∀ x, ∀ᵐ w ∂K x, ∀ i, w i 0 = x i) : OYFiniteStartTodaLaw n K := by
  intro x
  refine ⟨hInit x,?_⟩
  intro k t ht₀ ht
  let T := t (Fin.last k)
  let τ (j : Fin k) := t j.castSucc
  have hT : 0 < T := ht₀.trans_le (ht.monotone (Fin.zero_le _))
  have hτ : StrictMono τ := ht.comp Fin.strictMono_castSucc
  have hBetween (j : Fin k) : τ j ∈ Ioo 0 T :=
    ⟨ht₀.trans_le (ht.monotone (Fin.zero_le _)),ht (Fin.castSucc_lt_last j)⟩
  have hFin : Fin.snoc τ T = t := Fin.snoc_init_self t
  have htR : StrictMono (fun j ↦ (t j:ℝ)) := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht h)
  let E (w : Fin (n+1) → C(ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) := w i (t j)
  have mE : Measurable E := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (t j:ℝ)).comp (measurable_pi_apply i)
  have mα : Measurable (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) x) :=
    measurable_oyFiniteTodaTransition_fixedStart ht₀ x
  have mD := (measurable_brownianTodaHGridDensity oyTodaHamiltonian
    measurable_oyTodaWhittakerGroundState mα (fun j ↦ (t j:ℝ)) htR).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf mE,lintegral_withDensity_eq_lintegral_mul _ mD mf]
  let F := f ∘ E
  have mF : Measurable F := mf.comp mE
  have hStop (w : Fin (n+1) → C(ℝ,ℝ)) : F (fun i ↦ oyPathWindowStop T (w i)) = F w := by
    apply congrArg f
    funext j i
    exact oyPathWindowStop_apply_of_mem T (w i)
      ⟨(t j).coe_nonneg,NNReal.coe_le_coe.mpr (ht.monotone (Fin.le_last j))⟩
  have h := hK T hT x F mF
  simp_rw [hStop] at h
  change (∫⁻ w, F w ∂K x) = _
  rw [h]
  have hFree (p : Fin (n+1) → C(ℝ≥0,ℝ)) :
      F (fun i ↦ oyBrownianStartedPath (x i) (p i)) =
      f (fun j i ↦ brownianScaledTranslated (x i) 1 (p i) (t j)) := by
    apply congrArg f
    funext j i
    change x i+p i (t j:ℝ).toNNReal = x i+1*p i (t j)
    rw [Real.toNNReal_coe,one_mul]
  simp_rw [hFree]
  simpa only [hFin,Pi.mul_apply] using lintegral_brownianTodaFiniteStart_grid hT τ hτ hBetween x f mf

/-- The recursive finite-start paths are held at their initial values
before time zero. -/
theorem map_oyGiventalTriangleRestartKernel_clampFuture (n : ℕ) :
    (oyGiventalTriangleRestartKernel n).map oyGiventalClampFuture =
      oyGiventalTriangleRestartKernel n := by
  cases n with
  | zero =>
    ext x S mS
    rw [show oyGiventalTriangleRestartKernel 0 = oyRankOneFiniteKernel from rfl,
      Kernel.map_apply _ (measurable_oyGiventalClampFuture 0),oyRankOneFiniteKernel_apply]
    have mF : Measurable (oyRankOneFiniteDriver (x 0)) :=
      measurable_oyRankOneFiniteDriver.comp measurable_prodMk_left
    rw [Measure.map_map (measurable_oyGiventalClampFuture 0) mF]
    have h : oyGiventalClampFuture ∘ oyRankOneFiniteDriver (x 0) = oyRankOneFiniteDriver (x 0) := by
      funext p i
      ext t
      change x 0+p (max 0 t).toNNReal = x 0+p t.toNNReal
      by_cases ht : 0 ≤ t
      · rw [max_eq_right ht]
      · rw [max_eq_left (le_of_not_ge ht),Real.toNNReal_zero,Real.toNNReal_of_nonpos (le_of_not_ge ht)]
    rw [h]
  | succ n =>
    let F := oyGiventalClampFuture (n := n+1)
    have hF : F ∘ F = F := by
      funext p i
      ext t
      change p i (max 0 (max 0 t)) = p i (max 0 t)
      rw [max_eq_right (le_max_left _ _)]
    unfold oyGiventalTriangleRestartKernel
    rw [←Kernel.map_comp_right _ (measurable_oyGiventalClampFuture (n+1))
      (measurable_oyGiventalClampFuture (n+1))]
    change (_ : Kernel (Fin (n+1+1) → ℝ) (Fin (n+1+1) → C(ℝ,ℝ))).map (F ∘ F) = _
    rw [hF]

/-- The recursive triangle start is pinned to the prescribed top row. -/
theorem ae_oyGiventalTriangleRestartKernel_start (n : ℕ) (x : Fin (n+1) → ℝ) :
    ∀ᵐ p ∂oyGiventalTriangleRestartKernel n x, ∀ i, p i 0 = x i := by
  have mA : MeasurableSet {p : Fin (n+1) → C(ℝ,ℝ) | ∀ i, p i 0 = x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((ContinuousMap.measurable_eval (0:ℝ)).comp (measurable_pi_apply i)) measurable_const
  cases n with
  | zero =>
    rw [show oyGiventalTriangleRestartKernel 0 = oyRankOneFiniteKernel from rfl,oyRankOneFiniteKernel_apply]
    have mF : Measurable (oyRankOneFiniteDriver (x 0)) :=
      measurable_oyRankOneFiniteDriver.comp measurable_prodMk_left
    apply (ae_map_iff mF.aemeasurable mA).2
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change x 0+p ((0:ℝ).toNNReal) = x 0
    rw [Real.toNNReal_zero,hp,add_zero]
  | succ n =>
    unfold oyGiventalTriangleRestartKernel
    rw [Kernel.map_apply _ (measurable_oyGiventalClampFuture (n+1))]
    apply (ae_map_iff (measurable_oyGiventalClampFuture (n+1)).aemeasurable mA).2
    filter_upwards [ae_oyGiventalFiniteUpperKernel_start n (oyGiventalTriangleRestartKernel n) x] with p hp i
    exact (oyGiventalClampFuture_of_nonneg p i le_rfl).trans (hp i)

theorem oyGiventalTriangleRestartKernel_finiteStartTodaLaw (n : ℕ) :
    OYFiniteStartTodaLaw n (oyGiventalTriangleRestartKernel n) :=
  (oyGiventalTriangleRestartKernel_stoppedFeynmanKac n).to_finiteStartTodaLaw
    (ae_oyGiventalTriangleRestartKernel_start n)

end HalfSpaceKPZ.Polymer
