module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
public import HalfSpaceKPZ.Probability.TwoSidedBrownian
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # The first moment of the finite Brownian O'Connell–Yor partition -/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Independent pairs of Brownian paths for the independent polymer lines. -/
abbrev OYBrownianSample := ℕ → BrownianPathPair

@[expose] noncomputable def oyBrownianLaw : Measure OYBrownianSample :=
  Measure.infinitePi (fun _ ↦ brownianPathPairLaw)

instance : IsProbabilityMeasure oyBrownianLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ brownianPathPairLaw)))

@[expose] noncomputable def oyBrownianLines (ω : OYBrownianSample) (n : ℕ) : C(ℝ,ℝ) :=
  twoSidedBrownianPath (ω n)

theorem measurable_oyBrownianLines : Measurable oyBrownianLines :=
  Measurable.of_eval fun n ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply n)

private theorem brownianPathWeight_moment (β : ℝ) (base k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) {u : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes k s t) :
    Integrable (fun ω ↦ exp (β * lineEnsemblePathWeight (oyBrownianLines ω) base k u)) oyBrownianLaw ∧
    (∫ ω, exp (β * lineEnsemblePathWeight (oyBrownianLines ω) base k u) ∂oyBrownianLaw) =
      exp ((t-s)*β^2/2) := by
  let J (j : Fin (k+1)) := base+(k-j.val)
  let X (j : Fin (k+1)) (ω : OYBrownianSample) := oyBrownianLines ω (J j) (u j.succ) -
    oyBrownianLines ω (J j) (u j.castSucc)
  have hj : Function.Injective J := by
    intro j l h
    apply Fin.ext
    have hj₁ := j.isLt
    have hl₁ := l.isLt
    dsimp only [J] at h
    omega
  have hmeas (j : Fin (k+1)) : Measurable (X j) := by
    have h := (measurable_pi_apply (J j)).comp measurable_oyBrownianLines
    exact ((ContinuousMap.measurable_eval _).comp h).sub
      ((ContinuousMap.measurable_eval _).comp h)
  have hIndep : iIndepFun X oyBrownianLaw := by
    have h₀ : iIndepFun (fun n (ω : OYBrownianSample) ↦ ω n) oyBrownianLaw :=
      iIndepFun_infinitePi (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
    exact (h₀.precomp hj).comp (fun j p ↦ twoSidedBrownianPath p (u j.succ)-
      twoSidedBrownianPath p (u j.castSucc)) fun j ↦
        ((ContinuousMap.measurable_eval _).comp measurable_twoSidedBrownianPath).sub
          ((ContinuousMap.measurable_eval _).comp measurable_twoSidedBrownianPath)
  have hU (i : Fin (k+2)) : 0 ≤ u i := hs.trans (hu.2.1 ▸ hu.1 (Fin.zero_le i))
  have hOrder (j : Fin (k+1)) : u j.castSucc ≤ u j.succ := hu.1 j.castSucc_le_succ
  have hLaw (j : Fin (k+1)) :
      HasLaw (X j) (gaussianReal 0 (u j.succ-u j.castSucc).toNNReal) oyBrownianLaw := by
    have huj := hOrder j
    have h := isBrownianReal_twoSidedBrownianPath_nonneg.toIsPreBrownianReal.hasLaw_sub
      (u j.succ).toNNReal (u j.castSucc).toNNReal
    have hV : nnDist ((u j.succ).toNNReal : ℝ) ((u j.castSucc).toNNReal : ℝ) =
        (u j.succ-u j.castSucc).toNNReal := by
      apply NNReal.eq
      rw [coe_nnDist,Real.dist_eq,Real.coe_toNNReal _ (hU _),Real.coe_toNNReal _ (hU _),
        abs_of_nonneg (sub_nonneg.mpr huj),Real.coe_toNNReal _ (sub_nonneg.mpr huj)]
    have hω : HasLaw (fun ω : OYBrownianSample ↦ ω (J j)) brownianPathPairLaw oyBrownianLaw :=
      ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩
    have h' := h.comp hω
    convert h' using 1
    · ext ω
      simp only [X,oyBrownianLines,Function.comp_def,Pi.sub_apply,Real.coe_toNNReal _ (hU _)]
    · exact congrArg (gaussianReal 0) hV.symm
  have hSum (ω : OYBrownianSample) : (∑ j, X j) ω =
      lineEnsemblePathWeight (oyBrownianLines ω) base k u := by
    simp only [Finset.sum_apply,X,J,lineEnsemblePathWeight]
  have hTel : (∑ j : Fin (k+1), (u j.succ-u j.castSucc)) = t-s := by
    have h₁ := Fin.sum_univ_succ u
    have h₂ := Fin.sum_univ_castSucc u
    rw [hu.2.1] at h₁
    rw [hu.2.2] at h₂
    rw [Finset.sum_sub_distrib]
    linarith
  have hInt := hIndep.integrable_exp_mul_sum (t := β) hmeas (s := Finset.univ)
    (fun j _ ↦ (hLaw j).integrable_fun_comp (integrable_exp_mul_gaussianReal β))
  refine ⟨by simpa only [hSum] using hInt,?_⟩
  simp_rw [← hSum]
  change mgf (∑ j, X j) oyBrownianLaw β = _
  rw [hIndep.mgf_sum (t := β) hmeas Finset.univ]
  simp_rw [fun j ↦ mgf_gaussianReal (hLaw j) β,zero_mul,zero_add,
    fun j ↦ Real.coe_toNNReal _ (sub_nonneg.mpr (hOrder j)),← exp_sum]
  congr 1
  simp_rw [← Finset.sum_div,← Finset.sum_mul,hTel]

private theorem integral_integral_of_constant_section {U Ω : Type*}
    [MeasurableSpace U] [MeasurableSpace Ω] (ν : Measure U) [IsFiniteMeasure ν]
    (μ : Measure Ω) [IsFiniteMeasure μ] {H : U × Ω → ℝ} (hM : Measurable H)
    (hH : ∀ p, 0 ≤ H p) (C : ℝ)
    (hSections : ∀ᵐ u ∂ν, Integrable (fun ω ↦ H (u,ω)) μ ∧ (∫ ω, H (u,ω) ∂μ) = C) :
    (∫ ω, ∫ u, H (u,ω) ∂ν ∂μ) = ν.real univ * C := by
  have hI : Integrable H (ν.prod μ) := by
    refine (integrable_prod_iff hM.aestronglyMeasurable).mpr
      ⟨hSections.mono fun u hu ↦ hu.1,(integrable_const C).congr ?_⟩
    filter_upwards [hSections] with u hu
    simp only [Real.norm_of_nonneg (hH _)]
    exact hu.2.symm
  calc
    _ = ∫ p, H p ∂ν.prod μ := (integral_prod_symm H hI).symm
    _ = ∫ _u : U, C ∂ν := (integral_prod H hI).trans
      (integral_congr_ae (hSections.mono fun u hu ↦ hu.2))
    _ = _ := by rw [integral_const,smul_eq_mul]

/-- On a positive-time interval, the annealed Brownian partition is its
ordered-simplex volume times the common Gaussian exponential moment. -/
theorem integral_oyPartition_brownian (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (∫ ω, oyPartition β (oyBrownianLines ω) base k s t ∂oyBrownianLaw) =
      exp ((t-s)*β^2/2)*((t-s)^k/(k.factorial:ℝ)) := by
  let V : Measure (Fin k → ℝ) := volume.restrict (oyJumpSimplex k s t)
  let H (p : (Fin k → ℝ) × OYBrownianSample) :=
    exp (β*lineEnsemblePathWeight (oyBrownianLines p.2) base k (oyPathTimes s t p.1))
  let C := exp ((t-s)*β^2/2)
  have : IsFiniteMeasure V := by
    refine ⟨(Measure.restrict_apply_univ _).trans_lt ?_⟩
    exact (measure_mono (show oyJumpSimplex k s t ⊆ Set.pi univ fun _ ↦ Icc s t
      from fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i))).trans_lt
      ((isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := s) (b := t)).measure_lt_top)
  have hM : Measurable H := by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun u ω ↦ H (u,ω)) ?_ ?_
    · intro ω
      have h : Continuous (fun u : Fin k → ℝ ↦ (oyBrownianLines ω,oyPathTimes s t u)) :=
        continuous_const.prodMk (continuous_oyPathTimes s t)
      have hW : Continuous (fun u : Fin k → ℝ ↦
          lineEnsemblePathWeight (oyBrownianLines ω) base k (oyPathTimes s t u)) :=
        (continuous_lineEnsemblePathWeight base k).comp h
      change Continuous (fun u : Fin k → ℝ ↦
        exp (β*lineEnsemblePathWeight (oyBrownianLines ω) base k (oyPathTimes s t u)))
      exact continuous_exp.comp (hW.const_mul β)
    · intro u
      let A (j : Fin (k+1)) (ω : OYBrownianSample) :=
        oyBrownianLines ω (base+(k-j.val)) (oyPathTimes s t u j.succ) -
          oyBrownianLines ω (base+(k-j.val)) (oyPathTimes s t u j.castSucc)
      have hA (j : Fin (k+1)) : Measurable (A j) := by
        have h := (measurable_pi_apply (base+(k-j.val))).comp measurable_oyBrownianLines
        exact ((ContinuousMap.measurable_eval _).comp h).sub
          ((ContinuousMap.measurable_eval _).comp h)
      have hSum : Measurable (fun ω ↦ ∑ j, A j ω) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ hA j
      change Measurable (fun ω : OYBrownianSample ↦ exp (β*(∑ j, A j ω)))
      exact (hSum.const_mul β).exp
  have hU : ∀ᵐ u ∂V, u ∈ oyJumpSimplex k s t :=
    ae_restrict_mem ((isOpen_oyJumpSimplex k s t).measurableSet)
  have hB (u : Fin k → ℝ) (hu : u ∈ oyJumpSimplex k s t) :
      Integrable (fun ω ↦ H (u,ω)) oyBrownianLaw ∧
      (∫ ω, H (u,ω) ∂oyBrownianLaw) = C :=
    brownianPathWeight_moment β base k (s := s) (t := t) hs (u := oyPathTimes s t u)
      (oyPathTimes_mem_lineEnsembleJumpTimes hst hu)
  change (∫ ω, ∫ u, H (u,ω) ∂V ∂oyBrownianLaw) = _
  rw [integral_integral_of_constant_section V oyBrownianLaw hM (fun _ ↦ (exp_pos _).le)
    C (hU.mono fun u hu ↦ hB u hu)]
  change (volume.restrict (oyJumpSimplex k s t)).real univ*C = _
  rw [measureReal_restrict_apply_univ,volumeReal_oyJumpSimplex k hst.le,mul_comm]

end HalfSpaceKPZ.Polymer
