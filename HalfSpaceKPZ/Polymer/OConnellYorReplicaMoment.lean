module

public import HalfSpaceKPZ.Polymer.OConnellYorAnnealed
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Replica overlap of the finite Brownian O'Connell–Yor polymer -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- Length of the overlap of two time intervals with ordered endpoints. -/
@[expose] def oyIntervalOverlap (a b c d : ℝ) : ℝ := max 0 (min b d-max a c)

private theorem min_covariance_difference_eq_overlap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    min b d-min b c-min a d+min a c = oyIntervalOverlap a b c d := by
  unfold oyIntervalOverlap
  simp only [min_def,max_def]
  split_ifs <;> linarith

/-- Brownian increments have covariance given by the length of their common
time interval. Endpoints may coincide or the two intervals may be disjoint. -/
theorem covariance_brownian_replica_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d) :
    cov[B b-B a,B d-B c; μ] = oyIntervalOverlap a b c d := by
  have hL (u : ℝ≥0) : MemLp (B u) 2 μ := (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  rw [covariance_sub_sub (hL b) (hL a) (hL d) (hL c)]
  simp only [hB.covariance_eval,NNReal.coe_min]
  exact min_covariance_difference_eq_overlap hab hcd

/-- Two Brownian increments on one line have a joint exponential moment
with the overlap contribution appearing exactly once in the exponent. -/
theorem integral_exp_mul_brownian_replica_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d) (β : ℝ) :
    let W := B b-B a+(B d-B c)
    Integrable (fun ω ↦ exp (β*W ω)) μ ∧
      (∫ ω, exp (β*W ω) ∂μ) =
        exp (β^2*(((b:ℝ)-a+((d:ℝ)-c))/2+oyIntervalOverlap a b c d)) := by
  intro W
  classical
  let I : Finset ℝ≥0 := {a,b,c,d}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨b, by simp [I]⟩-ContinuousLinearMap.proj ⟨a, by simp [I]⟩+
      (ContinuousLinearMap.proj ⟨d, by simp [I]⟩-ContinuousLinearMap.proj ⟨c, by simp [I]⟩)
  have hG : HasGaussianLaw W μ := (hB.isGaussianProcess.hasGaussianLaw I).map L
  have hL (u : ℝ≥0) : MemLp (B u) 2 μ := (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hMean : (∫ ω, W ω ∂μ) = 0 := by
    change (∫ ω, ((B b-B a)+(B d-B c)) ω ∂μ) = 0
    simp only [Pi.add_apply]
    rw [integral_add (((hL b).sub (hL a)).integrable (by norm_num))
      (((hL d).sub (hL c)).integrable (by norm_num))]
    simp only [Pi.sub_apply]
    rw [integral_sub (hB.integrable_eval b) (hB.integrable_eval a),
      integral_sub (hB.integrable_eval d) (hB.integrable_eval c)]
    simp only [hB.integral_eval,sub_self,add_zero]
  have hV (s t : ℝ≥0) (hst : s ≤ t) : Var[B t-B s; μ] = (t:ℝ)-s := by
    rw [← covariance_self ((hL t).sub (hL s)).aemeasurable,
      covariance_brownian_replica_increments hB hst hst]
    have hN : 0 ≤ (t:ℝ)-s := sub_nonneg.mpr hst
    simp [oyIntervalOverlap,hN]
  have hVar : Var[W; μ] = (b:ℝ)-a+2*oyIntervalOverlap a b c d+((d:ℝ)-c) := by
    change Var[(B b-B a)+(B d-B c); μ] = _
    rw [variance_add ((hL b).sub (hL a)) ((hL d).sub (hL c)),hV _ _ hab,hV _ _ hcd,
      covariance_brownian_replica_increments hB hab hcd]
  have hLaw : HasLaw W (gaussianReal 0 (Var[W; μ]).toNNReal) μ :=
    ⟨hG.aemeasurable, by simpa only [hMean] using hG.map_eq_gaussianReal⟩
  refine ⟨hLaw.integrable_fun_comp (integrable_exp_mul_gaussianReal β),?_⟩
  change mgf W μ β = _
  rw [mgf_gaussianReal hLaw β, zero_mul, zero_add,
    Real.coe_toNNReal _ (variance_nonneg _ _),hVar]
  congr 1
  ring

/-- The two paths overlap precisely on each shared occupied line. -/
@[expose] def oyReplicaOverlap {k : ℕ} (u v : Fin (k+2) → ℝ) : ℝ :=
  ∑ j : Fin (k+1), oyIntervalOverlap (u j.castSucc) (u j.succ) (v j.castSucc) (v j.succ)

private theorem sum_oyPath_segmentLength {k : ℕ} {s t : ℝ} {u : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes k s t) :
    (∑ j : Fin (k+1), (u j.succ-u j.castSucc)) = t-s := by
  have h₁ := Fin.sum_univ_succ u
  have h₂ := Fin.sum_univ_castSucc u
  rw [hu.2.1] at h₁
  rw [hu.2.2] at h₂
  rw [Finset.sum_sub_distrib]
  linarith

theorem oyReplicaOverlap_bounds {k : ℕ} {s t : ℝ} {u v : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes k s t) :
    0 ≤ oyReplicaOverlap u v ∧ oyReplicaOverlap u v ≤ t-s := by
  refine ⟨sum_nonneg (fun _ _ ↦ le_max_left _ _),?_⟩
  rw [← sum_oyPath_segmentLength hu]
  apply sum_le_sum
  intro j _
  unfold oyIntervalOverlap
  exact max_le (sub_nonneg.mpr (hu.1 j.castSucc_le_succ))
    (sub_le_sub (min_le_left _ _) (le_max_left _ _))

/-- Averaging the two Brownian path weights with fixed jump times gives the
annealed centering and the exact path overlap. -/
theorem integral_exp_mul_oyReplicaPathWeights (β : ℝ) (base k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) {u v : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes k s t) (hv : v ∈ lineEnsembleJumpTimes k s t) :
    let W (ω : OYBrownianSample) := lineEnsemblePathWeight (oyBrownianLines ω) base k u+
      lineEnsemblePathWeight (oyBrownianLines ω) base k v
    Integrable (fun ω ↦ exp (β*W ω)) oyBrownianLaw ∧
      (∫ ω, exp (β*W ω) ∂oyBrownianLaw) = exp (β^2*(t-s+oyReplicaOverlap u v)) := by
  intro W
  let J (j : Fin (k+1)) := base+(k-j.val)
  let φ (j : Fin (k+1)) (p : BrownianPathPair) :=
    (twoSidedBrownianPath p (u j.succ)-twoSidedBrownianPath p (u j.castSucc))+
    (twoSidedBrownianPath p (v j.succ)-twoSidedBrownianPath p (v j.castSucc))
  let Y (j : Fin (k+1)) (ω : OYBrownianSample) := φ j (ω (J j))
  have hJ : Function.Injective J := by
    intro i j hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [J] at hij
    omega
  have mφ (j : Fin (k+1)) : Measurable (φ j) := by
    have h (a : ℝ) : Measurable (fun p : BrownianPathPair ↦ twoSidedBrownianPath p a) :=
      (ContinuousMap.measurable_eval _).comp measurable_twoSidedBrownianPath
    exact ((h _).sub (h _)).add ((h _).sub (h _))
  have hIndep : iIndepFun Y oyBrownianLaw := by
    have h₀ : iIndepFun (fun n (ω : OYBrownianSample) ↦ ω n) oyBrownianLaw :=
      iIndepFun_infinitePi (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
    exact (h₀.precomp hJ).comp φ mφ
  have hU (i : Fin (k+2)) : 0 ≤ u i := hs.trans (hu.2.1 ▸ hu.1 (Fin.zero_le i))
  have hV (i : Fin (k+2)) : 0 ≤ v i := hs.trans (hv.2.1 ▸ hv.1 (Fin.zero_le i))
  let A (j : Fin (k+1)) :=
    ((u j.succ-u j.castSucc+(v j.succ-v j.castSucc))/2)+
      oyIntervalOverlap (u j.castSucc) (u j.succ) (v j.castSucc) (v j.succ)
  have hM (j : Fin (k+1)) :
      Integrable (fun ω ↦ exp (β*Y j ω)) oyBrownianLaw ∧
      mgf (Y j) oyBrownianLaw β = exp (β^2*A j) := by
    have hl : HasLaw (fun ω : OYBrownianSample ↦ ω (J j)) brownianPathPairLaw oyBrownianLaw :=
      ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩
    have h₀ := integral_exp_mul_brownian_replica_increments
      isBrownianReal_twoSidedBrownianPath_nonneg.toIsPreBrownianReal
      (a := (u j.castSucc).toNNReal) (b := (u j.succ).toNNReal)
      (c := (v j.castSucc).toNNReal) (d := (v j.succ).toNNReal)
      (Real.toNNReal_mono (hu.1 j.castSucc_le_succ))
      (Real.toNNReal_mono (hv.1 j.castSucc_le_succ)) β
    have hφ : Integrable (fun p ↦ exp (β*φ j p)) brownianPathPairLaw ∧
        (∫ p, exp (β*φ j p) ∂brownianPathPairLaw) = exp (β^2*A j) := by
      simpa only [φ,A,Pi.sub_apply,Pi.add_apply,Real.coe_toNNReal _ (hU _),Real.coe_toNNReal _ (hV _)] using h₀
    exact ⟨hl.integrable_fun_comp hφ.1, (hl.integral_comp hφ.1.aestronglyMeasurable).trans hφ.2⟩
  have hSum : (∑ j, Y j) = W := by
    funext ω
    simp only [Y,φ,W,J,Finset.sum_apply,Finset.sum_add_distrib,lineEnsemblePathWeight,oyBrownianLines]
  have mY (j : Fin (k+1)) : Measurable (Y j) := (mφ j).comp (measurable_pi_apply _)
  rw [← hSum]
  refine ⟨hIndep.integrable_exp_mul_sum mY (fun j _ ↦ (hM j).1),?_⟩
  change mgf (∑ j, Y j) oyBrownianLaw β = _
  rw [hIndep.mgf_sum mY]
  simp_rw [fun j ↦ (hM j).2,← exp_sum,← Finset.mul_sum]
  congr 1
  unfold A
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_add_distrib,
    sum_oyPath_segmentLength hu,sum_oyPath_segmentLength hv]
  unfold oyReplicaOverlap
  ring

private abbrev OYReplicaTimes (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

private def oyReplicaBrownianWeight (β : ℝ) (base k : ℕ) (s t : ℝ)
    (p : OYReplicaTimes k × OYBrownianSample) : ℝ :=
  exp (β*(lineEnsemblePathWeight (oyBrownianLines p.2) base k (oyPathTimes s t p.1.1)+
    lineEnsemblePathWeight (oyBrownianLines p.2) base k (oyPathTimes s t p.1.2)))

private theorem measurable_oyReplicaBrownianWeight (β : ℝ) (base k : ℕ) (s t : ℝ) :
    Measurable (oyReplicaBrownianWeight β base k s t) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun uv ω ↦ oyReplicaBrownianWeight β base k s t (uv,ω)) ?_ ?_
  · intro ω
    have h₁ : Continuous (fun uv : OYReplicaTimes k ↦
        lineEnsemblePathWeight (oyBrownianLines ω) base k (oyPathTimes s t uv.1)) :=
      (continuous_lineEnsemblePathWeight base k).comp
        (continuous_const.prodMk ((continuous_oyPathTimes s t).comp continuous_fst))
    have h₂ : Continuous (fun uv : OYReplicaTimes k ↦
        lineEnsemblePathWeight (oyBrownianLines ω) base k (oyPathTimes s t uv.2)) :=
      (continuous_lineEnsemblePathWeight base k).comp
        (continuous_const.prodMk ((continuous_oyPathTimes s t).comp continuous_snd))
    exact continuous_exp.comp ((h₁.add h₂).const_mul β)
  · intro uv
    have hB : Measurable oyBrownianLines :=
      Measurable.of_eval fun n ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply n)
    have mW (u : Fin (k+2) → ℝ) :
        Measurable (fun ω ↦ lineEnsemblePathWeight (oyBrownianLines ω) base k u) := by
      unfold lineEnsemblePathWeight
      apply Finset.measurable_sum
      intro j _
      have hb := (measurable_pi_apply (base+(k-j.val))).comp hB
      exact ((ContinuousMap.measurable_eval _).comp hb).sub
        ((ContinuousMap.measurable_eval _).comp hb)
    exact (((mW (oyPathTimes s t uv.1)).add (mW (oyPathTimes s t uv.2))).const_mul β).exp

private theorem integrable_positive_replica_integral {U Ω : Type*}
    [MeasurableSpace U] [MeasurableSpace Ω] (ρ : Measure U) [IsFiniteMeasure ρ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (H : U × Ω → ℝ) (mH : Measurable H)
    (hH : ∀ p, 0 ≤ H p) (C : ℝ)
    (hM : ∀ᵐ u ∂ρ, Integrable (fun ω ↦ H (u,ω)) μ ∧ |∫ ω, H (u,ω) ∂μ| ≤ C) :
    Integrable H (ρ.prod μ) := by
  refine (integrable_prod_iff mH.aestronglyMeasurable).mpr
    ⟨hM.mono fun _ h ↦ h.1,(integrable_const C).mono'
      mH.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
  filter_upwards [hM] with u hu
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hH _)] using hu.2

private theorem integral_oyReplicaBrownianWeight (β : ℝ) (base k : ℕ)
    (s t : ℝ) (ω : OYBrownianSample) :
    let V : Measure (Fin k → ℝ) := volume.restrict (oyJumpSimplex k s t)
    (∫ uv, oyReplicaBrownianWeight β base k s t (uv,ω) ∂V.prod V) =
      (oyPartition β (oyBrownianLines ω) base k s t)^2 := by
  intro V
  let f (u : Fin k → ℝ) :=
    exp (β*lineEnsemblePathWeight (oyBrownianLines ω) base k (oyPathTimes s t u))
  have hF (uv : OYReplicaTimes k) :
      oyReplicaBrownianWeight β base k s t (uv,ω) = f uv.1*f uv.2 := by
    simp only [oyReplicaBrownianWeight,f,mul_add,exp_add]
  simp_rw [hF]
  rw [integral_prod_mul f f]
  exact (pow_two _).symm

set_option maxHeartbeats 400000 in
/-- The actual Brownian partition has a second moment given by the
two-simplex exponential overlap integral. All exchanges of expectation and
path integration are absolutely integrable. -/
theorem integral_sq_oyPartition_brownian (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    let V : Measure (Fin k → ℝ) := volume.restrict (oyJumpSimplex k s t)
    Integrable (fun ω ↦ (oyPartition β (oyBrownianLines ω) base k s t)^2) oyBrownianLaw ∧
      (∫ ω, (oyPartition β (oyBrownianLines ω) base k s t)^2 ∂oyBrownianLaw) =
        exp (β^2*(t-s))*(∫ uv, exp (β^2*
          oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2)) ∂V.prod V) := by
  intro V
  let U := V.prod V
  have instV : IsFiniteMeasure V := by
    refine ⟨(Measure.restrict_apply_univ _).trans_lt ?_⟩
    exact (measure_mono (show oyJumpSimplex k s t ⊆ Set.pi Set.univ fun _ ↦ Icc s t
      from fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i))).trans_lt
      ((isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc (a := s) (b := t)).measure_lt_top)
  have instU : IsFiniteMeasure U := by unfold U; infer_instance
  let H := oyReplicaBrownianWeight β base k s t
  let D (uv : OYReplicaTimes k) := oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2)
  have hU : ∀ᵐ uv ∂U, uv.1 ∈ oyJumpSimplex k s t ∧ uv.2 ∈ oyJumpSimplex k s t := by
    have hV : ∀ᵐ u ∂V, u ∈ oyJumpSimplex k s t := ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet
    exact ((Measure.quasiMeasurePreserving_fst (μ := V) (ν := V)).ae hV).and
      ((Measure.quasiMeasurePreserving_snd (μ := V) (ν := V)).ae hV)
  have hM : ∀ᵐ uv ∂U, Integrable (fun ω ↦ H (uv,ω)) oyBrownianLaw ∧
      (∫ ω, H (uv,ω) ∂oyBrownianLaw) = exp (β^2*(t-s+D uv)) := by
    filter_upwards [hU] with uv huv
    let u := oyPathTimes s t uv.1
    let v := oyPathTimes s t uv.2
    have hu : u ∈ lineEnsembleJumpTimes k s t := oyPathTimes_mem_lineEnsembleJumpTimes hst huv.1
    have hv : v ∈ lineEnsembleJumpTimes k s t := oyPathTimes_mem_lineEnsembleJumpTimes hst huv.2
    unfold H oyReplicaBrownianWeight D
    exact integral_exp_mul_oyReplicaPathWeights β base k hs (u := u) (v := v) hu hv
  have hI : Integrable H (U.prod oyBrownianLaw) := by
    apply integrable_positive_replica_integral U oyBrownianLaw H (measurable_oyReplicaBrownianWeight β base k s t)
      (fun _ ↦ exp_nonneg _) (exp (β^2*(2*(t-s))))
    filter_upwards [hM,hU] with uv hMu huv
    refine ⟨hMu.1,?_⟩
    have hD : D uv ≤ t-s :=
      (oyReplicaOverlap_bounds (v := oyPathTimes s t uv.2)
        (oyPathTimes_mem_lineEnsembleJumpTimes hst huv.1)).2
    rw [hMu.2,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β))
  have hP (ω : OYBrownianSample) :
      (∫ uv, H (uv,ω) ∂U) = (oyPartition β (oyBrownianLines ω) base k s t)^2 :=
    integral_oyReplicaBrownianWeight β base k s t ω
  refine ⟨hI.integral_prod_right.congr (ae_of_all _ hP),?_⟩
  simp_rw [← hP]
  have hSwap : (∫ ω, (∫ uv, H (uv,ω) ∂U) ∂oyBrownianLaw) =
      ∫ uv, (∫ ω, H (uv,ω) ∂oyBrownianLaw) ∂U :=
    (integral_prod_symm H hI).symm.trans (integral_prod H hI)
  rw [hSwap]
  have hInt : (∫ uv, (∫ ω, H (uv,ω) ∂oyBrownianLaw) ∂U) =
      ∫ uv, exp (β^2*(t-s))*exp (β^2*D uv) ∂U := by
    apply integral_congr_ae
    filter_upwards [hM] with uv huv
    rw [huv.2,mul_add,exp_add]
  rw [hInt,integral_const_mul]

end HalfSpaceKPZ.Polymer
