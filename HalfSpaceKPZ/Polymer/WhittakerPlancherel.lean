module

public import HalfSpaceKPZ.Polymer.WhittakerForwardEnvelope
public import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
public import HalfSpaceKPZ.Polymer.WhittakerGiventalBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Plancherel for logarithmic gRSK Whittaker transforms in all ranks -/

public section

open Finset MeasureTheory Real Filter Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem locally_envelope_bounded {n : ℕ} (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : GRSKAnchorDiag (n+1), ‖d‖ ≤ m →
      ‖grskImaginaryWhittaker (fun _ ↦ 0) d‖ ≤ C := by
  obtain ⟨c,k,hc,hk,hW⟩ := grskComplexSpectralAnchorWeight_integrable_and_growth n (fun _ ↦ 0)
  let C := c*exp (k*((n:ℝ)+1)*m)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro d hd
  have hD (i : Fin (n+1)) : |d i| ≤ m :=
    (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm d i).trans hd)
  have hS : (∑ i, |d i|) ≤ ((n:ℝ)+1)*m := by
    simpa using sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun i _ ↦ hD i)
  have hEq : grskImaginaryWhittaker (fun _ : Fin (n+1) ↦ 0) d =
      grskComplexWhittakerIntegral (fun _ ↦ 0) d := by simp [grskImaginaryWhittaker]
  rw [hEq,grskComplexWhittakerIntegral]
  refine (norm_integral_le_integral_norm _).trans ((hW d).2.trans ?_)
  unfold C
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hS hk).trans_eq (by ring))) hc

private theorem integrable_envelope_physicalCutoff {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (hH : MemLp H 2 volume) (m : ℕ) :
    Integrable (fun d ↦
      ‖(Metric.closedBall (0 : GRSKAnchorDiag (n+1)) (m:ℝ)).indicator H d‖ *
        ‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
  let S := Metric.closedBall (0 : GRSKAnchorDiag (n+1)) (m:ℝ)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hV : (volume : Measure (GRSKAnchorDiag (n+1))) S < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨C,hC,hB⟩ := locally_envelope_bounded (n := n) (m:ℝ)
  let W (d : GRSKAnchorDiag (n+1)) := ‖grskImaginaryWhittaker (fun _ ↦ 0) d‖
  have mW : Measurable W := by
    apply Measurable.norm
    change Measurable (Function.uncurry (grskImaginaryWhittaker (n := n)) ∘
      (fun d : GRSKAnchorDiag (n+1) ↦ ((0 : Fin (n+1) → ℝ),d)))
    exact measurable_uncurry_grskImaginaryWhittaker.comp (measurable_const.prodMk measurable_id)
  have hI : MemLp (S.indicator W) 2 volume := by
    refine (memLp_indicator_const 2 hS.nullMeasurableSet C (Or.inr hV.ne)).mono'
      (mW.indicator hS).aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
    by_cases hd : d ∈ S
    · rw [indicator_of_mem hd,indicator_of_mem hd,Real.norm_of_nonneg (norm_nonneg _)]
      exact hB d (by simpa [S,Metric.mem_closedBall,dist_zero_right] using hd)
    · simp [hd]
  refine (hH.norm.integrable_mul hI).congr (ae_of_all _ fun d ↦ ?_)
  by_cases hd : d ∈ S <;> simp [S, W, hd]

private theorem grskWhittakerTransform_ae_congr {n : ℕ} {F G : GRSKAnchorDiag (n+1) → ℂ}
    (hfg : F =ᵐ[volume] G) : grskWhittakerTransform F = grskWhittakerTransform G := by
  funext ξ
  exact integral_congr_ae (hfg.mono fun d h ↦ by dsimp only; rw [h])

private theorem grskWhittakerTransform_add {n : ℕ} {F G : GRSKAnchorDiag (n+1) → ℂ}
    (ξ : Fin (n+1) → ℝ)
    (hF : Integrable (fun d ↦ F d * conj (grskImaginaryWhittaker ξ d)))
    (hG : Integrable (fun d ↦ G d * conj (grskImaginaryWhittaker ξ d))) :
    grskWhittakerTransform (F+G) ξ = grskWhittakerTransform F ξ + grskWhittakerTransform G ξ := by
  simp only [grskWhittakerTransform,Pi.add_apply,add_mul]
  exact integral_add hF hG

private theorem grskWhittakerTransform_smul {n : ℕ} {F : GRSKAnchorDiag (n+1) → ℂ}
    (ξ : Fin (n+1) → ℝ) (c : ℂ) :
    grskWhittakerTransform (c • F) ξ = c • grskWhittakerTransform F ξ := by
  simp only [grskWhittakerTransform,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

private theorem integrable_of_grskWhittakerEnvelope {n : ℕ} {F : GRSKAnchorDiag (n+1) → ℂ}
    (mF : Measurable F)
    (hFE : Integrable (fun d ↦ ‖F d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖))
    (ξ : Fin (n+1) → ℝ) : Integrable (fun d ↦ F d * conj (grskImaginaryWhittaker ξ d)) := by
  let B (d : GRSKAnchorDiag (n+1)) := F d * conj (grskImaginaryWhittaker ξ d)
  have mK : Measurable (grskImaginaryWhittaker ξ) := by
    change Measurable (Function.uncurry (grskImaginaryWhittaker (n := n)) ∘
      (fun d : GRSKAnchorDiag (n+1) ↦ (ξ,d)))
    exact measurable_uncurry_grskImaginaryWhittaker.comp (measurable_const.prodMk measurable_id)
  have mB : Measurable B := mF.mul (Complex.continuous_conj.measurable.comp mK)
  change Integrable B
  refine hFE.mono' mB.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
  dsimp only [B]
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_grskImaginaryWhittaker_le_zero _ _) (norm_nonneg _)

private theorem tendsto_toLp_physicalCutoff {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume) :
    let S (m : ℕ) := Metric.closedBall (0 : GRSKAnchorDiag (n+1)) (m:ℝ)
    let R (m : ℕ) := (S m).indicator H
    let hR (m : ℕ) : MemLp (R m) 2 volume :=
      hH.indicator Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
    Tendsto (fun m ↦ (hR m).toLp (R m)) atTop (𝓝 (hH.toLp H)) := by
  intro S R hR
  have hMeas (m : ℕ) : Measurable (R m - H) := (mH.indicator Metric.isClosed_closedBall.measurableSet).sub mH
  have hD (m : ℕ) (d : GRSKAnchorDiag (n+1)) : ‖(R m-H) d‖ ^ 2 ≤ ‖H d‖ ^ 2 := by
    by_cases hd : d ∈ S m <;> simp [R,hd]
  have hI := (memLp_two_iff_integrable_sq_norm mH.aestronglyMeasurable).mp hH
  have hL (d : GRSKAnchorDiag (n+1)) : ∀ᶠ m : ℕ in atTop, R m d = H d := by
    obtain ⟨M,hM⟩ := exists_nat_ge ‖d‖
    filter_upwards [eventually_ge_atTop M] with m hm
    have hd : d ∈ S m := by
      simpa only [S,Metric.mem_closedBall,dist_zero_right] using (hM.trans (Nat.cast_le.mpr hm))
    exact indicator_of_mem hd _
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (GRSKAnchorDiag (n+1))))
    (F := fun m d ↦ ‖(R m-H) d‖ ^ 2) (f := fun _ ↦ (0:ℝ)) (fun d ↦ ‖H d‖ ^ 2)
    (Eventually.of_forall fun m ↦ ((hMeas m).norm.pow_const _).aestronglyMeasurable)
    (Eventually.of_forall fun m ↦ ae_of_all _ fun d ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD m d) hI
    (ae_of_all _ fun d ↦ tendsto_const_nhds.congr' ((hL d).mono fun m hm ↦ by simp [hm]))
  simp only [integral_zero] at h
  have hSq (m : ℕ) : ‖(hR m).toLp (R m) - hH.toLp H‖ ^ 2 = ∫ d, ‖(R m - H) d‖ ^ 2 := by
    rw [← MemLp.toLp_sub (hR m) hH]
    exact norm_sq_toLp_eq_integral _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun m : ℕ ↦ sqrt (∫ d, ‖(R m-H) d‖^2)) atTop (𝓝 (sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hForm (m : ℕ) : sqrt (∫ d, ‖(R m-H) d‖^2) =
      ‖(hR m).toLp (R m) - hH.toLp H‖ := by
    rw [← hSq,Real.sqrt_sq (norm_nonneg _)]
  simpa only [hForm,Real.sqrt_zero] using ht

private theorem memLp_grskWhittakerTransform_and_norm {n : ℕ}
    (hDense : DenseRange (whittakerPacketToLp (n := n))) {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume)
    (hDom : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ H d * conj (grskImaginaryWhittaker ξ d))) :
    ∃ h : MemLp (fun x : WhittakerSpectrum n ↦ grskWhittakerTransform H x.ofLp)
        2 (whittakerEuclideanMeasure n), ‖h.toLp _‖ = ‖hH.toLp H‖ := by
  let S (m : ℕ) := Metric.closedBall (0 : GRSKAnchorDiag (n+1)) (m:ℝ)
  let R (m : ℕ) := (S m).indicator H
  have mR (m : ℕ) : Measurable (R m) := mH.indicator Metric.isClosed_closedBall.measurableSet
  have hR (m : ℕ) : MemLp (R m) 2 volume := hH.indicator Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hE (m : ℕ) : Integrable (fun d ↦ ‖R m d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) :=
    integrable_envelope_physicalCutoff hH m
  let T (m : ℕ) (x : WhittakerSpectrum n) := grskWhittakerTransform (R m) x.ofLp
  choose hT hNorm using fun m ↦ memLp_grskWhittakerTransform_and_norm_of_envelope hDense (mR m) (hR m) (hE m)
  let A (m : ℕ) := (hR m).toLp (R m)
  let B (m : ℕ) : Lp ℂ 2 (whittakerEuclideanMeasure n) := (hT m).toLp (T m)
  have hAc : Tendsto A atTop (𝓝 (hH.toLp H)) := tendsto_toLp_physicalCutoff mH hH
  have hEsub (a b : ℕ) : Integrable (fun d ↦ ‖(R a - R b) d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    refine ((hE a).add (hE b)).mono' ?_ (ae_of_all _ fun d ↦ ?_)
    · have mK : Measurable (grskImaginaryWhittaker (fun _ : Fin (n+1) ↦ 0)) := by
        change Measurable (Function.uncurry (grskImaginaryWhittaker (n := n)) ∘
          (fun d : GRSKAnchorDiag (n+1) ↦ ((0 : Fin (n+1) → ℝ),d)))
        exact measurable_uncurry_grskImaginaryWhittaker.comp (measurable_const.prodMk measurable_id)
      exact (((mR a).sub (mR b)).norm.mul mK.norm).aestronglyMeasurable
    dsimp only [Pi.add_apply,Pi.sub_apply]
    rw [← add_mul,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (norm_sub_le (R a d) (R b d))
      (norm_nonneg (grskImaginaryWhittaker (fun _ ↦ 0) d))
  have hDist (a b : ℕ) : dist (B a) (B b) = dist (A a) (A b) := by
    obtain ⟨hTsub,hN⟩ := memLp_grskWhittakerTransform_and_norm_of_envelope hDense
      ((mR a).sub (mR b)) ((hR a).sub (hR b)) (hEsub a b)
    have he (x : WhittakerSpectrum n) :
        grskWhittakerTransform (R a-R b) x.ofLp = T a x - T b x := by
      unfold T grskWhittakerTransform
      simpa only [Pi.sub_apply,sub_mul,grskImaginaryWhittaker] using integral_sub
        (integrable_of_grskWhittakerEnvelope (mR a) (hE a) x.ofLp)
        (integrable_of_grskWhittakerEnvelope (mR b) (hE b) x.ofLp)
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(hT a).toLp (T a) - (hT b).toLp (T b)‖ = ‖A a-A b‖
    rw [← MemLp.toLp_sub (hT a) (hT b)]
    have hd : hTsub.toLp _ = (MemLp.sub (hT a) (hT b)).toLp (T a - T b) :=
      (MemLp.toLp_eq_toLp_iff hTsub ((hT a).sub (hT b))).mpr (ae_of_all _ he)
    rw [← hd,hN,MemLp.toLp_sub]
  have hBC : CauchySeq B := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hAc.cauchySeq ε hε
    exact ⟨N,fun a ha b hb ↦ (hDist a b).trans_lt (hN a ha b hb)⟩
  obtain ⟨g,hG⟩ := cauchySeq_tendsto_of_complete hBC
  have hNormG : ‖g‖ = ‖hH.toLp H‖ := by
    have ht := hAc.norm
    have he (m : ℕ) : ‖B m‖ = ‖A m‖ := hNorm m
    simp_rw [← he] at ht
    exact tendsto_nhds_unique hG.norm ht
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  have hMP := (measurePreserving_whittakerEuclideanCoordinates n).symm e
  have hEv := hMP.quasiMeasurePreserving.ae hDom
  obtain ⟨u,hu,hSub⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hBf : ∀ᵐ x ∂whittakerEuclideanMeasure n, ∀ m, B m x = T m x :=
    ae_all_iff.mpr fun m ↦ (hT m).coeFn_toLp
  have hAe : ⇑g =ᵐ[whittakerEuclideanMeasure n] fun x ↦ grskWhittakerTransform H x.ofLp := by
    filter_upwards [hEv,hSub,hBf] with x hD hL hB
    have hD' : Integrable (fun d ↦ H d*conj (grskImaginaryWhittaker x.ofLp d)) := hD
    have hLim : Tendsto (fun m ↦ T m x) atTop (𝓝 (grskWhittakerTransform H x.ofLp)) := by
      let J (d : GRSKAnchorDiag (n+1)) := H d * conj (grskImaginaryWhittaker x.ofLp d)
      unfold T grskWhittakerTransform
      change Tendsto (fun m ↦ ∫ d, R m d * conj (grskImaginaryWhittaker x.ofLp d))
        atTop (𝓝 (∫ d, J d))
      have he (m : ℕ) (d : GRSKAnchorDiag (n+1)) :
          R m d * conj (grskImaginaryWhittaker x.ofLp d) = (S m).indicator J d := by
        by_cases hd : d ∈ S m <;> simp [R,J,hd]
      simp_rw [he]
      refine tendsto_integral_filter_of_dominated_convergence (fun d ↦ ‖J d‖)
        (Eventually.of_forall fun m ↦ (hD'.indicator Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
        (Eventually.of_forall fun m ↦ ae_of_all _ fun d ↦ ?_) hD'.norm (ae_of_all _ fun d ↦ ?_)
      · by_cases hd : d ∈ S m <;> simp [hd]
      · obtain ⟨M,hM⟩ := exists_nat_ge ‖d‖
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun m hm ↦ ?_)
        have hd : d ∈ S m := by
          simpa only [S,Metric.mem_closedBall,dist_zero_right] using (hM.trans (Nat.cast_le.mpr hm))
        exact (indicator_of_mem hd _).symm
    simp_rw [hB] at hL
    exact tendsto_nhds_unique hL (hLim.comp hu.tendsto_atTop)
  have hg := (memLp_congr_ae hAe).mp (Lp.memLp g)
  exact ⟨hg, (congrArg norm (Lp.ext (hg.coeFn_toLp.trans hAe.symm))).trans hNormG⟩

/-- Physical density of the normalized smooth packet range gives the
full forward Plancherel identity on its stated absolute-integral domain. -/
theorem grskWhittakerPlancherel_of_denseRange {n : ℕ}
    (hDense : DenseRange (whittakerPacketToLp (n := n))) : GRSKWhittakerPlancherel n := by
  intro F G hF hG hDom
  let F₀ := hF.aestronglyMeasurable.mk F
  let G₀ := hG.aestronglyMeasurable.mk G
  have mF : Measurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have mG : Measurable G₀ := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hFE : F =ᵐ[volume] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hGE : G =ᵐ[volume] G₀ := hG.aestronglyMeasurable.ae_eq_mk
  have hF₀ : MemLp F₀ 2 volume := (memLp_congr_ae hFE).mp hF
  have hG₀ : MemLp G₀ 2 volume := (memLp_congr_ae hGE).mp hG
  have hEqI : (∫ d, F d * conj (G d)) = ∫ d, F₀ d * conj (G₀ d) := by
    refine integral_congr_ae ?_
    filter_upwards [hFE,hGE] with d hf hg
    simp only [hf,hg]
  rw [hEqI,grskWhittakerTransform_ae_congr hFE,grskWhittakerTransform_ae_congr hGE]
  have hDomF : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ F₀ d * conj (grskImaginaryWhittaker ξ d)) :=
    hDom.mono fun ξ hξ ↦ hξ.1.congr (hFE.mono fun d hd ↦ by simp only [grskImaginaryWhittaker,hd])
  have hDomG : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ G₀ d * conj (grskImaginaryWhittaker ξ d)) :=
    hDom.mono fun ξ hξ ↦ hξ.2.congr (hGE.mono fun d hd ↦ by simp only [grskImaginaryWhittaker,hd])
  obtain ⟨hP,_⟩ := memLp_grskWhittakerTransform_and_norm hDense mF hF₀ hDomF
  obtain ⟨hQ,_⟩ := memLp_grskWhittakerTransform_and_norm hDense mG hG₀ hDomG
  let PF (x : WhittakerSpectrum n) := grskWhittakerTransform F₀ x.ofLp
  let PG (x : WhittakerSpectrum n) := grskWhittakerTransform G₀ x.ofLp
  let FF := hF₀.toLp F₀
  let GG := hG₀.toLp G₀
  let PP := hP.toLp PF
  let QQ := hQ.toLp PG
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  have hME := (measurePreserving_whittakerEuclideanCoordinates n).symm e
  rw [← hME.integral_comp' (fun ξ ↦ grskWhittakerTransform F₀ ξ * conj (grskWhittakerTransform G₀ ξ)),
    pairing_eq_Lp_inner hF₀ hG₀]
  change ⟪GG,FF⟫_ℂ = ∫ x, PF x * conj (PG x) ∂whittakerEuclideanMeasure n
  rw [pairing_eq_Lp_inner hP hQ]
  have hN (c : ℂ) : ‖GG+c • FF‖ = ‖QQ+c • PP‖ := by
    have mC : Measurable (G₀ + c • F₀) := mG.add (mF.const_smul c)
    have hC : MemLp (G₀ + c • F₀) 2 volume := hG₀.add (hF₀.const_smul c)
    have hDomC : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
        Integrable (fun d ↦ (G₀+c • F₀) d * conj (grskImaginaryWhittaker ξ d)) := by
      filter_upwards [hDomF,hDomG] with ξ hf hg
      have he (d : GRSKAnchorDiag (n+1)) :
          (G₀+c • F₀) d * conj (grskImaginaryWhittaker ξ d) =
            G₀ d * conj (grskImaginaryWhittaker ξ d) + c * (F₀ d * conj (grskImaginaryWhittaker ξ d)) := by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
      simp_rw [he]
      exact hg.add (hf.const_mul c)
    obtain ⟨hS,hNS⟩ := memLp_grskWhittakerTransform_and_norm hDense mC hC hDomC
    have he : (fun x : WhittakerSpectrum n ↦ grskWhittakerTransform (G₀+c • F₀) x.ofLp)
        =ᵐ[whittakerEuclideanMeasure n] PG+c • PF := by
      filter_upwards [hME.quasiMeasurePreserving.ae hDomF,hME.quasiMeasurePreserving.ae hDomG]
        with x hf hg
      have hf' : Integrable (fun d ↦ (c • F₀) d * conj (grskImaginaryWhittaker x.ofLp d)) := by
        change Integrable (fun d ↦ (c * F₀ d) * conj (grskImaginaryWhittaker x.ofLp d))
        simp only [mul_assoc]
        exact hf.const_mul c
      change grskWhittakerTransform (G₀+c • F₀) x.ofLp = PG x+c * PF x
      rw [grskWhittakerTransform_add x.ofLp hg hf',grskWhittakerTransform_smul]
      rfl
    have hSpec : hS.toLp _ = (hQ.add (hP.const_smul c)).toLp (PG+c • PF) :=
      (MemLp.toLp_eq_toLp_iff _ _).mpr he
    rw [hSpec,MemLp.toLp_add hQ (hP.const_smul c),MemLp.toLp_const_smul c hP,
      MemLp.toLp_add hG₀ (hF₀.const_smul c),MemLp.toLp_const_smul c hF₀] at hNS
    exact hNS.symm
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
  have hMinus : ‖GG-FF‖ = ‖QQ-PP‖ := by simpa [sub_eq_add_neg] using hN (-1)
  have hMinusI : ‖GG-Complex.I • FF‖ = ‖QQ-Complex.I • PP‖ := by simpa [sub_eq_add_neg] using hN (-Complex.I)
  have hPlus : ‖GG+FF‖ = ‖QQ+PP‖ := by simpa only [one_smul] using hN 1
  change (((‖GG+FF‖:ℂ)^2-(‖GG-FF‖:ℂ)^2)+
      ((‖GG-Complex.I • FF‖:ℂ)^2-(‖GG+Complex.I • FF‖:ℂ)^2)*Complex.I)/4 = _
  rw [hPlus,hMinus,hMinusI,hN Complex.I]
  rfl

/-- The logarithmic gRSK Whittaker transform satisfies Plancherel in every rank. -/
theorem grskWhittakerPlancherel (n : ℕ) : GRSKWhittakerPlancherel n := by
  induction n with
  | zero => exact grskWhittakerPlancherel_rankOne
  | succ n ih =>
    exact grskWhittakerPlancherel_of_denseRange
      (denseRange_whittakerPacketToLp_of_density (topologicalClosure_span_whittakerSmoothPacketSet_eq_top ih))

end HalfSpaceKPZ.Polymer
