module

public import HalfSpaceKPZ.Polymer.FullSpaceRayDirichlet
public import HalfSpaceKPZ.Polymer.DirichletSpatialNoiseIndependence
public import HalfSpaceKPZ.Polymer.ApproximateIndependentBlocks
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Asymptotic independence for separated blocks of narrow-wedge heights -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem indepFun_dirichletRayHeight_blocks
    {I J : Type*} [Fintype I] [Fintype J]
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    {T δ d : ℝ} (hT : 0 < T) (hδ₀ : 0 < δ) (hδ : δ < 1) (hd : 0 < d)
    (x : I → ℝ) (y : J → ℝ) (hGap : ∀ i j, d ≤ y j - x i) :
    let z := δ*landscapeSHESpatialScale T*d/3
    let hz : 0 ≤ z := (div_pos (mul_pos (mul_pos hδ₀ (landscapeSHESpatialScale_pos hT)) hd)
      (by norm_num)).le
    IndepFun (fun ω i ↦ dirichletRayHeight D hT hδ hz (by norm_num : (-1:ℝ)^2=1) (x i) ω)
      (fun ω j ↦ dirichletRayHeight D hT hδ hz (by norm_num : (1:ℝ)^2=1) (y j) ω)
      whiteNoiseLaw := by
  intro z hz
  let σ := landscapeSHESpatialScale T
  let s := δ*T
  let v (p : ℝ) := σ*p/T
  let g (a : ℝ) := (log a+(T-s)/24)/landscapeSHEInverseTemperature T
  let a : SHEEndpointDomain (Ici 0) :=
    ⟨((z,s),(z,T)),hz,hz,rayDirichlet_cut_time_lt hT hδ⟩
  let e (i : I) := rayDirichletCoordinates (-1) T (x i) z
  let f (j : J) := rayDirichletCoordinates 1 T (y j) z
  have hεL : (-1:ℝ)^2=1 := by norm_num
  have hεR : (1:ℝ)^2=1 := by norm_num
  have he (i : I) : MeasurePreserving (e i) volume volume :=
    measurePreserving_rayDirichletCoordinates hεL T (x i) z
  have hf (j : J) : MeasurePreserving (f j) volume volume :=
    measurePreserving_rayDirichletCoordinates hεR T (y j) z
  have hdis (i : I) (j : J) :
      Disjoint (e i ⁻¹' (Ici 0 ×ˢ Ioo s T)) (f j ⁻¹' (Ici 0 ×ˢ Ioo s T)) := by
    rw [Set.disjoint_left]
    intro w hwL hwR
    have hw : s < w.2 := hwL.2.1
    have hL : 0 ≤ -w.1 + v (x i)*w.2 + z := by
      simpa only [e,rayDirichletCoordinates,spatialAffineOnTime,neg_one_mul,neg_neg,one_mul]
        using (show 0 ≤ (e i w).1 from hwL.1)
    have hR : 0 ≤ w.1 - v (y j)*w.2 + z := by
      simpa only [f,rayDirichletCoordinates,spatialAffineOnTime,one_mul,neg_mul,sub_eq_add_neg]
        using (show 0 ≤ (f j w).1 from hwR.1)
    have hc : 0 < σ/T := div_pos (landscapeSHESpatialScale_pos hT) hT
    have hV : (σ/T)*d ≤ v (y j)-v (x i) := by
      calc
        _ ≤ (σ/T)*(y j - x i) := mul_le_mul_of_nonneg_left (hGap i j) hc.le
        _ = _ := by unfold v; ring
    have hs : 0 ≤ s := (mul_pos hδ₀ hT).le
    have hW₀ : 0 ≤ w.2 := hs.trans hw.le
    have hOrder : ((σ/T)*d)*s ≤ (v (y j)-v (x i))*w.2 :=
      (mul_le_mul_of_nonneg_left hw.le (mul_pos hc hd).le).trans
        (mul_le_mul_of_nonneg_right hV hW₀)
    have hSeparation : 2*z < ((σ/T)*d)*s := by
      have hEq : ((σ/T)*d)*s = 3*z := by
        dsimp only [s,z,σ]
        field_simp [hT.ne']
      rw [hEq]
      have hz' : 0 < z := div_pos (mul_pos (mul_pos hδ₀ (landscapeSHESpatialScale_pos hT)) hd)
        (by norm_num)
      linarith only [hz']
    linarith only [hOrder,hSeparation,hL,hR,
      show (v (y j)-v (x i))*w.2 = v (y j)*w.2-v (x i)*w.2 from sub_mul _ _ _]
  have hI := indepFun_reindex_dirichlet_blocks_of_disjoint D (fun _ ↦ a) (fun _ ↦ a)
    e f he hf (fun _ _ ↦ (add_zero _).symm) (fun _ _ ↦ (add_zero _).symm) hdis
  have mg : Measurable g := (measurable_log.add_const _).div_const _
  exact hI.comp (Measurable.of_eval fun i ↦ mg.comp (measurable_pi_apply i))
    (Measurable.of_eval fun j ↦ mg.comp (measurable_pi_apply j))

private theorem le_dist_pi_iff {K : Type*} [Fintype K] (x y : K → ℝ) {r : ℝ} (hr : 0 < r) :
    r ≤ dist x y ↔ ∃ i, r ≤ dist (x i) (y i) := by
  simp only [← not_lt,dist_pi_lt_iff hr,not_forall]

private theorem measureReal_pair_pi_dist_le {I J Ω : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X X' : Ω → I → ℝ) (Y Y' : Ω → J → ℝ) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | r ≤ dist (X ω,Y ω) (X' ω,Y' ω)} ≤
      (∑ i, μ.real {ω | r ≤ dist (X ω i) (X' ω i)}) +
        ∑ j, μ.real {ω | r ≤ dist (Y ω j) (Y' ω j)} := by
  rw [show {ω | r ≤ dist (X ω,Y ω) (X' ω,Y' ω)} =
      (⋃ i, {ω | r ≤ dist (X ω i) (X' ω i)}) ∪ (⋃ j, {ω | r ≤ dist (Y ω j) (Y' ω j)}) by
        ext ω
        simp only [Prod.dist_eq,le_max_iff,le_dist_pi_iff _ _ hr,mem_ofPred_eq,mem_union,mem_iUnion]]
  exact (measureReal_union_le _ _).trans
    (add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _))

/-- Two blocks with every right target at diverging scaled distance from
every left target admit independent approximations with arbitrarily small
coupling error. Each block retains its own joint internal law in the limit. -/
theorem eventually_fullSHEParabolicHeight_blocks_approx_indep_of_divergingGap
    {I J : Type*} [Fintype I] [Fintype J]
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T d : ℕ → ℝ) (x : ℕ → I → ℝ) (y : ℕ → J → ℝ)
    (hT : ∀ N, 0 < T N) (hd : ∀ N, 0 < d N) (hScale : Tendsto T atTop atTop)
    (hFar : Tendsto d atTop atTop) (hGap : ∀ N i j, d N ≤ y N j - x N i)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ N in atTop,
      ∃ (A : (NoiseTests → ℝ) → I → ℝ) (B : (NoiseTests → ℝ) → J → ℝ),
        Measurable A ∧ Measurable B ∧ IndepFun A B whiteNoiseLaw ∧
        whiteNoiseLaw.real {ω | r ≤ dist (A ω,B ω)
          ((fun i ↦ fullSHEParabolicHeightAfterCut F (hT N) 0 (x N i) zero_lt_one ω),
            (fun j ↦ fullSHEParabolicHeightAfterCut F (hT N) 0 (y N j) zero_lt_one ω))} ≤ ε := by
  obtain ⟨D,mD,_,_⟩ := nonempty_continuousSHEVersion_dirichlet.some.exists_jointlyMeasurable
  let q := ε/(2*((Fintype.card I:ℝ)+(Fintype.card J:ℝ)+1))
  have hq : 0 < q := by unfold q; positivity
  let a (j : ℕ) : ℝ := (1/2)*(1/((j:ℝ)+1))
  have ha₀ (j : ℕ) : 0 < a j := by unfold a; positivity
  have ha (j : ℕ) : a j < 1 := by
    unfold a
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have haLim : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/2:ℝ)
  obtain ⟨k,hk⟩ := (eventually_measure_fullSHEParabolicHeight_startCut_le_of_crossoverLaw
    F mF hLaw T hT hScale a ha haLim (half_pos hr) (ENNReal.ofReal_pos.mpr hq)).exists
  let δ := a k
  have hδ₀ : 0 < δ := ha₀ k
  have hδ : δ < 1 := ha k
  let σ (N : ℕ) := landscapeSHESpatialScale (T N)
  let z (N : ℕ) := δ*σ N*d N/3
  have hz N : 0 < z N := div_pos (mul_pos (mul_pos hδ₀ (landscapeSHESpatialScale_pos (hT N))) (hd N))
    (by norm_num)
  have hRatio : Tendsto (fun N ↦ z N / (T N-δ*T N)^(2/3:ℝ)) atTop atTop := by
    have hEq (N : ℕ) : z N / (T N-δ*T N)^(2/3:ℝ) =
        (δ*2^(1/3:ℝ)/(3*(1-δ)^(2/3:ℝ)))*d N := by
      rw [show T N-δ*T N=T N*(1-δ) by ring,mul_rpow (hT N).le (sub_pos.mpr hδ).le]
      dsimp only [z,σ,landscapeSHESpatialScale]
      field_simp [(rpow_pos_of_pos (hT N) (2/3:ℝ)).ne',
        (rpow_pos_of_pos (sub_pos.mpr hδ) (2/3:ℝ)).ne']
    simpa only [hEq] using hFar.const_mul_atTop (show 0 < δ*2^(1/3:ℝ)/(3*(1-δ)^(2/3:ℝ)) by positivity)
  have hCtl (p : ℕ → I ⊕ J → ℝ) {e : ℝ} (he : e^2=1) :
      ∀ᶠ N in atTop, ∀ i, whiteNoiseLaw.real {ω | r ≤ dist
        (dirichletRayHeight D (hT N) hδ (hz N).le he (p N i) ω)
        (fullSHEParabolicHeightAfterCut F (hT N) 0 (p N i) zero_lt_one ω)} ≤ 2*q := by
    apply (Filter.eventually_all).mpr
    intro i
    have hCutDiff := tendstoInMeasure_dirichletRayHeight_sub_cut_of_crossoverLaw
      D F mD mF hLaw T (fun N ↦ p N i) z hT hz hScale hδ he hRatio
    have h := (tendstoInMeasure_iff_measureReal_dist.mp hCutDiff) (r/2) (half_pos hr)
    filter_upwards [h.eventually_le_const hq] with N hN
    let A : (NoiseTests → ℝ) → ℝ := dirichletRayHeight D (hT N) hδ (hz N).le he (p N i)
    let C : (NoiseTests → ℝ) → ℝ :=
      fullSHEParabolicHeightAfterCut F (hT N) δ (p N i) hδ
    let B : (NoiseTests → ℝ) → ℝ :=
      fullSHEParabolicHeightAfterCut F (hT N) 0 (p N i) zero_lt_one
    let U : Set (NoiseTests → ℝ) := {ω | r/2 ≤ dist (A ω) (C ω)}
    let V : Set (NoiseTests → ℝ) := {ω | r/2 ≤ dist (C ω) (B ω)}
    have hu : whiteNoiseLaw.real U ≤ q := by
      simpa only [U,A,C,Real.dist_eq,sub_zero] using hN
    have hv : whiteNoiseLaw.real V ≤ q :=
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
        (hk N (p N i))).trans_eq (ENNReal.toReal_ofReal hq.le)
    have hsub : {ω | r ≤ dist (A ω) (B ω)} ⊆ U ∪ V := by
      intro ω hw
      by_contra hh
      have hh₁ : dist (A ω) (C ω) < r/2 :=
        lt_of_not_ge fun hu' ↦ hh (Or.inl hu')
      have hh₂ : dist (C ω) (B ω) < r/2 :=
        lt_of_not_ge fun hv' ↦ hh (Or.inr hv')
      have hw' : r ≤ dist (A ω) (B ω) := hw
      linarith only [hw',hh₁,hh₂,dist_triangle (A ω) (C ω) (B ω)]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith only [hu,hv]))
  have heL : (-1:ℝ)^2=1 := by norm_num
  have heR : (1:ℝ)^2=1 := by norm_num
  let p (N : ℕ) : I ⊕ J → ℝ := Sum.elim (x N) (y N)
  filter_upwards [hCtl p heL,hCtl p heR] with N hLeft hRight
  let A (ω : NoiseTests → ℝ) (i : I) := dirichletRayHeight D (hT N) hδ (hz N).le heL (x N i) ω
  let B (ω : NoiseTests → ℝ) (j : J) := dirichletRayHeight D (hT N) hδ (hz N).le heR (y N j) ω
  refine ⟨A,B,Measurable.of_eval (fun i ↦ measurable_dirichletRayHeight D mD (hT N) hδ (hz N).le heL (x N i)),
    Measurable.of_eval (fun j ↦ measurable_dirichletRayHeight D mD (hT N) hδ (hz N).le heR (y N j)),
    indepFun_dirichletRayHeight_blocks D (hT N) hδ₀ hδ (hd N) (x N) (y N) (hGap N),?_⟩
  refine (measureReal_pair_pi_dist_le _ _ _ _ hr).trans ?_
  have hSumL := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hLeft (Sum.inl i))
  have hSumR := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hRight (Sum.inr j))
  refine (add_le_add hSumL hSumR).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hq' : (2*((Fintype.card I:ℝ)+(Fintype.card J:ℝ)+1))*q = ε := by
    unfold q
    field_simp
  linarith only [hq',hq]

/-- If the two moving blocks have marginal weak limits, every divergent
separation forces their joint weak limit to be the product. -/
theorem tendstoInDistribution_fullSHEParabolicHeight_blocks_of_divergingGap
    {I J Ω₁ Ω₂ : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} [IsProbabilityMeasure ν₁] {ν₂ : Measure Ω₂} [IsProbabilityMeasure ν₂]
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T d : ℕ → ℝ) (x : ℕ → I → ℝ) (y : ℕ → J → ℝ)
    (hT : ∀ N, 0 < T N) (hd : ∀ N, 0 < d N) (hScale : Tendsto T atTop atTop)
    (hFar : Tendsto d atTop atTop) (hGap : ∀ N i j, d N ≤ y N j - x N i)
    {L : Ω₁ → I → ℝ} {R : Ω₂ → J → ℝ} (mL : Measurable L) (mR : Measurable R)
    (hL : TendstoInDistribution (fun N ω i ↦
      fullSHEParabolicHeightAfterCut F (hT N) 0 (x N i) zero_lt_one ω)
      atTop L (fun _ ↦ whiteNoiseLaw) ν₁)
    (hR : TendstoInDistribution (fun N ω j ↦
      fullSHEParabolicHeightAfterCut F (hT N) 0 (y N j) zero_lt_one ω)
      atTop R (fun _ ↦ whiteNoiseLaw) ν₂) :
    TendstoInDistribution (fun N ω ↦
      ((fun i ↦ fullSHEParabolicHeightAfterCut F (hT N) 0 (x N i) zero_lt_one ω),
        (fun j ↦ fullSHEParabolicHeightAfterCut F (hT N) 0 (y N j) zero_lt_one ω)))
      atTop (fun p : Ω₁ × Ω₂ ↦ (L p.1,R p.2)) (fun _ ↦ whiteNoiseLaw) (ν₁.prod ν₂) :=
  tendstoInDistribution_pair_of_approximate_independence
    (fun N ↦ Measurable.of_eval (fun i ↦ measurable_fullSHEParabolicHeightAfterCut F mF (hT N) 0 (x N i) zero_lt_one))
    (fun N ↦ Measurable.of_eval (fun j ↦ measurable_fullSHEParabolicHeightAfterCut F mF (hT N) 0 (y N j) zero_lt_one))
    mL mR hL hR (fun _ hr _ hε ↦
      eventually_fullSHEParabolicHeight_blocks_approx_indep_of_divergingGap
        F mF hLaw T d x y hT hd hScale hFar hGap hr hε)

end HalfSpaceKPZ.Polymer
