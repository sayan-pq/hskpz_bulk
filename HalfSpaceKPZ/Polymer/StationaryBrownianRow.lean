module

public import HalfSpaceKPZ.Polymer.GammaRowBrownian
public import HalfSpaceKPZ.Polymer.StationaryGammaPathSum
import HalfSpaceKPZ.Polymer.IndependentSpatialWindow
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Brownian finite-dimensional laws of the discrete stationary profile -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev BrownianPair := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)

private noncomputable def brownianHalfDifference (x : ℝ≥0) (p : BrownianPair) : ℝ :=
  p.2 (x/2) - p.1 (x/2)

private theorem isPreBrownianReal_brownianHalfDifference :
    IsPreBrownianReal brownianHalfDifference (brownianPathLaw.prod brownianPathLaw) := by
  let P := brownianPathLaw
  let μ := P.prod P
  let E (x : ℝ≥0) (p : C(ℝ≥0,ℝ)) := p (x/2)
  let U (x : ℝ≥0) (p : BrownianPair) := E x p.1
  let V (x : ℝ≥0) (p : BrownianPair) := E x p.2
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hgf : IsGaussianProcess E P := hB.isGaussianProcess.comp_right (fun x ↦ x/2)
  have hm (x : ℝ≥0) : Measurable (E x) := ContinuousMap.measurable_eval _
  have hfst : MeasurePreserving Prod.fst μ P := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd μ P := measurePreserving_snd
  have hU (x : ℝ≥0) : MemLp (U x) 2 μ :=
    (hgf.hasGaussianLaw_eval x).memLp_two.comp_measurePreserving hfst
  have hV (x : ℝ≥0) : MemLp (V x) 2 μ :=
    (hgf.hasGaussianLaw_eval x).memLp_two.comp_measurePreserving hsnd
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ ?_ ?_
  · constructor
    intro S
    let F (p : C(ℝ≥0,ℝ)) (j : S) := E j.val p
    have hF : Measurable F := Measurable.of_eval fun j ↦ hm j.val
    have hG : HasGaussianLaw F P := hgf.hasGaussianLaw S
    have hU' : HasGaussianLaw (F ∘ Prod.fst) μ := by
      refine ⟨(hF.comp measurable_fst).aemeasurable,?_⟩
      rw [← Measure.map_map hF measurable_fst,hfst.map_eq]
      exact hG.isGaussian_map
    have hV' : HasGaussianLaw (F ∘ Prod.snd) μ := by
      refine ⟨(hF.comp measurable_snd).aemeasurable,?_⟩
      rw [← Measure.map_map hF measurable_snd,hsnd.map_eq]
      exact hG.isGaussian_map
    have hInd : IndepFun (F ∘ Prod.fst) (F ∘ Prod.snd) μ := indepFun_prod hF hF
    have hPair := IndepFun.hasGaussianLaw hU' hV' hInd
    let L : ((S → ℝ) × (S → ℝ)) →L[ℝ] (S → ℝ) :=
      ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _
    exact hPair.map L
  · intro x
    change ∫ p, V x p - U x p ∂μ = 0
    rw [integral_sub ((hV x).integrable (by norm_num)) ((hU x).integrable (by norm_num))]
    have hu : (∫ p, U x p ∂μ) = 0 := by
      have h := integral_map (μ := μ) hfst.measurable.aemeasurable (hm x).aestronglyMeasurable
      rw [hfst.map_eq] at h
      exact h.symm.trans (hB.integral_eval _)
    have hv : (∫ p, V x p ∂μ) = 0 := by
      have h := integral_map (μ := μ) hsnd.measurable.aemeasurable (hm x).aestronglyMeasurable
      rw [hsnd.map_eq] at h
      exact h.symm.trans (hB.integral_eval _)
    rw [hu,hv,sub_zero]
  · intro x y hxy
    change covariance (fun p ↦ V x p - U x p) (fun p ↦ V y p - U y p) μ = _
    rw [covariance_fun_sub_fun_sub (hV x) (hU x) (hV y) (hU y)]
    have h₁ : covariance (U x) (V y) μ = 0 :=
      (indepFun_prod (hm x) (hm y)).covariance_eq_zero (hU x) (hV y)
    have h₂ : covariance (V x) (U y) μ = 0 :=
      (indepFun_prod (hm y) (hm x)).symm.covariance_eq_zero (hV x) (hU y)
    have hhalf : x/2 ≤ y/2 := div_le_div_of_nonneg_right hxy (by norm_num)
    have hf : covariance (U x) (U y) μ = (x/2 : ℝ≥0) := by
      have h := covariance_map_fun (Z := Prod.fst)
        (μ := μ) (X := E x) (Y := E y)
        (by rw [hfst.map_eq]; exact (hm x).aestronglyMeasurable)
        (by rw [hfst.map_eq]; exact (hm y).aestronglyMeasurable) measurable_fst.aemeasurable
      rw [hfst.map_eq] at h
      exact h.symm.trans ((hB.covariance_eval (x/2) (y/2)).trans (by rw [min_eq_left hhalf]))
    have hg : covariance (V x) (V y) μ = (x/2 : ℝ≥0) := by
      have h := covariance_map_fun (Z := Prod.snd)
        (μ := μ) (X := E x) (Y := E y)
        (by rw [hsnd.map_eq]; exact (hm x).aestronglyMeasurable)
        (by rw [hsnd.map_eq]; exact (hm y).aestronglyMeasurable) measurable_snd.aemeasurable
      rw [hsnd.map_eq] at h
      exact h.symm.trans ((hB.covariance_eval (x/2) (y/2)).trans (by rw [min_eq_left hhalf]))
    rw [h₁,h₂,hf,hg]
    push_cast
    ring

private theorem map_gammaRowLaw_prod_to_stationary_edges (α : ℝ) (N : ℕ) :
    ((gammaRowLaw (1/2-α) N).prod (gammaRowLaw (1/2+α) N)).map
      (fun w (i : StationaryGammaEdge) ↦ if i.1 then w.2 i.2 else w.1 i.2) =
        Measure.infinitePi (stationaryGammaEdgeLaw
          (max 1 (sqrt (N : ℝ)+(1/2-α))) (max 1 (sqrt (N : ℝ)+(1/2+α)))) := by
  let a := max 1 (sqrt (N : ℝ)+(1/2-α))
  let b := max 1 (sqrt (N : ℝ)+(1/2+α))
  let ν (i : ℕ ⊕ ℕ) := Sum.elim (fun _ : ℕ ↦ gammaMeasure a 1) (fun _ : ℕ ↦ gammaMeasure b 1) i
  let μ := (gammaRowLaw (1/2-α) N).prod (gammaRowLaw (1/2+α) N)
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _) : 0 < a) zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _) : 0 < b) zero_lt_one
  let inst (i : ℕ ⊕ ℕ) : IsProbabilityMeasure (ν i) := by
    cases i
    · change IsProbabilityMeasure (gammaMeasure a 1)
      infer_instance
    · change IsProbabilityMeasure (gammaMeasure b 1)
      infer_instance
  have hj := map_join_eq_infinitePi_of_indep (ν := μ) ν Prod.fst Prod.snd measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) measurePreserving_fst.map_eq measurePreserving_snd.map_eq
  let e (i : StationaryGammaEdge) : ℕ ⊕ ℕ := if i.1 then Sum.inr i.2 else Sum.inl i.2
  have he : Function.Injective e := by
    rintro ⟨j,m⟩ ⟨k,n⟩ h
    cases j <;> cases k <;> simp_all [e]
  have hJ : Measurable (fun w : (ℕ→ℝ) × (ℕ→ℝ) ↦ Sum.elim w.1 w.2) := by
    apply Measurable.of_eval
    intro i
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hE : Measurable (fun w : (ℕ ⊕ ℕ) → ℝ ↦ w ∘ e) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  calc
    _ = μ.map ((fun w : (ℕ ⊕ ℕ) → ℝ ↦ w ∘ e) ∘ (fun w : (ℕ→ℝ) × (ℕ→ℝ) ↦ Sum.elim w.1 w.2)) := by
      congr 1
      funext w i
      cases i with
      | mk flag j => cases flag <;> simp [e]
    _ = _ := by
      rw [← Measure.map_map hE hJ,hj]
      change (Measure.infinitePi ν).map (fun w i ↦ w (e i)) =
        Measure.infinitePi (stationaryGammaEdgeLaw a b)
      rw [Measure.map_infinitePi_infinitePi_of_inj he]
      congr 1
      funext i
      cases i with
      | mk flag j => cases flag <;> simp [e,ν,stationaryGammaEdgeLaw]

/-- The log increment sequence built from the two gamma rows has the
stationary product law, with the exact bulk shapes for all large rows. -/
theorem map_gammaRowLaw_logRatio_product (α : ℝ) (N : ℕ) :
    ((gammaRowLaw (1/2-α) N).prod (gammaRowLaw (1/2+α) N)).map
      (fun w i ↦ log (w.2 i) - log (w.1 i)) =
        Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw
          (max 1 (sqrt (N : ℝ)+(1/2-α))) (max 1 (sqrt (N : ℝ)+(1/2+α)))) := by
  let F (w : (ℕ → ℝ) × (ℕ → ℝ)) (i : StationaryGammaEdge) :=
    if i.1 then w.2 i.2 else w.1 i.2
  have hf : Measurable F := Measurable.of_eval fun i ↦ by
    obtain ⟨flag,k⟩ := i
    cases flag
    · exact (measurable_pi_apply k).comp measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd
  have hg : Measurable stationaryGammaLogIncrement := Measurable.of_eval fun i ↦
    (measurable_pi_apply (true,i)).log.sub (measurable_pi_apply (false,i)).log
  have h : (fun (w : (ℕ → ℝ) × (ℕ → ℝ)) i ↦ log (w.2 i) - log (w.1 i)) =
      stationaryGammaLogIncrement ∘ F := rfl
  rw [h,← Measure.map_map hg hf,map_gammaRowLaw_prod_to_stationary_edges,
    map_stationaryGammaLogIncrement (zero_lt_one.trans_le (le_max_left _ _))
      (zero_lt_one.trans_le (le_max_left _ _))]

/-- The independent stationary log increment law at each lattice scale. -/
@[expose] noncomputable def stationaryGammaRowLaw (α : ℝ) (N : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw
    (max 1 (sqrt (N : ℝ)+(1/2-α))) (max 1 (sqrt (N : ℝ)+(1/2+α))))

instance (α : ℝ) (N : ℕ) : IsProbabilityMeasure (stationaryGammaRowLaw α N) := by
  unfold stationaryGammaRowLaw
  let a := max 1 (sqrt (N : ℝ)+(1/2-α))
  let b := max 1 (sqrt (N : ℝ)+(1/2+α))
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _) : 0 < a) zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _) : 0 < b) zero_lt_one
  have hm : Measurable (fun z : ℝ × ℝ ↦ log z.2-log z.1) := measurable_snd.log.sub measurable_fst.log
  have : IsProbabilityMeasure (stationaryGammaLogIncrementLaw a b) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw a b))
  infer_instance

/-- Joint spatial limits for the stationary difference of gamma rows. Two
arms contribute one half of the spatial variance each. -/
theorem tendstoInDistribution_stationary_logGammaRow {J : Type*} [Fintype J]
    (α : ℝ) (x : J → ℝ≥0) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun j ↦ ∑ i ∈ Finset.range ⌊(x j : ℝ)*sqrt (N : ℝ)/2⌋₊, ω i))
      atTop (fun p : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ p (x j) + α*(x j : ℝ)))
      (stationaryGammaRowLaw α) brownianPathLaw := by
  classical
  let G := PiLp 2 (fun _ : J ↦ ℝ)
  let t (j : J) := x j / 2
  let μ N := (gammaRowLaw (1/2-α) N).prod (gammaRowLaw (1/2+α) N)
  let P := brownianPathLaw.prod brownianPathLaw
  let ν := stationaryGammaRowLaw α
  let f (N : ℕ) (u : ℕ → ℝ) : G :=
    WithLp.toLp 2 (fun j ↦ ∑ i ∈ Finset.range ⌊(x j : ℝ)*sqrt (N : ℝ)/2⌋₊, u i)
  let g (w : (ℕ → ℝ) × (ℕ → ℝ)) (i : ℕ) := log (w.2 i) - log (w.1 i)
  let A (N : ℕ) (u : ℕ → ℝ) : G := WithLp.toLp 2 (fun j ↦ gammaRowWalk N (t j) u)
  let Y (p : C(ℝ≥0,ℝ)) : G := WithLp.toLp 2 (fun j ↦ p (x j) + α*(x j : ℝ))
  let Z (p : BrownianPair) : G := WithLp.toLp 2 (fun j ↦ brownianHalfDifference (x j) p + α*(x j : ℝ))
  have hm (N : ℕ) : Measurable (f N) := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j ↦ Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i))
  have hg : Measurable g := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).log.sub ((measurable_pi_apply i).comp measurable_fst).log
  have hB₁ : Measurable (fun p : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ p (t j) + (1/2-α-1/2)*(t j : ℝ))) :=
    (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ (ContinuousMap.measurable_eval (t j)).add_const _)
  have hB₂ : Measurable (fun p : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ p (t j) + (1/2+α-1/2)*(t j : ℝ))) :=
    (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ (ContinuousMap.measurable_eval (t j)).add_const _)
  have hPair := tendstoInDistribution_prod_sources (tendstoInDistribution_gammaRowWalk (1/2-α) t)
    (tendstoInDistribution_gammaRowWalk (1/2+α) t) (measurable_gammaRowWalk_vector t) hB₁
    (measurable_gammaRowWalk_vector t) hB₂
  have hDiff := hPair.continuous_comp (g := fun z : G × G ↦ z.2-z.1) (continuous_snd.sub continuous_fst)
  have hEq (N : ℕ) (w : (ℕ → ℝ) × (ℕ → ℝ)) : A N w.2 - A N w.1 = f N (g w) := by
    apply WithLp.ofLp_injective
    funext j
    change gammaRowWalk N (t j) w.2 - gammaRowWalk N (t j) w.1 =
      ∑ i ∈ Finset.range ⌊(x j : ℝ)*sqrt (N : ℝ)/2⌋₊, g w i
    have he : (t j : ℝ)*sqrt (N : ℝ) = (x j : ℝ)*sqrt (N : ℝ)/2 := by dsimp [t]; ring
    unfold gammaRowWalk
    rw [he,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    ring
  have hZ (p : BrownianPair) :
      (WithLp.toLp 2 (fun j ↦ p.2 (t j) + (1/2+α-1/2)*(t j : ℝ))) -
        WithLp.toLp 2 (fun j ↦ p.1 (t j) + (1/2-α-1/2)*(t j : ℝ)) = Z p := by
    apply WithLp.ofLp_injective
    funext j
    change p.2 (t j) + (1/2+α-1/2)*(t j : ℝ) - (p.1 (t j) + (1/2-α-1/2)*(t j : ℝ)) =
      brownianHalfDifference (x j) p + α*(x j : ℝ)
    dsimp [brownianHalfDifference,t]
    ring
  have hLim : TendstoInDistribution (fun N w ↦ f N (g w)) atTop Z μ P :=
    hDiff.congr (fun N ↦ Eventually.of_forall (hEq N)) (Eventually.of_forall hZ)
  let S := Finset.univ.image x
  let q (j : J) : S := ⟨x j,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let L (u : S → ℝ) : G := WithLp.toLp 2 (fun j ↦ u (q j) + α*(x j : ℝ))
  have hL : Measurable L := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp <|
    Measurable.of_eval fun j ↦ (measurable_pi_apply (q j)).add_const _
  have hLawZ := isPreBrownianReal_brownianHalfDifference.hasLaw S
  have hLawY := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw S
  have hZmap : P.map Z = brownianPathLaw.map Y := by
    change P.map (L ∘ (fun p ↦ S.restrict fun j ↦ brownianHalfDifference j p)) =
      brownianPathLaw.map (L ∘ (fun p ↦ S.restrict fun j ↦ p j))
    rw [← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hLawZ.aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hLawY.aemeasurable,
      hLawZ.map_eq,hLawY.map_eq]
  have hNmap (N : ℕ) : (μ N).map (fun w ↦ f N (g w)) = (ν N).map (f N) := by
    rw [show (fun w ↦ f N (g w)) = (f N) ∘ g from rfl,← Measure.map_map (hm N) hg,
      map_gammaRowLaw_logRatio_product α N]
    rfl
  have hYm : Measurable Y := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j ↦ (ContinuousMap.measurable_eval (x j)).add_const _)
  refine ⟨fun N ↦ (hm N).aemeasurable,hYm.aemeasurable,?_⟩
  have he : (fun N ↦ ((μ N).map (fun w ↦ f N (g w))).toProbabilityMeasure) =
      fun N ↦ ((ν N).map (f N)).toProbabilityMeasure := by
    funext N
    exact (Measure.toProbabilityMeasure_inj _ _).mpr (hNmap N)
  have hZeq : (P.map Z).toProbabilityMeasure = (brownianPathLaw.map Y).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hZmap
  simpa only [he,hZeq] using hLim.tendsto

end HalfSpaceKPZ.Polymer
