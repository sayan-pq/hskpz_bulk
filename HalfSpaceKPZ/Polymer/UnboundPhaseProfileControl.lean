module

public import HalfSpaceKPZ.Polymer.UnboundPhaseTiltedMass
public import HalfSpaceKPZ.Polymer.FullSpaceSourceSpatialTails
public import HalfSpaceKPZ.Polymer.BoundPhaseBrownianMass
public import HalfSpaceKPZ.Probability.BrownianScaling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Field.Pointwise

/-! # Applying the spatial and Brownian estimates to the tilted mass -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measure_preimage_le_of_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν) (s : Set Y) :
    μ (f ⁻¹' s) ≤ ν s := by
  calc
    _ ≤ μ (f ⁻¹' toMeasurable ν s) := measure_mono (preimage_mono (subset_toMeasurable ν s))
    _ = _ := by
      rw [h.measure_preimage (measurableSet_toMeasurable ν s).nullMeasurableSet,measure_toMeasurable]

private theorem exists_brownian_local_window {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ brownianPathLaw {p | ∃ x : ℝ≥0, (x:ℝ) ≤ δ ∧ ε < |p x|} ≤ ENNReal.ofReal η := by
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let A (n : ℕ) := {p : C(ℝ≥0,ℝ) | ∃ x : ℝ≥0, (x:ℝ) ≤ r n ∧ ε < |p x|}
  have mA (n : ℕ) : MeasurableSet (A n) := by
    have h : A n = ⋃ x : {x : ℝ≥0 // (x:ℝ) ≤ r n}, {p : C(ℝ≥0,ℝ) | ε < |p x.1|} := by ext p; simp [A]
    rw [h]
    apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro x
    exact isOpen_lt continuous_const (continuous_eval_const x.1).abs
  have hAnti : Antitone A := by
    intro n m hnm p hp
    obtain ⟨x,hx,hεx⟩ := hp
    refine ⟨x,hx.trans (inv_anti₀ (by positivity) ?_),hεx⟩
    exact add_le_add (Nat.cast_le.mpr hnm) le_rfl
  have hr : Tendsto r atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hZero : brownianPathLaw (⋂ n, A n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    intro hAll
    obtain ⟨s,hs,hS⟩ := Metric.continuousAt_iff.mp (p.continuous.continuousAt (x := (0:ℝ≥0))) ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hr).2 s hs)
    obtain ⟨x,hx,hεx⟩ := mem_iInter.mp hAll N
    have hD : dist x (0:ℝ≥0) < s := by
      change dist (x:ℝ) (0:ℝ) < s
      simpa only [dist_eq_norm,sub_zero,Real.norm_of_nonneg x.coe_nonneg] using hx.trans_lt (hN N le_rfl)
    have h := hS hD
    rw [dist_eq_norm,hp,sub_zero,Real.norm_eq_abs] at h
    exact hεx.not_ge h.le
  have ht := tendsto_measure_iInter_atTop (μ := brownianPathLaw) (fun n ↦ (mA n).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [hZero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη))
  exact ⟨r N,by unfold r; positivity,(hN N le_rfl).le⟩

/-- The local profile in the tilted integral in the spatial units of the
paper, with Brownian motion already expressed in those units. -/
@[expose] def unboundTiltedSourceProfile {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) (u : ℝ) : ℝ :=
  z.1 u.toNNReal+fullSHEFixedTimeSourceHeight ht F u z.2-fullSHEFixedTimeSourceHeight ht F 0 z.2

private theorem measurable_unboundTiltedSourceProfile {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :
    Measurable (unboundTiltedSourceProfile ht F z) := by
  let e (x : ℝ) : SHEEndpointDomain univ :=
    ⟨((t^(2/3:ℝ)*x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have he : Measurable e := ((measurable_id.const_mul _).prodMk measurable_const |>.prodMk measurable_const).subtype_mk
  let H := fun x : ℝ ↦ F.kernel (e x) z.2
  have hH : Measurable H := mF.comp (he.prodMk measurable_const)
  let B := fun x : ℝ ↦ z.1 x.toNNReal
  have hB : Measurable B := (z.1.continuous.comp continuous_real_toNNReal).measurable
  exact (hB.add ((hH.log.add_const _).div_const _)).sub_const _

private theorem measure_brownianNoise_local_profile
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      brownianNoiseLaw.real {z | ∃ y ∈ Ioc 0 δ, ε < |unboundTiltedSourceProfile ht F z y|} ≤ η := by
  obtain ⟨dB,hdB,hB⟩ := exists_brownian_local_window (half_pos hε) (half_pos hη)
  obtain ⟨dH,hdH,hH⟩ := fullSHEFixedTimeSourceHeight_modulus_inProbability_of_crossoverLaw F mF hLaw
    (half_pos hε) (half_pos hη)
  let δ := min dB dH
  refine ⟨δ,lt_min hdB hdH,?_⟩
  intro t ht hκ
  let A := {p : C(ℝ≥0,ℝ) | ∃ x : ℝ≥0, (x:ℝ) ≤ dB ∧ ε/2 < |p x|}
  let B := {ω : NoiseTests → ℝ | ∃ x : ℝ, |x| ≤ dH ∧ ε/2 <
    |fullSHEFixedTimeSourceHeight ht F x ω-fullSHEFixedTimeSourceHeight ht F 0 ω|}
  have hSub : {z | ∃ y ∈ Ioc 0 δ, ε < |unboundTiltedSourceProfile ht F z y|} ⊆
      Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B := by
    rintro z ⟨y,hy,hz⟩
    by_cases h : ε/2 < |z.1 y.toNNReal|
    · exact Or.inl ⟨y.toNNReal,by rw [Real.coe_toNNReal _ hy.1.le]; exact hy.2.trans (min_le_left _ _),h⟩
    · apply Or.inr
      refine ⟨y,by rw [abs_of_nonneg hy.1.le]; exact hy.2.trans (min_le_right _ _),?_⟩
      have h' := abs_add_le (z.1 y.toNNReal)
        (fullSHEFixedTimeSourceHeight ht F y z.2-fullSHEFixedTimeSourceHeight ht F 0 z.2)
      unfold unboundTiltedSourceProfile at hz
      rw [← add_sub_assoc] at h'
      linarith
  have hB' : brownianNoiseLaw.real (Prod.fst ⁻¹' A) ≤ η/2 := by
    rw [measureReal_def,← ENNReal.toReal_ofReal (half_pos hη).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_preimage_le_of_preserving (measurePreserving_fst (ν := whiteNoiseLaw)) A).trans hB)
  have hH' : brownianNoiseLaw.real (Prod.snd ⁻¹' B) ≤ η/2 := by
    rw [measureReal_def,← ENNReal.toReal_ofReal (half_pos hη).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_preimage_le_of_preserving (measurePreserving_snd (μ := brownianPathLaw)) B).trans (hH ht hκ))
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (by linarith))

private theorem exists_measure_brownianNoise_upper_linear_profile
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      brownianNoiseLaw.real {z | ∃ y ∈ Ioi 0, C+y < unboundTiltedSourceProfile ht F z y} ≤ η := by
  obtain ⟨M,c,r₀,hM,hc,hr₀,hTop⟩ := exists_fullSHEFixedTimeSourceHeight_parabolicHalfLine_upperTail_of_crossoverLaw F mF hLaw
  obtain ⟨N,b,hN,hb,hOrigin⟩ := exists_fullSHE_origin_height_exp_tails_of_crossoverLaw F mF hLaw
  let W := M/(1-exp (-c*(1/2)))
  have hLim (C α : ℝ) (hα : 0 < α) : Tendsto (fun R : ℝ ↦ C*exp (-α*R)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,mul_zero] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul C
  have hB : ∀ᶠ R : ℝ in atTop, exp (-2*R) < η/3 := by
    simpa only [one_mul] using (tendsto_order.1 (hLim 1 2 two_pos)).2 _ (by positivity : 0 < η/3)
  have hH : ∀ᶠ R : ℝ in atTop, W*exp (-c*R) < η/3 := (tendsto_order.1 (hLim W c hc)).2 _ (by positivity)
  have hO : ∀ᶠ R : ℝ in atTop, N*exp (-b*R) < η/3 := (tendsto_order.1 (hLim N b hb)).2 _ (by positivity)
  obtain ⟨R,hBR,hHR,hOR,hR⟩ := (hB.and (hH.and (hO.and (eventually_ge_atTop r₀)))).exists
  have hR₀ : 0 < R := hr₀.trans_le hR
  refine ⟨3*R,?_⟩
  intro t ht hκ
  let H := fullSHEFixedTimeSourceHeight ht F
  let A := {p : C(ℝ≥0,ℝ) | ∃ x : ℝ≥0, R < p x-(x:ℝ)}
  let B := {ω : NoiseTests → ℝ | ∃ y : ℝ, 0 ≤ y ∧ R < H y ω}
  let E := {ω : NoiseTests → ℝ | R < |H 0 ω|}
  have hSub : {z | ∃ y ∈ Ioi 0, 3*R+y < unboundTiltedSourceProfile ht F z y} ⊆
      Prod.fst ⁻¹' A ∪ (Prod.snd ⁻¹' B ∪ Prod.snd ⁻¹' E) := by
    rintro z ⟨y,hy,hBad⟩
    by_contra hn
    have hA' : z.1 y.toNNReal-y ≤ R := le_of_not_gt fun h ↦ hn (Or.inl ⟨y.toNNReal,by
      rwa [Real.coe_toNNReal _ hy.le]⟩)
    have hB' : H y z.2 ≤ R := le_of_not_gt fun h ↦ hn (Or.inr (Or.inl ⟨y,hy.le,h⟩))
    have hE' : -R ≤ H 0 z.2 := (abs_le.mp (le_of_not_gt fun h ↦ hn (Or.inr (Or.inr h)))).1
    change 3*R+y < z.1 y.toNNReal+H y z.2-H 0 z.2 at hBad
    linarith
  have hA : brownianPathLaw A ≤ ENNReal.ofReal (exp (-2*R)) := by
    exact le_of_eq (by simpa only [one_mul,mul_one] using measure_brownianDrift_crossing R hR₀ (b := 1) one_pos)
  have hBB : whiteNoiseLaw B ≤ ENNReal.ofReal (W*exp (-c*R)) := by
    simpa only [B,H,W,zero_mul,add_zero,sub_zero] using hTop ht hκ 0 R (by norm_num) hR
  have hE : whiteNoiseLaw E ≤ ENNReal.ofReal (N*exp (-b*R)) := by
    simpa [E,H,fullSHEFixedTimeSourceHeight] using hOrigin t ht hκ R hR₀.le
  have hLift {X : Type} [MeasurableSpace X] {ν : Measure X} {f : (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) → X}
      (hp : MeasurePreserving f brownianNoiseLaw ν) (s : Set X) {v : ℝ}
      (hv : ν s ≤ ENNReal.ofReal v) (hv₀ : 0 ≤ v) : brownianNoiseLaw.real (f ⁻¹' s) ≤ v := by
    rw [measureReal_def,← ENNReal.toReal_ofReal hv₀]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_preimage_le_of_preserving hp s).trans hv)
  have h₁ := hLift (measurePreserving_fst (ν := whiteNoiseLaw)) A hA (exp_nonneg _)
  have hW : 0 ≤ W := div_nonneg hM.le (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
  have h₂ := hLift (measurePreserving_snd (μ := brownianPathLaw)) B hBB (mul_nonneg hW (exp_nonneg _))
  have h₃ := hLift (measurePreserving_snd (μ := brownianPathLaw)) E hE (by positivity)
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
  have h := measureReal_union_le (μ := brownianNoiseLaw) (Prod.snd ⁻¹' B) (Prod.snd ⁻¹' E)
  linarith

/-- The normalized tilted source profile satisfies the probability limit
in the spatial units of the paper. -/
theorem tendstoInMeasure_unboundTiltedSourceProfile_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) {t a : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hT : Tendsto t atTop atTop) (hA : Tendsto a atTop atTop) :
    TendstoInMeasure brownianNoiseLaw (fun n z ↦
      log (tiltedProfileTail ((t n)^(1/3:ℝ)) ((t n)^(1/3:ℝ)*a n) 0
        (unboundTiltedSourceProfile (ht n) F z))/((t n)^(1/3:ℝ))) atTop (fun _ ↦ 0) := by
  let p (n : ℕ) := (t n)^(1/3:ℝ)
  let δ (n : ℕ) := (sqrt (a n))⁻¹
  have hp : Tendsto p atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  have hδ₀ : ∀ᶠ n in atTop, 0 < δ n := ((tendsto_atTop.1 hA) 1).mono fun n hn ↦
    inv_pos.mpr (sqrt_pos.mpr (zero_lt_one.trans_le hn))
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hA)
  have hCut : Tendsto (fun n ↦ a n*δ n/2) atTop atTop := by
    refine ((tendsto_sqrt_atTop.comp hA).atTop_div_const (by norm_num : 0 < (2:ℝ))).congr' ?_
    filter_upwards [(tendsto_atTop.1 hA) 1] with n hn
    have h₀ : 0 < a n := zero_lt_one.trans_le hn
    change sqrt (a n)/2 = a n*(sqrt (a n))⁻¹/2
    have h : a n*(sqrt (a n))⁻¹ = sqrt (a n) := calc
      _ = (sqrt (a n))^2*(sqrt (a n))⁻¹ := by rw [sq_sqrt h₀.le]
      _ = _ := by rw [pow_two,mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr h₀).ne',mul_one]
    rw [h]
  have hκ : ∀ᶠ n in atTop, 4 ≤ ((t n)/2)^(1/3:ℝ) := by
    filter_upwards [(tendsto_atTop.1 hT) 128] with n hn
    have h : (64:ℝ) ≤ t n/2 := by linarith
    exact (show (4:ℝ) ≤ (64:ℝ)^(1/3:ℝ) by
      rw [show (64:ℝ)=4^3 by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
      norm_num).trans (rpow_le_rpow (by norm_num) h (by norm_num))
  refine tendstoInMeasure_log_tiltedProfileTail brownianNoiseLaw p a δ (fun n ↦ unboundTiltedSourceProfile (ht n) F)
    (fun n ↦ measurable_unboundTiltedSourceProfile (ht n) F mF) hp hA hδ₀ hCut ?_ ?_
  · intro ε hε
    apply tendsto_order.2
    refine ⟨fun _ hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg,?_⟩
    intro η hη
    obtain ⟨d,hd,h⟩ := measure_brownianNoise_local_profile F mF hLaw hε (half_pos hη)
    filter_upwards [hκ,(tendsto_order.1 hδ).2 _ hd] with n hκn hδn
    refine (measureReal_mono ?_).trans_lt ((h (ht n) hκn).trans_lt (half_lt_self hη))
    rintro z ⟨y,hy,hy'⟩
    exact ⟨y,⟨hy.1,hy.2.trans hδn.le⟩,hy'⟩
  · intro η hη
    obtain ⟨C,hC⟩ := exists_measure_brownianNoise_upper_linear_profile F mF hLaw hη
    exact ⟨C,hκ.mono fun n hn ↦ hC (ht n) hn⟩

private theorem tiltedProfileTail_eq_halfBrownianMass_scaled {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (a : ℝ) :
    let p := t^(1/3:ℝ)
    ∀ᵐ z ∂brownianNoiseLaw,
      tiltedProfileTail p (p*a) 0
        (unboundTiltedSourceProfile ht F (scaledBrownianPath p.toNNReal z.1,z.2)) =
      (a/p)*fullHalfBrownianMass ht F (-(a/p)) 0 z /
        F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ z.2 := by
  intro p
  have hp : 0 < p := rpow_pos_of_pos ht _
  have hs : t^(2/3:ℝ) = p^2 := by
    unfold p
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    norm_num
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full] with z hz
  let K (u : ℝ) := F.kernel ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ z.2
  let g (u : ℝ) := fullHalfBrownianIntegrand ht F (-(a/p)) 0 u z
  have hK (u : ℝ) : 0 < K u := hz _
  have hScale : (p.toNNReal^2 : ℝ≥0) = (p^2).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_pow,Real.coe_toNNReal _ hp.le,Real.coe_toNNReal _ (sq_nonneg p)]
  have hx (y : ℝ) : tiltedProfile p (p*a) 0
      (unboundTiltedSourceProfile ht F (scaledBrownianPath p.toNNReal z.1,z.2)) y =
        (p*a/K 0)*g (p^2*y) := by
    have hB : scaledBrownianPath p.toNNReal z.1 y.toNNReal =
        p⁻¹*z.1 (p^2*y).toNNReal := by
      change (p.toNNReal:ℝ)⁻¹*z.1 (p.toNNReal^2*y.toNNReal) = _
      rw [Real.coe_toNNReal _ hp.le,hScale,Real.toNNReal_mul (sq_nonneg p)]
    have hg : g (p^2*y) = exp (z.1 (p^2*y).toNNReal-(p*a)*y)*K (p^2*y) := by
      unfold g fullHalfBrownianIntegrand K
      congr 2
      field_simp [hp.ne']
      ring
    have hE : p*(unboundTiltedSourceProfile ht F (scaledBrownianPath p.toNNReal z.1,z.2) y) =
        z.1 (p^2*y).toNNReal+log (K (p^2*y))-log (K 0) := by
      unfold unboundTiltedSourceProfile fullSHEFixedTimeSourceHeight
      simp only [hB,hs,mul_zero]
      change p*(p⁻¹*z.1 (p^2*y).toNNReal+(log (K (p^2*y))+t/24)/p-(log (K 0)+t/24)/p) = _
      field_simp [hp.ne']
      ring
    rw [tiltedProfile,hE,hg,exp_sub,exp_add,exp_log (hK _),exp_log (hK _),sub_zero,sub_eq_add_neg,exp_add]
    ring_nf
  have hI : (∫ y in Ioi (0:ℝ), g (p^2*y)) = (p^2)⁻¹*(∫ u in Ioi (0:ℝ), g u) := by
    have he := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℝ)) g (Ioi 0) (sq_pos_of_pos hp)
    rw [Module.finrank_self,pow_one,smul_eq_mul] at he
    simpa only [smul_eq_mul,LinearOrderedField.smul_Ioi (sq_pos_of_pos hp),mul_zero] using he
  have hMass : (∫ u in Ioi (0:ℝ), g u) = fullHalfBrownianMass ht F (-(a/p)) 0 z := by
    unfold g fullHalfBrownianMass fullHalfBrownianIntegrand fullSHEInitialMass
    simp only [neg_mul]
  unfold tiltedProfileTail
  simp_rw [hx]
  rw [integral_const_mul,hI,hMass]
  change _ = (a/p)*fullHalfBrownianMass ht F (-(a/p)) 0 z/K 0
  field_simp [hp.ne',(hK 0).ne']

/-- Equation (3.12) for the actual full-space half-Brownian mass and origin
kernel, along every moving sequence with `α t^(1/3)` tending to infinity. -/
theorem tendstoInMeasure_unboundHalfBrownianMass_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) {t α : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hT : Tendsto t atTop atTop) (hA : Tendsto (fun n ↦ α n*(t n)^(1/3:ℝ)) atTop atTop) :
    TendstoInMeasure brownianNoiseLaw (fun n z ↦ log (α n*fullHalfBrownianMass (ht n) F (-(α n)) 0 z /
      F.kernel ⟨((0,0),(0,t n)),mem_univ _,mem_univ _,ht n⟩ z.2)/((t n)^(1/3:ℝ))) atTop (fun _ ↦ 0) := by
  let p (n : ℕ) := (t n)^(1/3:ℝ)
  let a (n : ℕ) := α n*p n
  let R (n : ℕ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := (scaledBrownianPath (p n).toNNReal z.1,z.2)
  have hp (n : ℕ) : 0 < p n := rpow_pos_of_pos (ht n) _
  have hPres (n : ℕ) : MeasurePreserving (R n) brownianNoiseLaw brownianNoiseLaw := by
    have hB := hasLaw_scaledBrownianPath (Real.toNNReal_pos.mpr (hp n))
    have hMp : MeasurePreserving (scaledBrownianPath (p n).toNNReal) brownianPathLaw brownianPathLaw :=
      ⟨measurable_scaledBrownianPath _,hB.map_eq⟩
    exact hMp.prod (MeasurePreserving.id whiteNoiseLaw)
  let X (n : ℕ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    log (α n*fullHalfBrownianMass (ht n) F (-(α n)) 0 z /
      F.kernel ⟨((0,0),(0,t n)),mem_univ _,mem_univ _,ht n⟩ z.2)/p n
  let Y (n : ℕ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    log (tiltedProfileTail (p n) (p n*a n) 0 (unboundTiltedSourceProfile (ht n) F z))/p n
  have hY : TendstoInMeasure brownianNoiseLaw Y atTop (fun _ ↦ 0) :=
    tendstoInMeasure_unboundTiltedSourceProfile_of_crossoverLaw F mF hLaw ht hT hA
  have he (n : ℕ) : X n =ᵐ[brownianNoiseLaw] Y n ∘ R n := by
    filter_upwards [tiltedProfileTail_eq_halfBrownianMass_scaled (ht n) F (a n)] with z hz
    have h : a n/p n = α n := mul_div_cancel_right₀ _ (hp n).ne'
    simpa only [X,Y,R,p,Function.comp_apply,h] using congrArg (fun u : ℝ ↦ log u/p n) hz.symm
  change TendstoInMeasure brownianNoiseLaw X atTop (fun _ ↦ 0)
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε) (fun _ ↦ zero_le) ?_
  intro n
  let B := {z | ε ≤ ‖Y n z-(0:ℝ)‖}
  have hEq : {z | ε ≤ ‖X n z-(0:ℝ)‖} =ᵐ[brownianNoiseLaw] R n ⁻¹' B := by
    filter_upwards [he n] with z hz
    change ε ≤ ‖X n z-(0:ℝ)‖ ↔ ε ≤ ‖Y n (R n z)-(0:ℝ)‖
    rw [hz]
    rfl
  exact (measure_congr hEq).le.trans (measure_preimage_le_of_preserving (hPres n) B)

end HalfSpaceKPZ.Polymer
