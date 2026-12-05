module

public import HalfSpaceKPZ.Polymer.LandscapeShortSlabMass
public import HalfSpaceKPZ.Polymer.LandscapeCompactComposition
import HalfSpaceKPZ.Heat.InitialLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Field.Pointwise

/-! # Exact centering and heat mass for a short landscape slab -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace HalfSpaceKPZ.Polymer

/-- The scaled compact short-slab term in temporal composition is the log of the
relative compact mass plus deterministic heat mass and time centering. -/
theorem ae_landscapeSHE_compact_short_mass_eq_relative
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (u v y s t : ℝ) (hst : s < t), u < v →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω
      let hst' := mul_lt_mul_of_pos_left hst hT
      let K := ∫ w in Icc (σ*u) (σ*v), fullChainKernel (T*t-T*s) w (σ*y)
      compactLaplaceValue β u v G+Real.log σ/β =
        (Real.log (fullSHECompactMassRatio Z (σ*u) (σ*v) (σ*y) (T*s) (T*t) hst' ω) +
          Real.log K + T*(t-s)/24)/β := by
  filter_upwards [Z.ae_pos_full,Z.ae_continuous_and_holder] with ω hp hCont
  intro T hT u v y s t hst huv σ β G hst' K
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have huv' := mul_lt_mul_of_pos_left huv hσ
  let e (w : ℝ) : SHEEndpointDomain univ := ⟨((w,T*s),(σ*y,T*t)),mem_univ _,mem_univ _,hst'⟩
  let p (w : ℝ) := Z.kernel (e w) ω
  let J := ∫ w in Icc (σ*u) (σ*v), p w
  let d := T*(t-s)
  let c := Real.exp (d/24)
  have hc : 0 < c := Real.exp_pos _
  have he : Continuous e := ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have hKcont : Continuous (fun w => fullChainKernel (T*t-T*s) w (σ*y)) := by
    unfold fullChainKernel
    exact (continuous_heatKernel (T*t-T*s).toNNReal).comp (continuous_const.sub continuous_id)
  have hPos {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 < f z) :
      0 < ∫ w in Icc (σ*u) (σ*v), f w := by
    have hi := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := σ*u) (b := σ*v))
    have hs : Function.support f = univ := eq_univ_of_forall fun w => (hf₀ w).ne'
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w => (hf₀ w).le) hi,
      hs,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv')
  have hJ : 0 < J := hPos (hCont.1.comp he) (fun w => hp (e w))
  have hK : 0 < K := hPos hKcont (fun w => heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hst')).ne' _)
  have hScale (w : ℝ) : bulkRescaledPosition T 0 w = σ*w := by
    unfold σ landscapeSHESpatialScale bulkRescaledPosition
    ring
  have hEndpoint (z : ℝ) : bulkRescaledEndpoints hT 0
      ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ = e (σ*z) := by
    apply Subtype.ext
    simp [bulkRescaledEndpoints,e,hScale]
  have hPoint (z : ℝ) : Real.exp (β*G z) = c*p (σ*z) := by
    unfold G β
    rw [landscapeSHEHeight_exp Z hT _ (hp _),hEndpoint]
  have hI : (∫ z in Icc u v, Real.exp (β*G z)) = c*(σ⁻¹*J) := by
    simp_rw [hPoint]
    rw [integral_const_mul]
    change c*(∫ z in Icc u v, p (σ • z)) = _
    rw [Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) p (Icc u v) hσ,
      Module.finrank_self,pow_one,smul_eq_mul,LinearOrderedField.smul_Icc hσ]
  rw [compactLaplaceValue,hI]
  change Real.log (c*(σ⁻¹*J))/β+Real.log σ/β = (Real.log (J/K)+Real.log K+d/24)/β
  rw [Real.log_mul hc.ne' (mul_pos (inv_pos.mpr hσ) hJ).ne',
    Real.log_mul (inv_pos.mpr hσ).ne' hJ.ne',Real.log_inv,Real.log_div hJ.ne' hK.ne']
  unfold c
  rw [Real.log_exp]
  ring

/-- The actual compact short-slab log mass fluctuates about its explicit
heat centering on the physical one-quarter-power time scale divided by the
landscape inverse temperature. -/
theorem exists_landscapeSHE_compact_short_mass_centered_tail
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {T : ℝ} (hT : 0 < T) (u v y s t : ℝ) (hst : s < t),
      u < v → T*(t-s) ≤ D → ∀ L : ℝ, 1 ≤ L →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let G (ω : NoiseTests → ℝ) (z : ℝ) :=
        landscapeSHEHeight Z hT ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω
      let K := ∫ w in Icc (σ*u) (σ*v), fullChainKernel (T*(t-s)) w (σ*y)
      whiteNoiseLaw {ω | ((T*(t-s))/D)^(1/4:ℝ)*L^2/β <
        |compactLaplaceValue β u v (G ω)+Real.log σ/β-(Real.log K+T*(t-s)/24)/β|} ≤
        C/(ENNReal.ofReal L)^(2*m) := by
  obtain ⟨C,hC,hTail⟩ := exists_fullSHECompactMassRatio_log_tail Z mZ hD m hm
  refine ⟨C,hC,?_⟩
  intro T hT u v y s t hst huv hD' L hL σ β G K
  let hst' := mul_lt_mul_of_pos_left hst hT
  have hsub : T*t-T*s = T*(t-s) := by ring
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hTail' := hTail (u := σ*u) (v := σ*v) (y := σ*y) hst'
    (mul_lt_mul_of_pos_left huv hσ) (hsub ▸ hD') L hL
  rw [hsub] at hTail'
  refine (measure_congr (t := {ω | ((T*(t-s))/D)^(1/4:ℝ)*L^2 <
    |Real.log (fullSHECompactMassRatio Z (σ*u) (σ*v) (σ*y) (T*s) (T*t) hst' ω)|}) ?_).trans_le hTail'
  filter_upwards [ae_landscapeSHE_compact_short_mass_eq_relative Z] with ω hω
  refine Eq.to_iff ?_
  have h := hω T hT u v y s t hst huv
  dsimp only at h
  rw [hsub] at h
  change compactLaplaceValue β u v (G ω)+Real.log σ/β = _ at h
  change (_ < |compactLaplaceValue β u v (G ω)+Real.log σ/β-_|) = _
  rw [h,← sub_div]
  have hSimplify : Real.log (fullSHECompactMassRatio Z (σ*u) (σ*v) (σ*y) (T*s) (T*t) hst' ω) +
      Real.log K + T*(t-s)/24-(Real.log K+T*(t-s)/24) =
      Real.log (fullSHECompactMassRatio Z (σ*u) (σ*v) (σ*y) (T*s) (T*t) hst' ω) := by ring
  rw [hSimplify,abs_div,abs_of_pos hβ,div_lt_div_iff_of_pos_right hβ]


/-- The deterministic heat log mass has a quadratic tail bound in a compact
window containing a neighborhood of radius R around the terminal point. -/
theorem abs_log_fullHeatCompactMass_le {d y u v R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hWindow : Icc (y-R) (y+R) ⊆ Icc u v) (hSmall : d/R^2 ≤ 1/2) :
    |Real.log (∫ z in Icc u v, fullChainKernel d z y)| ≤ 2*d/R^2 := by
  let W := Icc u v
  let ν := gaussianReal y d.toNNReal
  let K := ∫ z in W, fullChainKernel d z y
  have hK : K = ν.real W := by
    have hEven (z : ℝ) : fullChainKernel d z y = heatKernel d.toNNReal (z-y) := by
      change heatKernel d.toNNReal (y-z) = _
      rw [show y-z = -(z-y) by ring,heatKernel_neg]
    unfold K
    simp_rw [hEven]
    have hI (z : ℝ) : W.indicator (fun z => heatKernel d.toNNReal (z-y)) z =
        heatKernel d.toNNReal (z-y) * W.indicator (fun _ => (1:ℝ)) z := by
      by_cases hz : z ∈ W <;> simp [hz]
    rw [← integral_indicator measurableSet_Icc]
    change (∫ z, W.indicator (fun x => heatKernel d.toNNReal (x-y)) z) = _
    simp_rw [hI]
    rw [integral_heatKernel_mul_eq_integral_gaussianReal (Real.toNNReal_pos.mpr hd).ne' y]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
  have hW : Wᶜ ⊆ {z : ℝ | R ≤ |z-y|} := by
    intro z hz
    change R ≤ |z-y|
    by_contra! hn
    apply hz
    exact hWindow ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have hTail := meas_ge_le_variance_div_sq (μ := ν)
    (memLp_id_gaussianReal (μ := y) (v := d.toNNReal) 2) hR
  simp only [ν,id_eq,integral_id_gaussianReal,variance_id_gaussianReal,Real.coe_toNNReal _ hd.le] at hTail
  have hN : ν.real Wᶜ ≤ d/R^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hW).trans hTail)
    simpa only [measureReal_def,ENNReal.toReal_ofReal (div_nonneg hd.le (sq_nonneg R))] using h
  have hSum : ν.real W+ν.real Wᶜ = 1 := by
    rw [measureReal_add_measureReal_compl measurableSet_Icc]
    simp
  have hK₁ : K ≤ 1 := by
    rw [hK]
    linarith [measureReal_nonneg (μ := ν) (s := Wᶜ)]
  have hK₀ : 1/2 ≤ K := by rw [hK]; linarith
  have hKp : 0 < K := (by norm_num : (0:ℝ)<1/2).trans_le hK₀
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hKp)
  rw [Real.log_inv] at hlog
  change |Real.log K| ≤ _
  rw [abs_of_nonpos (Real.log_nonpos hKp.le hK₁)]
  refine hlog.trans ?_
  rw [show K⁻¹-1 = (1-K)/K by field_simp]
  apply (div_le_iff₀ hKp).mpr
  have hDeficit : 1-K ≤ d/R^2 := by rw [hK]; linarith
  refine hDeficit.trans ?_
  calc
    d/R^2 = (2*d/R^2)*(1/2) := by ring
    _ ≤ (2*d/R^2)*K := mul_le_mul_of_nonneg_left hK₀ (by positivity)

/-- In the bounded physical duration regime the compact short-slab term has
a quantitative tail with explicit time and Gaussian-window corrections. -/
theorem exists_landscapeSHE_compact_short_mass_tail_of_window
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {T : ℝ} (hT : 0 < T) (u v y s t R : ℝ) (hst : s < t),
      u < v → T*(t-s) ≤ D → 0 < R →
      Icc (landscapeSHESpatialScale T*y-R) (landscapeSHESpatialScale T*y+R) ⊆
        Icc (landscapeSHESpatialScale T*u) (landscapeSHESpatialScale T*v) →
      T*(t-s)/R^2 ≤ 1/2 → ∀ L : ℝ, 1 ≤ L →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let d := T*(t-s)
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
      whiteNoiseLaw {ω | (d/24+2*d/R^2+(d/D)^(1/4:ℝ)*L^2)/β <
        |compactLaplaceValue β u v (fun z => G z ω)+Real.log σ/β|} ≤ C/(ENNReal.ofReal L)^(2*m) := by
  obtain ⟨C,hC,hTail⟩ := exists_landscapeSHE_compact_short_mass_centered_tail Z mZ hD m hm
  refine ⟨C,hC,?_⟩
  intro T hT u v y s t R hst huv hdt hR hW hSmall L hL σ β d G
  let K := ∫ z in Icc (σ*u) (σ*v), fullChainKernel d z (σ*y)
  let B := (Real.log K+d/24)/β
  let H (ω : NoiseTests → ℝ) := compactLaplaceValue β u v (fun z => G z ω)+Real.log σ/β
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hd : 0 < d := mul_pos hT (sub_pos.mpr hst)
  have hHeat : |Real.log K| ≤ 2*d/R^2 := abs_log_fullHeatCompactMass_le hd hR hW hSmall
  have hBias : |B| ≤ (d/24+2*d/R^2)/β := by
    unfold B
    rw [abs_div,abs_of_pos hβ]
    apply div_le_div_of_nonneg_right _ hβ.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hd.le (by norm_num)),add_comm]
    exact add_le_add_right hHeat _
  have hEstimate := hTail hT u v y s t hst huv hdt L hL
  change whiteNoiseLaw {ω | (d/D)^(1/4:ℝ)*L^2/β < |H ω-B|} ≤ _ at hEstimate
  refine (measure_mono (t := {ω | (d/D)^(1/4:ℝ)*L^2/β < |H ω-B|}) ?_).trans hEstimate
  intro ω hω
  change (d/24+2*d/R^2+(d/D)^(1/4:ℝ)*L^2)/β < |H ω| at hω
  change (d/D)^(1/4:ℝ)*L^2/β < |H ω-B|
  have hTriangle : |H ω| ≤ |H ω-B|+|B| := by
    simpa only [sub_add_cancel] using abs_add_le (H ω-B) B
  rw [add_div] at hω
  linarith

end HalfSpaceKPZ.Polymer
