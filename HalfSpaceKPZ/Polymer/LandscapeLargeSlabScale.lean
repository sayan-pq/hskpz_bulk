module

public import HalfSpaceKPZ.Polymer.LandscapeLargeSlabCompact
public import HalfSpaceKPZ.Polymer.LandscapeShortSlabCentering

/-! # Exponential compact short-slab tails at landscape scale -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem ae_landscapeSHE_compact_short_mass_eq_log_integral
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (T : ℝ) (hT : 0 < T) (u v y s t : ℝ) (hst : s < t), u < v →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω
      let M := ∫ z in Icc (σ*u) (σ*v),
          Z.kernel ⟨((z,T*s),(σ*y,T*t)),mem_univ _,mem_univ _,mul_lt_mul_of_pos_left hst hT⟩ ω
      0 < M ∧ compactLaplaceValue β u v G+Real.log σ/β =
        (Real.log M+T*(t-s)/24)/β := by
  filter_upwards [Z.ae_continuous_and_holder,Z.ae_pos_full,ae_landscapeSHE_compact_short_mass_eq_relative Z]
    with ω hc hp heq
  intro T hT u v y s t hst huv σ β G M
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have huv' : σ*u < σ*v := mul_lt_mul_of_pos_left huv hσ
  let hst' := mul_lt_mul_of_pos_left hst hT
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,T*s),(σ*y,T*t)),mem_univ _,mem_univ _,hst'⟩
  let k (z : ℝ) := fullChainKernel (T*t-T*s) z (σ*y)
  let K := ∫ z in Icc (σ*u) (σ*v), k z
  have he : Continuous e :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have hk : Continuous k := (continuous_heatKernel (T*t-T*s).toNNReal).comp (continuous_const.sub continuous_id)
  have hPos {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 < f z) : 0 < ∫ z in Icc (σ*u) (σ*v), f z := by
    have hi := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := σ*u) (b := σ*v))
    have hs : Function.support f = univ := eq_univ_of_forall fun z => (hf₀ z).ne'
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => (hf₀ z).le) hi,
      hs,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv')
  have hM : 0 < M := hPos (hc.1.comp he) (fun z => hp (e z))
  have hK : 0 < K := hPos hk (fun z => heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hst')).ne' _)
  refine ⟨hM,?_⟩
  have h := heq T hT u v y s t hst huv
  change _ = (Real.log (M/K)+Real.log K+T*(t-s)/24)/β at h
  rw [Real.log_div hM.ne' hK.ne',sub_add_cancel] at h
  exact h

/-- For physical duration at least 128, the compact short-slab contribution
has exponential tails at the macroscopic one-third-power time scale whenever
the window contains a KPZ-width block adjoining the terminal point. -/
theorem exists_landscapeSHE_compact_short_mass_exp_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {T : ℝ} (hT : 0 < T) (u v y s t : ℝ) (hst : s < t),
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let d := T*(t-s)
      let S := d^(1/3:ℝ)
      4 ≤ (d/2)^(1/3:ℝ) → u < v →
      Ioc (σ*y) (σ*y+S^2) ⊆ Icc (σ*u) (σ*v) →
      ∀ m : ℝ, 0 < m →
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
      whiteNoiseLaw {ω | (3*m+12)*(2:ℝ)^(1/3:ℝ)*(t-s)^(1/3:ℝ) <
        |compactLaplaceValue β u v (fun z => G z ω)+Real.log σ/β|} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHECompactSource_exp_tails_of_crossoverLaw Z mZ hLaw
  refine ⟨C,c,hC,hc,?_⟩
  intro T hT u v y s t hst σ β d S hκ huv hW m hm G
  let hst' := mul_lt_mul_of_pos_left hst hT
  let M (ω : NoiseTests → ℝ) := ∫ z in Icc (σ*u) (σ*v),
    Z.kernel ⟨((z,T*s),(σ*y,T*t)),mem_univ _,mem_univ _,hst'⟩ ω
  let b := (3*m+12)*S
  let L := {ω | M ω < exp (-d/24-b)}
  let U := {ω | exp (-d/24+b) < M ω}
  have hd : 0 < d := mul_pos hT (sub_pos.mpr hst)
  have hd' : T*t-T*s = d := by unfold d; ring
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hScale : b/β = (3*m+12)*(2:ℝ)^(1/3:ℝ)*(t-s)^(1/3:ℝ) := by
    unfold b S d β landscapeSHEInverseTemperature
    rw [Real.mul_rpow hT.le (sub_nonneg.mpr hst.le)]
    field_simp [(Real.rpow_pos_of_pos hT (1/3:ℝ)).ne',
      (Real.rpow_pos_of_pos two_pos (1/3:ℝ)).ne']
  have hProb := hTail (σ*u) (σ*v) (σ*y) (T*s) (T*t) hst'
    (by simpa only [hd'] using hκ) (by simpa only [hd'] using hW) m hm
  dsimp only at hProb
  rw [hd'] at hProb
  have hUnion : whiteNoiseLaw (L ∪ U) ≤ ENNReal.ofReal (C*exp (-c*m)) :=
    (measure_union_le _ _).trans hProb
  refine (measure_mono_ae (t := L ∪ U) ?_).trans hUnion
  filter_upwards [ae_landscapeSHE_compact_short_mass_eq_log_integral Z] with ω hω hFail
  have h := hω T hT u v y s t hst huv
  change 0 < M ω ∧ compactLaplaceValue β u v (fun z => G z ω)+Real.log σ/β =
    (Real.log (M ω)+d/24)/β at h
  change (3*m+12)*(2:ℝ)^(1/3:ℝ)*(t-s)^(1/3:ℝ) <
    |compactLaplaceValue β u v (fun z => G z ω)+Real.log σ/β| at hFail
  rw [← hScale,h.2,abs_div,abs_of_pos hβ,div_lt_div_iff_of_pos_right hβ,lt_abs] at hFail
  rcases hFail with hAbove | hBelow
  · right
    change exp (-d/24+b) < M ω
    rw [← Real.log_lt_log_iff (exp_pos _) h.1,log_exp]
    linarith
  · left
    change M ω < exp (-d/24-b)
    rw [← Real.log_lt_log_iff h.1 (exp_pos _),log_exp]
    linarith

end HalfSpaceKPZ.Polymer
