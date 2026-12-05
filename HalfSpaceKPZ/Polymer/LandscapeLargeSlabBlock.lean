module

public import HalfSpaceKPZ.Polymer.HalfBrownianCompactUpperTail
public import HalfSpaceKPZ.Polymer.LandscapeTemporalCutTail

/-! # Exponential short-slab log-mass tails for a single KPZ-width block -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- In a spatial window of width `t^(2/3)` ending at the terminal spatial
origin, the unweighted source mass has two-sided exponential height tails. -/
theorem exists_fullSHEInitialUnitMass_exp_tails_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (t : ℝ) (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ m : ℝ, 0 < m →
      whiteNoiseLaw {ω | fullSHEInitialUnitMass ht F ω < exp (-t/24-(m+2)*t^(1/3:ℝ))} ≤
        ENNReal.ofReal (C*exp (-c*m)) ∧
      whiteNoiseLaw {ω | exp (-t/24+(3*m+2)*t^(1/3:ℝ)) < fullSHEInitialUnitMass ht F ω} ≤
        ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_diagonal_endpoint_exp_tails F mF hLaw
  refine ⟨3*C,c,by positivity,hc,?_⟩
  intro t ht hκ m hm
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  have hS₁ : 1 ≤ S := by
    have hκ' : (t/2)^(1/3:ℝ) ≤ S := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    linarith
  let ε := ENNReal.ofReal (C*exp (-c*m))
  let Q := exp (-t/24-(m+1)*S)
  let L := exp (-(t- -t)/24+m*(t- -t)^(1/3:ℝ))
  have hLow₀ : whiteNoiseLaw {ω | quenchedSpaceTimeKernel F ω (0,0) (0,t) <
        ENNReal.ofReal (exp (-t/24-m*S))} ≤ ε := by
    have h := hTail 0 0 t ht (by simpa only [sub_zero] using hκ) m hm.le
    exact (le_add_of_nonneg_right bot_le).trans (by simpa only [sub_zero] using h)
  have hHigh₀ : whiteNoiseLaw {ω | L <
        F.kernel ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩ ω} ≤ ε := by
    have hκ' : 4 ≤ ((t- -t)/2)^(1/3:ℝ) := hκ.trans
      (rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    have h := hTail 0 (-t) t ((neg_lt_zero.mpr ht).trans ht) hκ' m hm.le
    have h' : whiteNoiseLaw {ω | ENNReal.ofReal L < quenchedSpaceTimeKernel F ω (0,-t) (0,t)}
        ≤ ε := (le_add_of_nonneg_left bot_le).trans h
    refine (measure_mono ?_).trans h'
    intro ω hω
    rw [mem_ofPred_eq,quenchedSpaceTimeKernel,dite_eq_left ((neg_lt_zero.mpr ht).trans ht)]
    have hlt : L < F.kernel ⟨((0,-t),(0,t)),mem_univ _,mem_univ _,(neg_lt_zero.mpr ht).trans ht⟩ ω := hω
    exact (ENNReal.ofReal_lt_ofReal_iff ((exp_pos _).trans hlt)).mpr hlt
  have hε : 2*ε+ε = ENNReal.ofReal (3*C*exp (-c*m)) := by
    unfold ε
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨?_,(fullSHEInitialUnitMass_upper_tail_le_of_endpoint_bounds F mF ht hS₁ hm hLow₀ hHigh₀).trans_eq hε⟩
  let W := Ioc (0:ℝ) (S^2)
  let e (x : ℝ) : SHEEndpointDomain univ := ⟨((x,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let g (x : ℝ) (ω : NoiseTests → ℝ) := W.indicator (fun z => F.kernel (e z) ω) x
  have me : Continuous e := ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have mg : Measurable (Function.uncurry g) := by
    have m : Measurable (fun p : ℝ × (NoiseTests → ℝ) => F.kernel (e p.1) p.2) :=
      mF.comp ((me.measurable.comp measurable_fst).prodMk measurable_snd)
    exact m.indicator (measurableSet_Ioc.preimage measurable_fst)
  have hg : ∀ᵐ ω ∂whiteNoiseLaw, (∀ x, 0 ≤ g x ω) ∧ IntegrableOn (fun x => g x ω) (Ioi 0) := by
    filter_upwards [F.ae_pos_full,F.ae_continuous_and_holder] with ω hp hCω
    have hI : IntegrableOn (fun x => F.kernel (e x) ω) W := by
      refine (((hCω.1.comp me).continuousOn.integrableOn_compact (μ := volume)
        (isCompact_Icc (a := (0:ℝ)) (b := S^2)))).mono_set Ioc_subset_Icc_self
    exact ⟨fun x => indicator_nonneg (fun z _ => (hp (e z)).le) x,
      ((integrable_indicator_iff measurableSet_Ioc).mpr hI).integrableOn⟩
  have hPt (x : ℝ) (hx : x ∈ W) : whiteNoiseLaw {ω | g x ω < Q} ≤ ε := by
    have mK (p : SHEEndpointDomain univ) : Measurable (F.kernel p) :=
      mF.comp (measurable_const.prodMk measurable_id)
    have hset : {ω | g x ω < Q} = (F.kernel (e x)) ⁻¹' Iio Q := by
      ext ω
      simp [g,hx]
    rw [hset,← Measure.map_apply (mK _) measurableSet_Iio,
      map_fullSHE_source_eq_parabolic_origin F mF ht x,
      Measure.map_apply ((mK (e 0)).const_mul (exp (-x^2/(2*t)))) measurableSet_Iio]
    refine (measure_mono ?_).trans hLow₀
    intro ω hω
    have hS₃ : S^3 = t := by
      unfold S
      rw [← rpow_mul_natCast ht.le,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]
    have hPar : x^2/(2*t) ≤ S := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ (S^2)^2 := pow_le_pow_left₀ hx.1.le hx.2 2
        _ = S*t := by rw [← hS₃]; ring
        _ ≤ S*(2*t) := by gcongr; linarith
    have hs : exp (-x^2/(2*t))*F.kernel (e 0) ω < Q := hω
    have hx₀ : F.kernel (e 0) ω < exp (-t/24-m*S) := by
      apply lt_of_mul_lt_mul_left _ (exp_nonneg (-x^2/(2*t)))
      refine hs.trans_le ?_
      rw [← exp_add]
      apply exp_le_exp.mpr
      calc
        -t/24-(m+1)*S = -S+(-t/24-m*S) := by ring
        _ ≤ -(x^2/(2*t))+(-t/24-m*S) := add_le_add (neg_le_neg hPar) le_rfl
        _ = _ := by ring
    rw [mem_ofPred_eq,quenchedSpaceTimeKernel,dite_eq_left ht]
    exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr hx₀
  have hI := measure_integral_lt_half_window_of_pointwise_tail whiteNoiseLaw g mg hg
    (sq_pos_of_pos hS) (exp_pos (-(t)/24-(m+1)*S)) ε hPt
  have hMass (ω : NoiseTests → ℝ) :
      (∫ x in Ioi 0, g x ω) = fullSHEInitialUnitMass ht F ω := by
    unfold g fullSHEInitialUnitMass fullSHEInitialMass
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self]
    simp [e,S]
  have hSmall : exp (-t/24-(m+2)*S) ≤ S^2/2*Q := by
    have hExp : 2 ≤ exp S := (show 2 ≤ S+1 by linarith).trans (add_one_le_exp S)
    have hExp' : exp (-S) ≤ (1:ℝ)/2 := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (by norm_num) hExp
    rw [show -t/24-(m+2)*S = -S+(-t/24-(m+1)*S) by ring,exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    refine hExp'.trans ?_
    exact div_le_div_of_nonneg_right (one_le_pow₀ hS₁) (by norm_num)
  refine (measure_mono (t := {ω | (∫ x in Ioi 0, g x ω) < S^2/2*Q}) ?_).trans (hI.trans ?_)
  · intro ω hω
    rw [mem_ofPred_eq,hMass]
    exact hω.trans_le hSmall
  · rw [← hε]
    exact le_add_of_nonneg_right bot_le

end HalfSpaceKPZ.Polymer
