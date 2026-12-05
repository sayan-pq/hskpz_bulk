module

public import HalfSpaceKPZ.Polymer.HalfBrownianBlockShear
public import HalfSpaceKPZ.Polymer.BoundPhaseIntegrated
public import HalfSpaceKPZ.Probability.BrownianDrift

/-! # Half-Brownian upper tails from first-block mass bounds -/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem fullHalfBrownianMass_le_of_block_bounds {t s m : ℝ} (ht : 0 < t) (hs : 1 ≤ s)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ))
    (hPos : ∀ e, 0 < F.kernel e z.2)
    (hC : Continuous (fun e ↦ F.kernel e z.2))
    (hi : IntegrableOn (fun u ↦ fullHalfBrownianIntegrand ht F 0 0 u z) (Ioi 0))
    (hBrown : ∀ a : ℝ≥0, z.1 a ≤ m*s+(a:ℝ)/s)
    (hBlock : ∀ j : ℕ, fullSHEInitialMass ht F (halfBrownianBlock (s^2) j) 0 (fun _ ↦ 0) z.2 ≤
      exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s)) :
    fullHalfBrownianMass ht F 0 0 z ≤ exp (-t/24+(4*m+17)*s) := by
  let G (u : ℝ) := fullHalfBrownianIntegrand ht F 0 0 u z
  let K (u : ℝ) := F.kernel ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ z.2
  have hK : Continuous K := hC.comp (((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _)
  have hs₀ : 0 < s := by linarith
  have mB (j : ℕ) : MeasurableSet (halfBrownianBlock (s^2) j) := measurableSet_Ioc
  let A := exp (-t/24+(4*m+16)*s)
  have hSumA : Summable (fun j : ℕ ↦ A*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left A
  have hG : HasSum (fun j ↦ ∫ u in halfBrownianBlock (s^2) j, G u) (fullHalfBrownianMass ht F 0 0 z) := by
    have hsplit := hasSum_integral_iUnion mB (pairwiseDisjoint_halfBrownianBlock (sq_nonneg s))
      (f := G) (by rwa [iUnion_halfBrownianBlock (by positivity : 0 < s^2)])
    simpa only [iUnion_halfBrownianBlock (by positivity : 0 < s^2),G,fullHalfBrownianMass,fullSHEInitialMass,
      fullHalfBrownianIntegrand,zero_mul,add_zero] using hsplit
  rw [← hG.tsum_eq]
  calc
    _ ≤ ∑' j : ℕ, A*(1/2:ℝ)^j := by
      refine hG.summable.tsum_le_tsum (fun j ↦ ?_) hSumA
      let S := halfBrownianBlock (s^2) j
      have hsub : S ⊆ Ioi 0 := by
        rw [← iUnion_halfBrownianBlock (show 0 < s^2 by positivity)]
        exact subset_iUnion (halfBrownianBlock (s^2)) j
      have hiK : IntegrableOn K S := (hK.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      let e := exp ((m+(j:ℝ)+1)*s)
      have hle : (∫ u in S, G u) ≤ e*∫ u in S, K u := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hi.mono_set hsub) (hiK.const_mul _) (mB j) fun u hu ↦ ?_
        have hu₀ : 0 ≤ u := (hsub hu).le
        have hu' : u ≤ ((j:ℝ)+1)*s^2 := hu.2
        have hb := hBrown u.toNNReal
        rw [Real.coe_toNNReal _ hu₀] at hb
        have hdiv : u/s ≤ ((j:ℝ)+1)*s := (div_le_iff₀ hs₀).2 (by convert hu' using 1; ring)
        change exp (z.1 u.toNNReal+0*u)*K u ≤ e*K u
        apply mul_le_mul_of_nonneg_right _ (hPos _).le
        exact exp_le_exp.mpr (by linarith)
      have hKmass : (∫ u in S, K u) = fullSHEInitialMass ht F S 0 (fun _ ↦ 0) z.2 := by
        simp only [fullSHEInitialMass,exp_zero,one_mul,K]
      have hexp : exp ((-(j:ℝ))*s) ≤ (1/2:ℝ)^j := by
        have hExp : exp (-s) ≤ 1/2 := by
          rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
          norm_num
          exact (by linarith [Real.add_one_le_exp s] : (2:ℝ) ≤ exp s)
        rw [show -(j:ℝ)*s = (j:ℝ)*(-s) by ring,exp_natCast_mul]
        exact pow_le_pow_left₀ (exp_pos _).le hExp _
      calc
        _ ≤ e*∫ u in S, K u := hle
        _ ≤ e*exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s) := by
          rw [hKmass]
          exact mul_le_mul_of_nonneg_left (hBlock j) (exp_pos _).le
        _ ≤ A*exp (-(j:ℝ)*s) := by
          unfold e A
          rw [← exp_add,← exp_add,exp_le_exp]
          have hj : 4*m+3+4*(j:ℝ)-(j:ℝ)^2/2 ≤ 4*m+16-(j:ℝ) := by nlinarith [sq_nonneg ((j:ℝ)-5)]
          nlinarith [mul_le_mul_of_nonneg_right hj hs₀.le]
        _ ≤ A*(1/2:ℝ)^j := mul_le_mul_of_nonneg_left hexp (exp_pos _).le
    _ = 2*A := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)]; ring
    _ ≤ _ := by
      have hExp : (2:ℝ) ≤ exp s := by linarith [Real.add_one_le_exp s]
      refine (mul_le_mul_of_nonneg_right hExp (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring

/-- A uniform upper-tail bound for the first spatial block gives a
summable upper-tail bound for the half-Brownian mass on the whole half-line. -/
theorem measure_halfBrownianHeightScale_gt_le_of_unit_mass {t C m : ℝ} (ht : 0 < t)
    (hscale : 1 ≤ t^(1/3:ℝ)) (hm : 0 < m)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hUnit : ∀ q : ℝ, 0 < q → let s := t^(1/3:ℝ)
      whiteNoiseLaw {ω | exp (-t/24+(3*q+2)*s) < fullSHEInitialMass ht F (Ioc 0 (s^2)) 0 (fun _ ↦ 0) ω} ≤
        ENNReal.ofReal (C/q^2)) :
    brownianNoiseLaw {z | 4*m+17 < halfBrownianHeightScale ht F z} ≤
      ENNReal.ofReal (exp (-2*m)) + ∑' j : ℕ, ENNReal.ofReal (C/(m+j)^2) := by
  let s := t^(1/3:ℝ)
  have hs : 0 < s := rpow_pos_of_pos ht _
  let A : Set C(ℝ≥0,ℝ) := {p | m*s < brownianDriftSup (1/s) p}
  let e (j : ℕ) := exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s)
  let M (j : ℕ) := fun ω ↦ fullSHEInitialMass ht F (halfBrownianBlock (s^2) j) 0 (fun _ ↦ 0) ω
  let B (j : ℕ) : Set (NoiseTests → ℝ) := M j ⁻¹' Ioi (e j)
  have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_brownianDriftSup _)
  have mB j : MeasurableSet (B j) :=
    (measurable_fullSHEInitialMass ht F mF _ _ measurable_const measurable_id) measurableSet_Ioi
  have hA : brownianPathLaw A = ENNReal.ofReal (exp (-2*m)) := by
    rw [show brownianPathLaw A = ENNReal.ofReal (exp (-2*(m*s)*(1/s))) from
      measure_brownianDriftSup_gt (one_div_pos.mpr hs) (mul_pos hm hs)]
    congr 2
    field_simp [hs.ne']
  have hB (j : ℕ) : whiteNoiseLaw (B j) ≤ ENNReal.ofReal (C/(m+j)^2) := by
    let a : ℝ := j*s^2
    have ha : 0 ≤ a := by positivity
    have hPow : s^3 = t := by
      unfold s
      rw [← rpow_mul_natCast ht.le]
      norm_num
    have hp : a^2/(2*t) = (j:ℝ)^2*s/2 := by
      unfold a
      rw [← hPow]
      field_simp [hs.ne']
    have he : e j = exp ((-t/24+(3*(m+j)+2)*s)-a^2/(2*t)) := by
      unfold e
      rw [hp]
      congr 1
      ring
    have hS : halfBrownianBlock (s^2) j = Ioc a (a+s^2) := by
      unfold halfBrownianBlock a
      rw [add_mul,one_mul]
    change whiteNoiseLaw {ω | e j < M j ω} ≤ _
    simpa only [he,M,hS] using
      (measure_fullSHEInitialMass_block_gt_le (L := s^2) ht ha F mF (-t/24+(3*(m+j)+2)*s)).trans
        (hUnit (m+j) (add_pos_of_pos_of_nonneg hm (Nat.cast_nonneg _)))
  let A' : Set (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := Prod.fst ⁻¹' A
  let B' (j : ℕ) : Set (C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := Prod.snd ⁻¹' B j
  refine ((measure_mono_ae (t := A' ∪ ⋃ j, B' j) ?_).trans (measure_union_le _ _)).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full,
      Measure.quasiMeasurePreserving_snd.ae F.ae_continuous_and_holder,
      ae_integrableOn_fullHalfBrownianIntegrand ht F mF 0 0,
      Measure.quasiMeasurePreserving_fst.ae (ae_brownianDriftPath_le_sup (one_div_pos.mpr hs))] with z hPos hC hi hDrift hz
    by_contra hbad
    have hBrow : ∀ a : ℝ≥0, z.1 a ≤ m*s+(a:ℝ)/s := by
      intro a
      have h₀ : brownianDriftSup (1/s) z.1 ≤ m*s := le_of_not_gt (fun h ↦ hbad (Or.inl h))
      have hb := (hDrift a).trans h₀
      rw [one_div,mul_comm s⁻¹,← div_eq_mul_inv] at hb
      linarith
    have hG j : M j z.2 ≤ e j := le_of_not_gt (fun h ↦ hbad (Or.inr (mem_iUnion.mpr ⟨j,h⟩)))
    have hbound := fullHalfBrownianMass_le_of_block_bounds ht hscale F z hPos hC.1 hi hBrow hG
    have hpos : 0 < fullHalfBrownianMass ht F 0 0 z := by
      have hpos u : 0 < fullHalfBrownianIntegrand ht F 0 0 u z := mul_pos (exp_pos _) (hPos _)
      change 0 < ∫ u in Ioi (0:ℝ), fullHalfBrownianIntegrand ht F 0 0 u z
      apply (integral_pos_iff_support_of_nonneg (fun u ↦ (hpos u).le) hi).mpr
      have hSupp : Function.support (fun u ↦ fullHalfBrownianIntegrand ht F 0 0 u z) = univ :=
        eq_univ_of_forall (fun u ↦ (hpos u).ne')
      rw [hSupp,Measure.restrict_apply_univ,Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    change 4*m+17 < (log (fullHalfBrownianMass ht F 0 0 z)+t/24)/s at hz
    have hh := (lt_div_iff₀ hs).mp hz
    have hlog := Real.log_le_log hpos hbound
    rw [Real.log_exp] at hlog
    linarith
  · have hA' := (measurePreserving_fst (μ := brownianPathLaw) (ν := whiteNoiseLaw)).measure_preimage mA.nullMeasurableSet
    have hB' (j : ℕ) := (measurePreserving_snd (μ := brownianPathLaw) (ν := whiteNoiseLaw)).measure_preimage (mB j).nullMeasurableSet
    change brownianNoiseLaw A' + brownianNoiseLaw (⋃ j, B' j) ≤ _
    rw [show brownianNoiseLaw A' = brownianPathLaw A from hA',hA]
    apply add_le_add_right
    refine (measure_iUnion_le B').trans (tsum_le_tsum fun j ↦ ?_)
    rw [show brownianNoiseLaw (B' j) = whiteNoiseLaw (B j) from hB' j]
    exact hB j

end HalfSpaceKPZ.Polymer
