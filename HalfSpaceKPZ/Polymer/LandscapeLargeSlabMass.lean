module

public import HalfSpaceKPZ.Polymer.LandscapeLargeSlabBlock
public import HalfSpaceKPZ.Polymer.HalfBrownianBlockShear

/-! # Summing the parabolically suppressed short-slab blocks -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The full source profile in a fixed positive-duration full-space slab is
integrable almost surely. Tonelli reduces its mean mass to the heat kernel. -/
theorem ae_integrable_fullSHEOriginSource
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      Integrable (fun z : ℝ => Z.kernel ⟨((z,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω) := by
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  let G (ω : NoiseTests → ℝ) (z : ℝ) := Z.kernel (e z) ω
  have me : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have mG : Measurable (Function.uncurry G) :=
    mZ.comp ((me.comp measurable_snd).prodMk measurable_fst)
  have mG' : Measurable (Function.uncurry (fun ω z => ENNReal.ofReal (G ω z))) :=
    ENNReal.measurable_ofReal.comp mG
  have hOne (z : ℝ) : (∫⁻ ω, ENNReal.ofReal (G ω z) ∂whiteNoiseLaw) =
      ENNReal.ofReal (heatKernel t.toNNReal (0-z)) := by
    have hG : Integrable (fun ω => G ω z) whiteNoiseLaw := by
      change Integrable (Z.kernel (e z)) whiteNoiseLaw
      let K := sheChaosKernel (fullSHEKernelBound ((e z).val.2.2-(e z).val.1.2)) (e z).property.2.2
      exact ((Lp.memLp K).integrable (by norm_num)).congr (Z.ae_eq (e z))
    have hC : (∫ ω, G ω z ∂whiteNoiseLaw) = heatKernel t.toNNReal (0-z) := by
      change (∫ ω, Z.kernel (e z) ω ∂whiteNoiseLaw) = _
      rw [integral_congr_ae (Z.ae_eq (e z)).symm,integral_sheChaosKernel]
      simp [e,fullChainKernel]
    rw [← ofReal_integral_eq_lintegral_ofReal hG (Z.ae_pos_full.mono fun ω h => (h (e z)).le),hC]
  have hInt : (∫⁻ ω, ∫⁻ z, ENNReal.ofReal (G ω z) ∂volume ∂whiteNoiseLaw) = 1 := by
    rw [lintegral_lintegral_swap mG'.aemeasurable]
    simp_rw [hOne,zero_sub,heatKernel_neg]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel _)
      (ae_of_all _ fun _ => heatKernel_nonneg _ _),integral_heatKernel (Real.toNNReal_pos.mpr ht).ne',
      ENNReal.ofReal_one]
  have mK : Measurable (fun ω => ∫⁻ z, ENNReal.ofReal (G ω z) ∂volume) :=
    mG'.lintegral_prod_right
  have hFin := ae_lt_top' mK.aemeasurable (hInt ▸ ENNReal.one_ne_top)
  filter_upwards [hFin,Z.ae_pos_full] with ω hFinω hPos
  refine ⟨(mG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  change (∫⁻ z, ‖G ω z‖ₑ ∂volume) < ∞
  have hAbs (z : ℝ) : |G ω z| = G ω z := abs_of_nonneg (hPos (e z)).le
  simpa only [Real.eNorm_eq_ofReal_abs,hAbs] using hFinω

private theorem fullSHEInitialPositiveMass_le_of_block_bounds {t : ℝ} (ht : 0 < t)
    (s m : ℝ) (hs : 1 ≤ s) (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (ω : NoiseTests → ℝ)
    (hI : Integrable (fun z : ℝ => Z.kernel ⟨((z,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω))
    (hBlock : ∀ j : ℕ, fullSHEInitialMass ht Z (halfBrownianBlock (s^2) j) 0 (fun _ => 0) ω ≤
      exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s)) :
    fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0) ω ≤ exp (-t/24+(3*m+11)*s) := by
  let K (z : ℝ) := Z.kernel ⟨((z,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let A := exp (-t/24+(3*m+10)*s)
  have hSumA : Summable (fun j : ℕ => A*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left A
  have hS : HasSum (fun j => ∫ z in halfBrownianBlock (s^2) j, K z)
      (fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0) ω) := by
    have hi := hasSum_integral_iUnion (s := halfBrownianBlock (s^2)) (fun _ => measurableSet_Ioc)
      (pairwiseDisjoint_halfBrownianBlock (sq_nonneg s)) (f := K) hI.integrableOn
    rw [iUnion_halfBrownianBlock (sq_pos_of_pos hs₀)] at hi
    simpa only [fullSHEInitialMass,exp_zero,one_mul] using hi
  have hExp : (2:ℝ) ≤ exp s := by linarith [Real.add_one_le_exp s]
  have hExp' : exp (-s) ≤ (1:ℝ)/2 := by rw [exp_neg,one_div]; exact inv_anti₀ (by norm_num) hExp
  rw [← hS.tsum_eq]
  calc
    _ ≤ ∑' j : ℕ, A*(1/2:ℝ)^j := by
      apply hS.summable.tsum_le_tsum _ hSumA
      intro j
      calc
        _ ≤ exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s) := by
          simpa only [fullSHEInitialMass,exp_zero,one_mul,K] using hBlock j
        _ ≤ A*exp (-(j:ℝ)*s) := by
          unfold A
          rw [← exp_add,exp_le_exp]
          have hj : 3*(m+j)+2-(j:ℝ)^2/2 ≤ 3*m+10-(j:ℝ) := by nlinarith [sq_nonneg ((j:ℝ)-4)]
          nlinarith [mul_le_mul_of_nonneg_right hj hs₀.le]
        _ ≤ A*(1/2:ℝ)^j := by
          rw [show -(j:ℝ)*s = (j:ℝ)*(-s) by ring,exp_natCast_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hExp' _) (exp_pos _).le
    _ = 2*A := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)]; ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hExp (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring

/-- The parabolic block penalty upgrades the one-block bound to the entire
positive half-line of source positions. -/
theorem exists_fullSHEInitialPositiveMass_exp_upper_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (t : ℝ) (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ m : ℝ, 0 < m →
      whiteNoiseLaw {ω | exp (-t/24+(3*m+11)*t^(1/3:ℝ)) <
        fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0) ω} ≤ ENNReal.ofReal (C*exp (-c*m)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHEInitialUnitMass_exp_tails_of_crossoverLaw Z mZ hLaw
  let a := exp (-c)
  have ha : 0 < a := exp_pos _
  have ha₁ : a < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  refine ⟨C/(1-a),c,div_pos hC (sub_pos.mpr ha₁),hc,?_⟩
  intro t ht hκ m hm
  let s := t^(1/3:ℝ)
  have hs : 0 < s := rpow_pos_of_pos ht _
  have hs₁ : 1 ≤ s := by
    have h := rpow_le_rpow (show 0 ≤ t/2 by positivity) (show t/2 ≤ t by linarith)
      (show 0 ≤ (1/3:ℝ) by norm_num)
    linarith
  have hs₃ : s^3 = t := by
    unfold s
    rw [← rpow_mul_natCast ht.le,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]
  let B (j : ℕ) : Set (NoiseTests → ℝ) := {ω |
    exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s) <
      fullSHEInitialMass ht Z (halfBrownianBlock (s^2) j) 0 (fun _ => 0) ω}
  have hB (j : ℕ) : whiteNoiseLaw (B j) ≤ ENNReal.ofReal (C*exp (-c*(m+j))) := by
    have hJ : ((j:ℝ)*s^2)^2/(2*t) = (j:ℝ)^2/2*s := by
      rw [← hs₃]
      field_simp [hs.ne']
    have he : -t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s =
        -t/24+(3*(m+j)+2)*s-((j:ℝ)*s^2)^2/(2*t) := by rw [hJ]; ring
    unfold B
    rw [he]
    have hh : halfBrownianBlock (s^2) j = Ioc ((j:ℝ)*s^2) ((j:ℝ)*s^2+s^2) := by
      unfold halfBrownianBlock
      rw [add_mul,one_mul]
    rw [hh]
    exact (measure_fullSHEInitialMass_block_gt_le (L := s^2) ht (by positivity) Z mZ
      (-t/24+(3*(m+j)+2)*s)).trans (hTail t ht hκ _ (by positivity)).2
  have hBk : whiteNoiseLaw {ω | exp (-t/24+(3*m+11)*s) <
      fullSHEInitialMass ht Z (Ioi 0) 0 (fun _ => 0) ω} ≤ whiteNoiseLaw (⋃ j, B j) := by
    apply measure_mono_ae
    filter_upwards [ae_integrable_fullSHEOriginSource Z mZ ht] with ω hI hω
    by_contra hOut
    have hGood (j : ℕ) :
        fullSHEInitialMass ht Z (halfBrownianBlock (s^2) j) 0 (fun _ => 0) ω ≤
          exp (-t/24+(3*(m+j)+2-(j:ℝ)^2/2)*s) :=
      le_of_not_gt fun hj => hOut (mem_iUnion.mpr ⟨j,hj⟩)
    exact (not_lt_of_ge (fullSHEInitialPositiveMass_le_of_block_bounds ht s m hs₁ Z ω hI hGood)) hω
  refine (hBk.trans (measure_iUnion_le B)).trans ((tsum_le_tsum hB).trans_eq ?_)
  have hExp (j : ℕ) : exp (-c*(m+j)) = exp (-c*m)*a^j := by
    rw [mul_add,exp_add,show -c*(j:ℝ) = (j:ℝ)*(-c) by ring,exp_natCast_mul]
  simp_rw [hExp,← mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ C*exp (-c*m)),
    ENNReal.ofReal_pow ha.le]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 ha.le,← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr ha₁)]
  congr 1
  ring

end HalfSpaceKPZ.Polymer
