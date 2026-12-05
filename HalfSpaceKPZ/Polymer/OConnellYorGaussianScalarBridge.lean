module

public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeWick
public import HalfSpaceKPZ.Polymer.OConnellYorHigherChaosKernel
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLimit
public import HalfSpaceKPZ.Probability.SHEContinuousVersions

/-! # The first coalescing Gaussian chaos is the full-space SHE -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyGaussianEntranceDensity_one (t : ℝ) (z : Fin 1 → ℝ) :
    oyGaussianEntranceDensity t z = heatKernel t.toNNReal (z 0) := by
  simp [oyGaussianEntranceDensity,Matrix.vandermonde]

private theorem oyGaussianConsecutiveNormalizer_one (t x : ℝ) :
    oyGaussianConsecutiveNormalizer 1 t x = heatKernel t.toNNReal x := by
  simp [oyGaussianConsecutiveNormalizer]

private theorem oyGaussianTransition_one (t : ℝ) (z w : Fin 1 → ℝ) :
    oyGaussianTransition t z w = heatKernel t.toNNReal (w 0-z 0) := by
  rw [oyGaussianTransition,Matrix.det_fin_one]
  rfl

private theorem oyGaussianBridgeStripOccupation_zero {r : ℕ}
    (u : Fin (r+1) → ℝ) (t x : ℝ) (z : Fin (r+1) → ℝ) :
    oyGaussianBridgeStripOccupation 0 u t x z =
      (heatKernel (u 0).toNNReal (z 0) *
        (∏ j : Fin r, heatKernel (u j.succ-u j.castSucc).toNNReal (z j.succ-z j.castSucc)) *
        heatKernel (t-u (Fin.last r)).toNNReal (-x-z (Fin.last r))) / heatKernel t.toNNReal (-x) := by
  have h0 : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) := by
    rw [Measure.volume_pi_eq_dirac]
    infer_instance
  have hP : IsProbabilityMeasure (volume : Measure (Fin (r+1) → Fin 0 → ℝ)) := inferInstance
  let : Unique (Fin (r+1) → Fin (0+1)) := {
    default := fun _ ↦ 0
    uniq := fun f ↦ funext fun j ↦ Fin.ext (by have := (f j).isLt; omega) }
  have hI (i : Fin (r+1) → Fin 1) (v : Fin (r+1) → Fin 0 → ℝ) :
      oyInsertCutCoordinates i (fun j ↦ -z j) v = fun j _ ↦ -z j := by
    funext j l
    rw [← Subsingleton.elim (i j) l,oyInsertCutCoordinates,Fin.insertNth_apply_same]
  unfold oyGaussianBridgeStripOccupation
  simp_rw [hI]
  rw [Fintype.sum_unique,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold oyGaussianCylinderDensity
  have hh : ∀ j : Fin (r+1), StrictMono (fun _ : Fin 1 ↦ -z j) := fun j _ _ h ↦ (not_lt_of_ge (Subsingleton.elim _ _).le h).elim
  simp only [ite_eq_left hh,oyGaussianEntranceDensity_one,oyGaussianTransition_one,Nat.zero_add,
    oyGaussianConsecutiveNormalizer_one]
  simp only [heatKernel_neg]
  have he (j : Fin r) : -z j.succ- -z j.castSucc = -(z j.succ-z j.castSucc) := by ring
  simp_rw [he,heatKernel_neg]
  rw [show x- -z (Fin.last r) = -(-x-z (Fin.last r)) by ring,heatKernel_neg]

private theorem kernelChain_eq_product_initial_middle_terminal {r : ℕ} {t y : ℝ}
    {z : Fin (r+1) → ℝ × ℝ} (hO : z ∈ orderedSimplex (r+1))
    (hI : ∀ j, (z j).2 ∈ Ioo 0 t) :
    kernelChain fullChainKernel (r+1) (0,0) (y,t) z =
      heatKernel (z 0).2.toNNReal (z 0).1 *
        (∏ j : Fin r, heatKernel ((z j.succ).2-(z j.castSucc).2).toNNReal ((z j.succ).1-(z j.castSucc).1)) *
        heatKernel (t-(z (Fin.last r)).2).toNNReal (y-(z (Fin.last r)).1) := by
  rw [kernelChain_eq_explicit_product hO hI,Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons,Fin.snoc_castSucc,Fin.cons_zero,
    Fin.cons_succ,sub_zero,Function.comp_apply,Fin.succ_last,Fin.snoc_last,mul_assoc,
    Fin.castSucc_succ]
  simp only [← Fin.succ_last r,Fin.cons_succ,Function.comp_apply]
  have hZero (p : Fin (r+1) → ℝ) (a : ℝ) : Fin.snoc (α := fun _ ↦ ℝ) p a 0 = p 0 := by
    change Fin.snoc (α := fun _ ↦ ℝ) p a (0 : Fin (r+1)).castSucc = p 0
    exact Fin.snoc_castSucc (α := fun _ : Fin (r+2) ↦ ℝ) a p 0
  have hNext (p : Fin (r+1) → ℝ) (a : ℝ) (j : Fin r) :
      Fin.snoc (α := fun _ ↦ ℝ) p a j.castSucc.succ = p j.succ := by
    rw [Fin.succ_castSucc,Fin.snoc_castSucc]
  simp only [hZero,hNext,Function.comp_apply]

/-- The first ranked Gaussian bridge coefficient is the heat-chain
coefficient of the full-space SHE, with physical endpoint `-x`. -/
theorem oyGaussianCoalescingOrderCoefficient_zero_eq_SHE (r : ℕ) (t x : ℝ)
    (z : Fin (r+1) → ℝ × ℝ) :
    oyGaussianCoalescingOrderCoefficient 0 r t x z = oyNormalizedSHEOrderKernel (r+1) t 0 (-x) z := by
  by_cases hz : z ∈ oyCoalescingTimeSupport (r+1) t
  · rw [oyGaussianCoalescingOrderCoefficient,indicator_of_mem hz,oyGaussianBridgeStripOccupation_zero,
      oyNormalizedSHEOrderKernel,kernelChain_eq_product_initial_middle_terminal hz.1 (mem_iInter.mp hz.2),sub_zero]
  · rw [oyGaussianCoalescingOrderCoefficient,indicator_of_notMem hz,oyNormalizedSHEOrderKernel]
    have hK : kernelChain fullChainKernel (r+1) (0,0) (-x,t) z = 0 := by
      by_contra hNz
      have h := kernelChain_nonzero_timeOrder hNz
      exact hz ⟨h.1,mem_iInter.mpr h.2⟩
    rw [hK,zero_div]

/-- The first limit is exactly the full-space SHE kernel divided by its
heat kernel, in the physical endpoint coordinates of the common coupling. -/
theorem oyGaussianCoalescingWickLimit_zero_eq_fullSHE {t : ℝ} (ht : 0 < t) (x : ℝ) :
    oyGaussianCoalescingWickLimit 0 t x ht = (heatKernel t.toNNReal (-x))⁻¹ • fullSHEKernel 0 0 t (-x) ht := by
  let A := (heatKernel t.toNNReal (-x))⁻¹
  let G : ∀ n, OrderedWienerTests n
    | 0 => orderedWickTest 0 0
    | r+1 => oyGaussianCoalescingWienerTest 0 r t x ht
  let H (n : ℕ) := kernelChainTest (a := (0,0)) (b := (-x,t)) (fullSHEKernelBound (t-0)) ht n
  have hH (n : ℕ) : ⇑(A • H n).val =ᵐ[volume] oyNormalizedSHEOrderKernel n t 0 (-x) := by
    filter_upwards [Lp.coeFn_smul A (H n).val,
      coeFn_kernelChainTest (a := (0,0)) (b := (-x,t)) (fullSHEKernelBound (t-0)) ht n] with z hz h
    change (A • (H n).val) z = _
    rw [hz,Pi.smul_apply,smul_eq_mul,show (H n).val z = _ from h,oyNormalizedSHEOrderKernel,sub_zero,
      div_eq_inv_mul]
  have hTests (n : ℕ) : G n = A • H n := by
    apply Subtype.ext
    apply Lp.ext
    apply EventuallyEq.trans ?_ ((hH n).symm)
    cases n with
    | zero =>
      filter_upwards [coeFn_orderedWickTest (0 : NoiseTests) 0] with z hz
      have hO : z ∈ orderedSimplex 0 := fun i ↦ Fin.elim0 i
      change (orderedWickTest 0 0).val z = _
      rw [hz,indicator_of_mem hO,Fin.prod_univ_zero,oyNormalizedSHEOrderKernel,kernelChain,fullChainKernel,sub_zero,sub_zero]
      exact (div_self (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' (-x)).ne').symm
    | succ r =>
      exact (ae_oyGaussianCoalescingWienerTest 0 r t x ht).trans
        (ae_of_all _ (oyGaussianCoalescingOrderCoefficient_zero_eq_SHE r t x))
  unfold oyGaussianCoalescingWickLimit fullSHEKernel
  change (∑' n,orderedWienerIntegral n (G n)) = A • sheChaosKernel (a := (0,0)) (b := (-x,t))
    (fullSHEKernelBound (t-0)) ht
  simp_rw [hTests,LinearIsometry.map_smul]
  change (∑' n, A • sheChaosTerm (a := (0,0)) (b := (-x,t)) (fullSHEKernelBound (t-0)) ht n) = _
  rw [tsum_const_smul'',← sheChaosKernel_eq_tsum]

/-- The top continuum ranked log, with its Gaussian normalizer restored,
is the logarithm of the actual full-space SHE kernel. -/
theorem ae_oyGaussianCoalescingRankedLog_zero_eq_log_fullSHE {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (fun ω ↦ oyGaussianCoalescingRankedLog 0 t x ht ω) =ᵐ[whiteNoiseLaw]
      fun ω ↦ Real.log (fullSHEKernel 0 0 t (-x) ht ω) := by
  have hK := heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' (-x)
  simp only [oyGaussianCoalescingRankedLog,oyGaussianConsecutiveNormalizer_one,
    oyGaussianCoalescingWickLimit_zero_eq_fullSHE]
  filter_upwards [Lp.coeFn_smul (heatKernel t.toNNReal (-x))⁻¹ (fullSHEKernel 0 0 t (-x) ht)]
    with ω hω
  rw [hω,Pi.smul_apply,smul_eq_mul,← heatKernel_neg t.toNNReal x,
    mul_inv_cancel_left₀ hK.ne']

/-- The top ranked finite-query field agrees with any actual continuous
full-space SHE version on the same noise, in physical endpoint coordinates. -/
theorem ae_oyGaussianCoalescingRankedLog_zero_eq_log_continuousSHE
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (fun ω ↦ oyGaussianCoalescingRankedLog 0 t (-x) ht ω) =ᵐ[whiteNoiseLaw]
      fun ω ↦ Real.log (Z.kernel ⟨((0,0),(x,t)),by exact ⟨mem_univ _,mem_univ _,ht⟩⟩ ω) := by
  let p : SHEEndpointDomain univ := ⟨((0,0),(x,t)),⟨mem_univ _,mem_univ _,ht⟩⟩
  have hZ : ⇑(fullSHEKernel 0 0 t x ht) =ᵐ[whiteNoiseLaw] Z.kernel p := Z.ae_eq p
  have hLog := (ae_oyGaussianCoalescingRankedLog_zero_eq_log_fullSHE ht (-x))
  filter_upwards [hLog,hZ] with ω h hZω
  simpa only [neg_neg,hZω] using h

end HalfSpaceKPZ.Polymer
