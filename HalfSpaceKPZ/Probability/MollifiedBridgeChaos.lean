module

public import HalfSpaceKPZ.Probability.BridgeContinuous
public import HalfSpaceKPZ.Probability.MollifierMeasure
public import HalfSpaceKPZ.Probability.OrderedSpatialSmoothing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Wick averages of mollified heat-kernel bridges -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

variable {a b : SpaceTime} {D : Type*} [MeasurableSpace D]

/-- The mollified noise test of one member of a measurable bridge family. -/
@[expose] def bridgePathNoiseTest (ρ : SpatialMollifier) (hab : a.2 < b.2) {B : D → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B)) (d : D) : NoiseTests :=
  mollifiedPathNoiseTest ρ hab (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d))

private def pathCoefficient (ρ : SpatialMollifier) (a b : SpaceTime)
    (B : D → ℝ → ℝ) (n : ℕ) (q : D × (Fin n → SpaceTime)) : ℝ :=
  (orderedSimplex n).indicator (fun z ↦ ∏ j, mollifiedPathTest ρ a.2 b.2 (B q.1) (z j)) q.2

private theorem measurable_pathCoefficient (ρ : SpatialMollifier) {B : D → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ) :
    Measurable (pathCoefficient ρ a b B n) := by
  classical
  change Measurable (fun q : D × (Fin n → SpaceTime) ↦
    if q.2 ∈ orderedSimplex n then ∏ j, mollifiedPathTest ρ a.2 b.2 (B q.1) (q.2 j) else 0)
  refine Measurable.ite ((measurableSet_orderedSimplex n).preimage measurable_snd)
    (Finset.measurable_prod _ fun j _ ↦ ?_) measurable_const
  have hZ : Measurable (fun q : D × (Fin n → SpaceTime) ↦ q.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  refine (ρ.measurable.comp (hZ.fst.sub (hB.comp (measurable_fst.prodMk hZ.snd)))).ite
    (measurableSet_Ioo.preimage hZ.snd) measurable_const

private theorem ae_pathCoefficient (ρ : SpatialMollifier) (hab : a.2 < b.2) {B : D → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ) (d : D) :
    ⇑(orderedWickTest (bridgePathNoiseTest ρ hab hB d) n).val =ᵐ[volume]
      fun z ↦ pathCoefficient ρ a b B n (d,z) := by
  have h := coeFn_mollifiedPathNoiseTest ρ hab
    (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d))
  have he := Measure.ae_eq_pi (μ := fun _ : Fin n ↦ (volume : Measure SpaceTime))
    (fun _ ↦ h)
  filter_upwards [coeFn_orderedWickTest (bridgePathNoiseTest ρ hab hB d) n,he] with z hz hZ
  rw [hz]
  by_cases hs : z ∈ orderedSimplex n
  · simp only [pathCoefficient, indicator_of_mem hs]
    exact Finset.prod_congr rfl fun j _ ↦ congrFun hZ j
  · simp [pathCoefficient, indicator_of_notMem hs]

private theorem integral_pathCoefficient_eq_shift {p : ℝ → ℝ → ℝ → ℝ}
    (H : GaussianKernelBound p (b.2-a.2)) (hab : a.2 < b.2)
    (hpos : 0 < p (b.2-a.2) a.1 b.1) (ρ : SpatialMollifier)
    {P : Measure D} {B : D → ℝ → ℝ} (hB : Measurable (Function.uncurry B))
    (hLaw : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ →
      P.map (fun d j ↦ B (d) (τ j).val) = bridgeSkeletonLaw (p := p) a b (Subtype.val ∘ τ))
    {n : ℕ} (z : Fin n → SpaceTime) :
    (∫ d, pathCoefficient ρ a b B n (d,z) ∂P) =
      (p (b.2-a.2) a.1 b.1)⁻¹ * ∫ u, kernelChain p n a b (fun j ↦ ((z j).1+u j,(z j).2))
        ∂ρ.shiftLawPi n := by
  let τ (j : Fin n) := (z j).2
  let k := bridgePositionDensity p a b τ
  let c := p (b.2-a.2) a.1 b.1
  by_cases ht : StrictMono τ ∧ ∀ j, τ j ∈ Ioo a.2 b.2
  swap
  · have hZero (u : Fin n → ℝ) : kernelChain p n a b (fun j ↦ ((z j).1+u j,(z j).2)) = 0 :=
      not_ne_iff.mp (fun h ↦ ht (kernelChain_nonzero_timeOrder (z := fun j ↦ ((z j).1+u j,(z j).2)) h))
    have hZ (d : D) : pathCoefficient ρ a b B n (d,z) = 0 := by
      by_cases hm : z ∈ orderedSimplex n
      · have hx : ∃ j, τ j ∉ Ioo a.2 b.2 := not_forall.mp fun h ↦ ht ⟨hm,h⟩
        obtain ⟨j,hj⟩ := hx
        rw [pathCoefficient, indicator_of_mem hm, Finset.prod_eq_zero (Finset.mem_univ j)]
        exact indicator_of_notMem hj _
      · exact indicator_of_notMem hm _
    simp only [hZ,hZero,integral_zero,mul_zero]
  let σ (j : Fin n) : Ioo a.2 b.2 := ⟨τ j,ht.2 j⟩
  let E (d : D) (j : Fin n) := B d (τ j)
  let Q (x : Fin n → ℝ) := ∏ j, ρ.pdf ((z j).1-x j)
  have hE : Measurable E := Measurable.of_eval fun j ↦ hB.comp (measurable_id.prodMk measurable_const)
  have hQ : Measurable Q := Finset.measurable_prod _ fun j _ ↦
    ρ.measurable.comp (measurable_const.sub (measurable_pi_apply j))
  have hmap : P.map E = bridgeSkeletonLaw (p := p) a b τ := hLaw σ ht.1
  have hfun (d : D) : pathCoefficient ρ a b B n (d,z) = Q (E d) := by
    rw [pathCoefficient, indicator_of_mem (show z ∈ orderedSimplex n from ht.1)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [mollifiedPathTest, indicator_of_mem (ht.2 j), E, τ]
  rw [integral_congr_ae (ae_of_all _ hfun), ← integral_map hE.aemeasurable hQ.aestronglyMeasurable, hmap]
  let F (x : Fin n → ℝ) := ENNReal.ofReal (k x / c)
  have hk : Measurable k := (measurable_kernelChain H.measurable n).comp
    (measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval fun j ↦
      (measurable_pi_apply j).prodMk measurable_const)))
  have hk₀ (x : Fin n → ℝ) : 0 ≤ k x := kernelChain_nonneg H.nonneg hab _
  have hF : Measurable F := (hk.div_const c).ennreal_ofReal
  change (∫ x, Q x ∂volume.withDensity F) = _
  rw [integral_withDensity_eq_integral_toReal_smul hF (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ρ.shiftLawPi_eq_withDensity]
  let G (u : Fin n → ℝ) := ENNReal.ofReal (∏ j, ρ.pdf (-u j))
  have hG : Measurable G := (Finset.measurable_prod _ fun j _ ↦
    ρ.measurable.comp (measurable_pi_apply j).neg).ennreal_ofReal
  change (∫ x, (F x).toReal • Q x) = c⁻¹ * ∫ u, k (fun j ↦ (z j).1+u j) ∂volume.withDensity G
  rw [integral_withDensity_eq_integral_toReal_smul hG (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  let e := MeasurableEquiv.addLeft (fun j ↦ (z j).1)
  have he := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) (fun j ↦ (z j).1)
  rw [← he.integral_comp e.measurableEmbedding (fun x ↦ (F x).toReal • Q x)]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  have hQe : Q ((fun j ↦ (z j).1)+u) = ∏ j, ρ.pdf (-u j) := by
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [Pi.add_apply]
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  simp only [smul_eq_mul]
  change (F ((fun j ↦ (z j).1)+u)).toReal * Q ((fun j ↦ (z j).1)+u) =
    c⁻¹ * ((G u).toReal * k (fun j ↦ (z j).1+u j))
  rw [hQe, show (F ((fun j ↦ (z j).1)+u)).toReal = _ from
    ENNReal.toReal_ofReal (div_nonneg (hk₀ _) hpos.le),
    show (G u).toReal = _ from ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ ρ.nonneg _)]
  change k (fun j ↦ (z j).1+u j) / c * (∏ j, ρ.pdf (-u j)) =
    c⁻¹ * ((∏ j, ρ.pdf (-u j)) * k (fun j ↦ (z j).1+u j))
  ring

/-- Each Wick bridge coefficient is the translation average of the
corresponding deterministic heat-chain coefficient, divided by the endpoint
heat kernel. -/
theorem integral_orderedWickTest_pathTest_eq {p : ℝ → ℝ → ℝ → ℝ}
    (H : GaussianKernelBound p (b.2-a.2)) (hab : a.2 < b.2)
    (hpos : 0 < p (b.2-a.2) a.1 b.1) (ρ : SpatialMollifier)
    {P : Measure D} [IsProbabilityMeasure P] {B : D → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B))
    (hLaw : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ →
      P.map (fun d j ↦ B d (τ j).val) = bridgeSkeletonLaw (p := p) a b (Subtype.val ∘ τ))
    (n : ℕ) :
    (∫ d, orderedWickTest (bridgePathNoiseTest ρ hab hB d) n ∂P) =
      (p (b.2-a.2) a.1 b.1)⁻¹ • smoothOrderedWienerTest (ρ.shiftLawPi n) (kernelChainTest H hab n) := by
  let f := bridgePathNoiseTest ρ hab hB
  let F (d : D) := orderedWickTest (f d) n
  have hf : StronglyMeasurable f := stronglyMeasurable_mollifiedPathNoiseTest ρ hab hB
  have hF (d : D) : ‖f d‖ ≤ √((b.2-a.2)*∫ x, ρ.pdf x ^ 2) := by
    rw [← norm_sq_mollifiedPathNoiseTest ρ hab
      (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d)), Real.sqrt_sq (norm_nonneg _)]
    exact le_rfl
  have hI := integrable_whiteNoiseWickExpL2_comp (ν := P) hf (ae_of_all _ hF)
  have hFI : Integrable F P := ((orderedWienerCoefficient n).integrable_comp hI).congr
    (ae_of_all _ fun _ ↦ orderedWienerCoefficient_whiteNoiseWickExpL2 n _)
  let L := (OrderedWienerTests n).subtypeL
  apply Subtype.ext
  apply Lp.ext
  have hRep : ⇑(L (∫ d, F d ∂P)) =ᵐ[volume] fun z ↦ ∫ d, pathCoefficient ρ a b B n (d,z) ∂P := by
    rw [← L.integral_comp_comm hFI]
    exact coeFn_integral_L2_eq_integral_pointwise (measurable_pathCoefficient ρ hB n)
      (fun d ↦ (ae_pathCoefficient ρ hab hB n d).symm) (L.integrable_comp hFI)
  have hMeas : Measurable (kernelChain p n a b) := (measurable_kernelChain H.measurable n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hSmooth := coeFn_smoothOrderedWienerTest (ρ.shiftLawPi n) (kernelChainTest H hab n)
    hMeas (coeFn_kernelChainTest H hab n)
  have hmul := Lp.coeFn_smul (p (b.2-a.2) a.1 b.1)⁻¹
    (smoothOrderedWienerTest (ρ.shiftLawPi n) (kernelChainTest H hab n)).val
  filter_upwards [hRep,hSmooth,hmul] with z hz hzs hzm
  change L (∫ d, F d ∂P) z = _
  rw [hz, integral_pathCoefficient_eq_shift H hab hpos ρ hB hLaw z]
  exact (hzm.trans (congrArg (fun q : ℝ ↦ (p (b.2-a.2) a.1 b.1)⁻¹ * q) hzs)).symm

/-- The spatially mollified SHE chaos series equals the positive bridge
average of the Wick exponential, multiplied by the deterministic kernel. -/
theorem tsum_smooth_kernelChainTest_eq_wickBridgeAverage {p : ℝ → ℝ → ℝ → ℝ}
    (H : GaussianKernelBound p (b.2-a.2)) (hab : a.2 < b.2)
    (hpos : 0 < p (b.2-a.2) a.1 b.1) (ρ : SpatialMollifier)
    {P : Measure D} [IsProbabilityMeasure P] {B : D → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B))
    (hLaw : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ →
      P.map (fun d j ↦ B d (τ j).val) = bridgeSkeletonLaw (p := p) a b (Subtype.val ∘ τ)) :
    (∑' n, orderedWienerIntegral n (smoothOrderedWienerTest (ρ.shiftLawPi n) (kernelChainTest H hab n))) =
      p (b.2-a.2) a.1 b.1 • ∫ d, whiteNoiseWickExpL2 (bridgePathNoiseTest ρ hab hB d) ∂P := by
  let f := bridgePathNoiseTest ρ hab hB
  let c := p (b.2-a.2) a.1 b.1
  have hBnd : ∀ᵐ d ∂P, ‖f d‖ ≤ √((b.2-a.2)*∫ x, ρ.pdf x ^ 2) := ae_of_all _ fun d ↦ by
    change ‖mollifiedPathNoiseTest ρ hab
      (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d))‖ ≤ _
    rw [← norm_sq_mollifiedPathNoiseTest ρ hab
      (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d)), Real.sqrt_sq (norm_nonneg _)]
  rw [← tsum_orderedWienerIntegral_integral_orderedWickTest (f := f)
    (stronglyMeasurable_mollifiedPathNoiseTest ρ hab hB) hBnd, ← tsum_const_smul'']
  refine tsum_congr fun n ↦ ?_
  rw [integral_orderedWickTest_pathTest_eq H hab hpos ρ hB hLaw n, map_smul, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

/-- The second moment of a mollified Wick bridge with any fixed noise
strength is bounded by the corresponding weighted chaos estimate. The
bound is independent of the spatial mollifier. -/
theorem norm_integral_scaled_whiteNoiseWickExpL2_bridge_le {p : ℝ → ℝ → ℝ → ℝ}
    (H : GaussianKernelBound p (b.2-a.2)) (hab : a.2 < b.2)
    (hpos : 0 < p (b.2-a.2) a.1 b.1) (ρ : SpatialMollifier)
    {P : Measure D} [IsProbabilityMeasure P] {B : D → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B))
    (hLaw : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ →
      P.map (fun d j ↦ B d (τ j).val) = bridgeSkeletonLaw (p := p) a b (Subtype.val ∘ τ)) (c : ℝ) :
    ‖∫ d, whiteNoiseWickExpL2 (c • bridgePathNoiseTest ρ hab hB d) ∂P‖ ≤
      (p (b.2-a.2) a.1 b.1)⁻¹ * ∑' n, |c|^n * ‖sheChaosTerm H hab n‖ := by
  let f := bridgePathNoiseTest ρ hab hB
  let z := p (b.2-a.2) a.1 b.1
  let C := √((b.2-a.2)*∫ x, ρ.pdf x ^ 2)
  have hf : StronglyMeasurable f := stronglyMeasurable_mollifiedPathNoiseTest ρ hab hB
  have hF (d : D) : ‖f d‖ ≤ C := by
    change ‖mollifiedPathNoiseTest ρ hab
      (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d))‖ ≤
      √((b.2-a.2)*∫ x, ρ.pdf x ^ 2)
    rw [← norm_sq_mollifiedPathNoiseTest ρ hab
      (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d)), Real.sqrt_sq (norm_nonneg _)]
  have hb : ∀ᵐ d ∂P, ‖c • f d‖ ≤ |c| * C := ae_of_all _ fun d ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hF d) (abs_nonneg _)
  have hf' : StronglyMeasurable (fun d ↦ c • f d) := hf.const_smul c
  rw [← tsum_orderedWienerIntegral_integral_orderedWickTest (f := fun d ↦ c • f d)
    hf' hb]
  let K (n : ℕ) := orderedWienerIntegral n (smoothOrderedWienerTest (ρ.shiftLawPi n) (kernelChainTest H hab n))
  let F (n : ℕ) := c^n • z⁻¹ • K n
  have he (n : ℕ) : orderedWienerIntegral n (∫ d, orderedWickTest (c • f d) n ∂P) = F n := by
    simp_rw [orderedWickTest_smul]
    rw [integral_smul, show (∫ d, orderedWickTest (f d) n ∂P) =
      z⁻¹ • smoothOrderedWienerTest (ρ.shiftLawPi n) (kernelChainTest H hab n) from
      integral_orderedWickTest_pathTest_eq H hab hpos ρ hB hLaw n, map_smul, map_smul]
  simp_rw [he]
  let M (n : ℕ) := z⁻¹ * (|c|^n * ‖sheChaosTerm H hab n‖)
  have hM : Summable M := (summable_pow_mul_norm_sheChaosTerm H hab (abs_nonneg c)).mul_left _
  have hnorm (n : ℕ) : ‖F n‖ ≤ M n := by
    change ‖c^n • z⁻¹ • K n‖ ≤ _
    rw [norm_smul, norm_smul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hDom : ‖K n‖ ≤ ‖sheChaosTerm H hab n‖ := by
      change ‖orderedWienerIntegral n (smoothOrderedWienerTest (ρ.shiftLawPi n)
        (kernelChainTest H hab n))‖ ≤ ‖orderedWienerIntegral n (kernelChainTest H hab n)‖
      simp only [LinearIsometry.norm_map]
      exact norm_smoothOrderedWienerTest_le _ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDom (inv_nonneg.mpr hpos.le))
      (pow_nonneg (abs_nonneg _) _)).trans_eq (mul_left_comm _ _ _)
  have hS : Summable (fun n ↦ ‖F n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm hM
  exact (norm_tsum_le_tsum_norm hS).trans
    ((hS.tsum_le_tsum hnorm hM).trans_eq tsum_mul_left)

/-- The delta-to-delta SHE kernel is the strong L² limit of positive Wick
averages along spatially mollified heat-kernel bridges. -/
theorem exists_pos_approx_tendsto_sheChaosKernel {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1) :
    ∃ X : ℕ → Lp ℝ 2 whiteNoiseLaw, (∀ k, ∀ᵐ ω ∂whiteNoiseLaw, 0 < X k ω) ∧
      Tendsto X atTop (𝓝 (sheChaosKernel (H (b.2-a.2)) hab)) := by
  obtain ⟨P,B,hP,hB,_,hLaw⟩ := exists_continuous_bridge H hp hInt hab hpos
  let _ : IsProbabilityMeasure P := hP
  let C (d : Ioo a.2 b.2 → ℝ) (u : ℝ) := B u d
  have hC : Measurable (Function.uncurry C) := hB.comp measurable_swap
  let r (k : ℕ) := (1/2:ℝ)^k
  have hposr (k : ℕ) : 0 < r k := pow_pos (by norm_num) k
  let ρ (k : ℕ) := SpatialMollifier.uniform (r k) (hposr k)
  let V (n k : ℕ) := (ρ k).shiftLawPi n
  let X (k : ℕ) := ∑' n, orderedWienerIntegral n
    (smoothOrderedWienerTest (V n k) (kernelChainTest (H (b.2-a.2)) hab n))
  refine ⟨X,?_,?_⟩
  · intro k
    change ∀ᵐ ω ∂whiteNoiseLaw, 0 < (∑' n, orderedWienerIntegral n
      (smoothOrderedWienerTest (V n k) (kernelChainTest (H (b.2-a.2)) hab n))) ω
    rw [tsum_smooth_kernelChainTest_eq_wickBridgeAverage (H _) hab hpos (ρ k) hC hLaw]
    let F := bridgePathNoiseTest (ρ k) hab hC
    have hMeas : StronglyMeasurable F := stronglyMeasurable_mollifiedPathNoiseTest (ρ k) hab hC
    have hBound : ∀ᵐ d ∂P, ‖F d‖ ≤ √((b.2-a.2)*∫ x, (ρ k).pdf x ^ 2) :=
      ae_of_all _ fun d ↦ by
        change ‖mollifiedPathNoiseTest (ρ k) hab
          (hC.comp (measurable_const.prodMk measurable_id) : Measurable (C d))‖ ≤ _
        rw [← norm_sq_mollifiedPathNoiseTest (ρ k) hab
          (hC.comp (measurable_const.prodMk measurable_id) : Measurable (C d)),
          Real.sqrt_sq (norm_nonneg _)]
    have hI := integrable_whiteNoiseWickExpL2_comp hMeas hBound
    filter_upwards [Lp.coeFn_smul (p (b.2-a.2) a.1 b.1) (∫ d, whiteNoiseWickExpL2 (F d) ∂P),
      ae_pos_integral_whiteNoiseWickExpL2 hI hMeas] with ω hω hz
    rw [hω, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hpos hz
  · apply tendsto_tsum_smooth_sheChaosKernel (H _) hab V (fun _ ↦ r)
    · exact fun _ ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · exact fun n k ↦ (ρ k).ae_norm_le_shiftLawPi n (hposr k).le
        (fun _ h ↦ SpatialMollifier.uniform_eq_zero_of_lt_abs (hposr k) h)

/-- Nonnegativity of the stochastic heat kernel at each deterministic
endpoint pair with positive deterministic heat kernel. -/
theorem ae_nonneg_sheChaosKernel_of_pos_heatKernel {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ sheChaosKernel (H (b.2-a.2)) hab ω := by
  obtain ⟨X,hX,hlim⟩ := exists_pos_approx_tendsto_sheChaosKernel H hp hInt hab hpos
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hk, ae_all_iff.mpr hX] with ω hω hpω
  exact isClosed_Ici.mem_of_tendsto hω (.of_forall fun n ↦ (hpω (k n)).le)

end HalfSpaceKPZ
