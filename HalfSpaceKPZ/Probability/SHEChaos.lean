module

public import HalfSpaceKPZ.Heat.ChainIntegrands
public import HalfSpaceKPZ.Heat.RobinBounds
public import HalfSpaceKPZ.Probability.WienerSymmetry
public import HalfSpaceKPZ.Probability.WienerRestriction
public import HalfSpaceKPZ.Probability.L2Versions
public import HalfSpaceKPZ.Probability.Limits
public import HalfSpaceKPZ.Probability.OrderedIto
public import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergent chaos series for the three heat kernels on one noise space -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped NNReal InnerProductSpace Topology

namespace HalfSpaceKPZ

/-- A real heat kernel is nonnegative at positive times and is dominated on a
bounded time interval by a fixed multiple of the Gaussian kernel. -/
structure GaussianKernelBound (p : ℝ → ℝ → ℝ → ℝ) (T : ℝ) where
  measurable : Measurable (fun u : ℝ × ℝ × ℝ ↦ p u.1 u.2.1 u.2.2)
  nonneg : ∀ d x y, 0 < d → 0 ≤ p d x y
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  le_mul_full : ∀ d x y, 0 < d → d ≤ T → p d x y ≤ constant * fullChainKernel d x y

variable {p : ℝ → ℝ → ℝ → ℝ} {a b : ℝ × ℝ}

private theorem measurable_kernelChain_section (hp : Measurable (fun u : ℝ × ℝ × ℝ ↦
    p u.1 u.2.1 u.2.2)) (n : ℕ) (a b : ℝ × ℝ) :
    Measurable (kernelChain p n a b) :=
  (measurable_kernelChain hp n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private theorem sq_kernelChain_le (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) (n : ℕ) (z : Fin n → ℝ × ℝ) :
    kernelChain p n a b z ^ 2 ≤ h.constant ^ (2 * (n + 1)) *
      kernelChain fullChainKernel n a b z ^ 2 := by
  have hsq := pow_le_pow_left₀ (kernelChain_nonneg h.nonneg hab z)
    (kernelChain_le_pow_mul_full h.constant_nonneg h.nonneg h.le_mul_full hab le_rfl z) 2
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm 2] using hsq

/-- The deterministic chain is a square-integrable test on the ordered simplex. -/
theorem memLp_kernelChain_of_gaussianKernelBound (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) (n : ℕ) : MemLp (kernelChain p n a b) 2 volume := by
  have hm := measurable_kernelChain_section h.measurable n a b
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  apply ((integrable_sq_kernelChain_full n a b hab).1.const_mul
    (h.constant ^ (2 * (n + 1)))).mono' (hm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_kernelChain_le h hab n z

/-- The (L²) test represented by a chain extended by zero to the full product space. -/
def kernelChainTest (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) (n : ℕ) :
    OrderedWienerTests n := by
  let H := memLp_kernelChain_of_gaussianKernelBound h hab n
  refine ⟨H.toLp (kernelChain p n a b), (mem_supportedL2_iff volume).mpr ?_⟩
  apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
  filter_upwards [H.coeFn_toLp] with z hz hn
  rw [hz]
  by_contra! hv
  exact hn (kernelChain_nonzero_timeOrder hv).1

theorem coeFn_kernelChainTest (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) (n : ℕ) :
    ⇑(kernelChainTest h hab n).val =ᵐ[volume] kernelChain p n a b :=
  (memLp_kernelChain_of_gaussianKernelBound h hab n).coeFn_toLp

theorem kernelChainTest_congr_bound {h h' : GaussianKernelBound p (b.2 - a.2)}
    (hab : a.2 < b.2) (n : ℕ) : kernelChainTest h hab n = kernelChainTest h' hab n := by
  apply Subtype.ext
  exact Lp.ext ((coeFn_kernelChainTest h hab n).trans (coeFn_kernelChainTest h' hab n).symm)

/-- The chain is supported inside any set that contains the space-time slab
between the two endpoint times. -/
theorem kernelChainTest_mem_orderedWienerTestsWithin (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) (n : ℕ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hsub : Prod.snd ⁻¹' Ioo a.2 b.2 ⊆ A) :
    (kernelChainTest h hab n).val ∈ OrderedWienerTestsWithin n A := by
  apply (mem_supportedL2_iff volume).mpr
  apply (ae_restrict_iff' (measurableSet_orderedSimplexWithin n hA).compl).mpr
  filter_upwards [coeFn_kernelChainTest h hab n] with z hz hn
  rw [hz]
  by_contra! hne
  obtain ⟨hmono, htime⟩ := kernelChain_nonzero_timeOrder hne
  exact hn ⟨hmono, fun i _ ↦ hsub (htime i)⟩

private theorem norm_kernelChainTest_sq_le (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) (n : ℕ) :
    ‖kernelChainTest h hab n‖ ^ 2 ≤ h.constant ^ (2 * (n + 1)) *
      fullSHEChainSquareIntegral n (b.2 - a.2) (b.1 - a.1) := by
  let H := memLp_kernelChain_of_gaussianKernelBound h hab n
  let f := H.toLp (kernelChain p n a b)
  change ‖f‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hf : (∫ z, ⟪f z, f z⟫_ℝ) = ∫ z, kernelChain p n a b z ^ 2 := by
    apply integral_congr_ae
    filter_upwards [H.coeFn_toLp] with z hz
    rw [Real.inner_apply, show f z = _ from hz, pow_two]
  rw [hf, ← (integrable_sq_kernelChain_full n a b hab).2, ← integral_const_mul]
  exact integral_mono ((memLp_two_iff_integrable_sq
    (measurable_kernelChain_section h.measurable n a b).aestronglyMeasurable).1 H)
    ((integrable_sq_kernelChain_full n a b hab).1.const_mul _) (sq_kernelChain_le h hab n)

private def chaosEnvelopeSq (C T : ℝ) (n : ℕ) : ℝ :=
  C ^ (2 * (n + 1)) * (2 * √Real.pi)⁻¹ ^ (n + 1) *
    timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) T / heatKernelSquareMass T.toNNReal

private theorem chaosEnvelopeSq_nonneg (C : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 ≤ chaosEnvelopeSq C T n := by
  rw [chaosEnvelopeSq, timeGapIntegral_half_eq n hT, heatKernelSquareMass]
  have hΓ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ' : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [pow_mul]
  positivity

/-- The coefficient for a Gaussian (L²) bound on one chaos term. This
coefficient depends on the time interval and comparison constant only. -/
def chaosEnvelope (C T : ℝ) (n : ℕ) : ℝ := √(chaosEnvelopeSq C T n)

theorem chaosEnvelope_nonneg (C T : ℝ) (n : ℕ) : 0 ≤ chaosEnvelope C T n :=
  Real.sqrt_nonneg _

/-- The Gaussian bound for the chaos of order `n` scales as time to the
power `n / 4`. -/
theorem chaosEnvelope_eq_mul_rpow (C : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    chaosEnvelope C T n = chaosEnvelope C 1 n * T ^ ((n : ℝ) / 4) := by
  let A := (2 * √Real.pi)⁻¹
  let G := Real.Gamma (1 / 2) ^ (n + 1) / Real.Gamma (((n : ℝ) + 1) / 2)
  have hscale : chaosEnvelopeSq C T n = chaosEnvelopeSq C 1 n * T ^ ((n : ℝ) / 2) := by
    unfold chaosEnvelopeSq
    rw [timeGapIntegral_half_eq n hT,
      timeGapIntegral_half_eq n zero_lt_one, heatKernelSquareMass_eq hT,
      heatKernelSquareMass_eq zero_lt_one, Real.one_rpow, Real.one_rpow, mul_one, one_mul]
    change C ^ (2 * (n + 1)) * A ^ (n + 1) *
      (T ^ (((n : ℝ) + 1) / 2 - 1) * G) / (A * T ^ ((1 / 2 : ℝ) - 1)) =
        (C ^ (2 * (n + 1)) * A ^ (n + 1) * G / A) * T ^ ((n : ℝ) / 2)
    rw [show (n : ℝ) / 2 = (((n : ℝ) + 1) / 2 - 1) - ((1 / 2 : ℝ) - 1) by ring,
      Real.rpow_sub hT (((n : ℝ) + 1) / 2 - 1) ((1 / 2 : ℝ) - 1), mul_div_mul_comm]
    simp only [div_eq_mul_inv]
    ring
  rw [chaosEnvelope, hscale, Real.sqrt_mul (chaosEnvelopeSq_nonneg C zero_lt_one n),
    Real.sqrt_eq_rpow (T ^ ((n : ℝ) / 2)), ← Real.rpow_mul hT.le]
  rw [show (n : ℝ) / 2 * (1 / 2) = (n : ℝ) / 4 by ring, chaosEnvelope]

/-- The Gaussian envelope is summable in the order, including after taking
square roots of the Gamma-denominator bounds. -/
theorem summable_chaosEnvelope (C : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable (chaosEnvelope C T) := by
  let A := (2 * √Real.pi)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let m := heatKernelSquareMass T.toNNReal
  have hD : Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * chaosEnvelopeSq C T n) := by
    have hbase := summable_pow_mul_timeGapIntegral_half (2 * (C ^ 2 * A)) (by positivity) hT
    have h := hbase.mul_left (C ^ 2 * A / m)
    refine h.congr fun n ↦ ?_
    rw [chaosEnvelopeSq, pow_mul C, mul_pow, mul_pow, pow_succ, pow_succ]
    change _ = (2 : ℝ) ^ n *
      (((C ^ 2) ^ n * C ^ 2) * (A ^ n * A) *
        timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) T / m)
    ring
  have hgeo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (chaosEnvelope_nonneg C T) ?_ (hgeo.add hD)
  intro n
  let q := (2 : ℝ) ^ n
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q * (1 / 2 : ℝ) ^ n = 1 := by dsimp only [q]; rw [← mul_pow]; norm_num
  have hq₂ : (q * chaosEnvelope C T n) ^ 2 = q ^ 2 * chaosEnvelopeSq C T n := by
    rw [mul_pow, chaosEnvelope, Real.sq_sqrt (chaosEnvelopeSq_nonneg C hT n)]
  apply (le_of_mul_le_mul_left ?_ hq)
  change q * chaosEnvelope C T n ≤ q * ((1 / 2 : ℝ) ^ n + q * chaosEnvelopeSq C T n)
  rw [mul_add, hq', ← mul_assoc, ← pow_two, ← hq₂]
  nlinarith only [sq_nonneg (q * chaosEnvelope C T n - 1 / 2)]

private def oneSlabProduct : OrderedSlabProduct 0 :=
  ⟨⟨0, 0, (fun i ↦ Fin.elim0 i), fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩

/-- A deterministic constant as an element of the common noise Hilbert space. -/
def whiteNoiseConst (c : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  (memLp_const c).toLp (fun _ ↦ c)

theorem coeFn_whiteNoiseConst (c : ℝ) :
    ⇑(whiteNoiseConst c) =ᵐ[whiteNoiseLaw] fun _ ↦ c :=
  (memLp_const c).coeFn_toLp

private theorem oneSlabProduct_integral : oneSlabProduct.integral = whiteNoiseConst 1 := by
  apply Lp.ext
  filter_upwards [coeFn_elementaryWienerL2 oneSlabProduct.2 oneSlabProduct.1.pairwiseDisjoint_slabs,
    coeFn_whiteNoiseConst 1] with ω hω h₁
  rw [show oneSlabProduct.integral ω = elementaryWiener oneSlabProduct.2 ω from hω, h₁]
  simp [elementaryWiener]

private theorem inner_whiteNoiseConst_one (f : Lp ℝ 2 whiteNoiseLaw) :
    ⟪whiteNoiseConst 1, f⟫_ℝ = ∫ ω, f ω ∂whiteNoiseLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_whiteNoiseConst 1] with ω hω
  rw [Real.inner_apply, hω, one_mul]

/-- The (n)-th random term of the heat-kernel chaos series. -/
@[expose] def sheChaosTerm (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) (n : ℕ) :
    Lp ℝ 2 whiteNoiseLaw :=
  orderedWienerIntegral n (kernelChainTest h hab n)

/-- Each chaos term has a Gaussian spatial bound in (L²). -/
theorem norm_sheChaosTerm_le (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) (n : ℕ) :
    ‖sheChaosTerm h hab n‖ ≤ chaosEnvelope h.constant (b.2 - a.2) n *
      heatKernel (b.2 - a.2).toNNReal (b.1 - a.1) := by
  rw [sheChaosTerm, LinearIsometry.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (chaosEnvelope_nonneg _ _ _) (heatKernel_nonneg _ _))).mp
  have hT := sub_pos.mpr hab
  have ht : (b.2 - a.2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hT).ne'
  have hm : heatKernelSquareMass (b.2 - a.2).toNNReal ≠ 0 := by
    rw [heatKernelSquareMass, Real.coe_toNNReal _ hT.le]
    positivity
  rw [mul_pow, chaosEnvelope, Real.sq_sqrt (chaosEnvelopeSq_nonneg h.constant hT n), heatKernel_sq ht]
  refine (norm_kernelChainTest_sq_le h hab n).trans_eq ?_
  rw [fullSHEChainSquareIntegral_eq n hT, chaosEnvelopeSq]
  field_simp

/-- The chaos series converges absolutely in (L²), uniformly after factoring
out the deterministic Gaussian between the two endpoints. -/
theorem summable_norm_sheChaosTerm (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    Summable (fun n ↦ ‖sheChaosTerm h hab n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_sheChaosTerm_le h hab)
    ((summable_chaosEnvelope h.constant (sub_pos.mpr hab)).mul_right _)

/-- Any geometric factor in the chaos envelope preserves summability. -/
theorem summable_pow_mul_chaosEnvelope {T : ℝ} (hT : 0 < T) (C : ℝ)
    {c : ℝ} (hc : 0 ≤ c) : Summable (fun n ↦ c^n * chaosEnvelope C T n) := by
  let d := max 1 c
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left _ _)
  have hd₁ : 1 ≤ d := le_max_left _ _
  have hscale (n : ℕ) : d^(n+1) * chaosEnvelope C T n = chaosEnvelope (d*C) T n := by
    rw [chaosEnvelope, chaosEnvelope, ← Real.sqrt_sq (pow_nonneg hd _),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    unfold chaosEnvelopeSq
    rw [mul_pow, ← pow_mul, Nat.mul_comm (n+1) 2]
    ring
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hc _) (chaosEnvelope_nonneg C T n))
    (fun n ↦ ?_) (summable_chaosEnvelope (d*C) hT)
  have he : c^n ≤ d^(n+1) := (pow_le_pow_left₀ hc (le_max_right _ _) _).trans
    (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hd _) hd₁)
  exact (mul_le_mul_of_nonneg_right he (chaosEnvelope_nonneg C T n)).trans_eq (hscale n)

/-- Raising the noise strength only changes the geometric factor in the
heat-chain bound, so the chaos terms still have summable norms. -/
theorem summable_pow_mul_norm_sheChaosTerm (h : GaussianKernelBound p (b.2-a.2))
    (hab : a.2 < b.2) {c : ℝ} (hc : 0 ≤ c) :
    Summable (fun n ↦ c^n * ‖sheChaosTerm h hab n‖) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hc _) (norm_nonneg _))
    (fun n ↦ ?_) ((summable_pow_mul_chaosEnvelope (sub_pos.mpr hab) h.constant hc).mul_right
      (heatKernel (b.2-a.2).toNNReal (b.1-a.1)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sheChaosTerm_le h hab n) (pow_nonneg hc _)

theorem integral_sheChaosTerm_succ (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) (n : ℕ) :
    ∫ ω, sheChaosTerm h hab (n + 1) ω ∂whiteNoiseLaw = 0 := by
  rw [← inner_whiteNoiseConst_one, ← oneSlabProduct_integral, ← orderedWienerIntegral_tensor]
  exact inner_orderedWienerIntegral_eq_zero (Nat.succ_ne_zero n).symm _ _

private theorem summable_norm_sq_kernelChainTest (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) :
    Summable (fun n ↦ ‖kernelChainTest h hab n‖ ^ 2) := by
  have hD : Summable (fun n : ℕ ↦ h.constant ^ (2 * (n + 1)) *
      fullSHEChainSquareIntegral n (b.2 - a.2) (b.1 - a.1)) := by
    have hS := (summable_pow_mul_fullSHEChainSquareIntegral (h.constant ^ 2) (sq_nonneg _)
      (sub_pos.mpr hab) (b.1 - a.1)).mul_left (h.constant ^ 2)
    refine hS.congr fun n ↦ ?_
    rw [← mul_assoc, ← pow_succ', ← pow_mul]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_kernelChainTest_sq_le h hab) hD

/-- The stochastic convolution coefficients are square summable on the
simplex which includes the final noise point. -/
@[expose] def sheConvolutionChaosTests (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    AdaptedChaosTests :=
  ⟨fun n ↦ kernelChainTest h hab (n + 1), memℓp_gen (by
    simpa using (summable_nat_add_iff 1).2 (summable_norm_sq_kernelChainTest h hab))⟩

/-- The positive orders of chaos converge in the noise Hilbert space. -/
theorem summable_sheChaosTerm_succ (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    Summable (fun n ↦ sheChaosTerm h hab (n + 1)) :=
  (hasSum_adaptedChaosItoIntegral (sheConvolutionChaosTests h hab)).summable

/-- The heat-kernel chaos series on the common noise, with its deterministic zeroth order. -/
def sheChaosKernel (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    Lp ℝ 2 whiteNoiseLaw :=
  whiteNoiseConst (p (b.2 - a.2) a.1 b.1) + ∑' n, sheChaosTerm h hab (n + 1)

theorem sheChaosKernel_congr_bound {h h' : GaussianKernelBound p (b.2 - a.2)}
    (hab : a.2 < b.2) : sheChaosKernel h hab = sheChaosKernel h' hab := by
  simp only [sheChaosKernel, sheChaosTerm, kernelChainTest_congr_bound (h := h) (h' := h') hab]

/-- The integrand coefficients in the mild equation are obtained by
multiplying the earlier SHE chain by the last heat kernel. -/
theorem coeFn_sheConvolutionChaosTests (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) (n : ℕ) :
    ⇑((sheConvolutionChaosTests h hab n).val) =ᵐ[volume] fun z ↦
      let w := z (Fin.last n)
      if w.2 ∈ Ioo a.2 b.2 then
        kernelChain p n a w (Fin.init z) * p (b.2 - w.2) w.1 b.1
      else 0 := by
  filter_upwards [(memLp_kernelChain_of_gaussianKernelBound h hab (n + 1)).coeFn_toLp] with z hz
  change (kernelChainTest h hab (n + 1)).val z = _
  rw [show (kernelChainTest h hab (n + 1)).val z = _ from hz]
  simpa only [Fin.snoc_init_self] using kernelChain_snoc p n a b (z (Fin.last n)) (Fin.init z)

/-- The mild identity in the ordered-chaos representation of the stochastic
convolution. The coefficient identity gives the deterministic kernel of each
integrand term. -/
theorem sheChaosKernel_mild_orderedChaos (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) :
    sheChaosKernel h hab =
      whiteNoiseConst (p (b.2 - a.2) a.1 b.1) + adaptedChaosItoIntegral (sheConvolutionChaosTests h hab) := by
  rw [sheChaosKernel, adaptedChaosItoIntegral_apply]
  rfl

theorem integral_sheChaosKernel (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    ∫ ω, sheChaosKernel h hab ω ∂whiteNoiseLaw = p (b.2 - a.2) a.1 b.1 := by
  rw [← inner_whiteNoiseConst_one, sheChaosKernel]
  change innerSL ℝ (whiteNoiseConst 1) (_ + ∑' n, sheChaosTerm h hab (n + 1)) = _
  rw [map_add, ContinuousLinearMap.map_tsum _ (summable_sheChaosTerm_succ h hab)]
  simp only [innerSL_apply_apply, inner_whiteNoiseConst_one, integral_sheChaosTerm_succ, tsum_zero, add_zero]
  rw [integral_congr_ae (coeFn_whiteNoiseConst _), integral_const]
  simp [measureReal_def]

private theorem whiteNoiseConst_mem_restrictedNoiseL2 (A : Set (ℝ × ℝ)) (c : ℝ) :
    whiteNoiseConst c ∈ restrictedNoiseL2 A := by
  let H : Lp ℝ 2 (restrictedNoiseLaw A) := (memLp_const c).toLp (fun _ ↦ c)
  refine ⟨H, ?_⟩
  change liftRestrictedNoise A H = _
  apply Lp.ext
  have hH : ⇑H =ᵐ[restrictedNoiseLaw A] fun _ ↦ c := (memLp_const c).coeFn_toLp
  exact (coeFn_liftRestrictedNoise A H).trans
    (((measurePreserving_noiseRestriction A).quasiMeasurePreserving.ae_eq_comp hH).trans
      (coeFn_whiteNoiseConst c).symm)

/-- Every term of the SHE series only uses the noise between its endpoint times. -/
theorem sheChaosTerm_mem_restrictedNoiseL2 (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) (n : ℕ) :
    sheChaosTerm h hab n ∈ restrictedNoiseL2 (Prod.snd ⁻¹' Ioo a.2 b.2) := by
  have hA : MeasurableSet (Prod.snd ⁻¹' Ioo a.2 b.2 : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioo
  exact orderedWienerIntegral_mem_restrictedNoiseL2 hA (kernelChainTest h hab n)
    (kernelChainTest_mem_orderedWienerTestsWithin h hab n hA Subset.rfl)

/-- The SHE series is a function of the restriction of the noise to any
measurable set containing the space-time slab between its endpoints. -/
theorem sheChaosKernel_mem_restrictedNoiseL2_of_subset (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hsub : Prod.snd ⁻¹' Ioo a.2 b.2 ⊆ A) :
    sheChaosKernel h hab ∈ restrictedNoiseL2 A := by
  let V := restrictedNoiseL2 A
  rw [sheChaosKernel]
  apply V.add_mem (whiteNoiseConst_mem_restrictedNoiseL2 A _)
  exact (isClosed_restrictedNoiseL2 A).mem_of_tendsto (summable_sheChaosTerm_succ h hab).hasSum
    (.of_forall fun S ↦ V.sum_mem fun n _ ↦
      orderedWienerIntegral_mem_restrictedNoiseL2 hA (kernelChainTest h hab (n + 1))
        (kernelChainTest_mem_orderedWienerTestsWithin h hab (n + 1) hA hsub))

/-- The SHE series is a function only of the noise between its endpoint times. -/
theorem sheChaosKernel_mem_restrictedNoiseL2 (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) :
    sheChaosKernel h hab ∈ restrictedNoiseL2 (Prod.snd ⁻¹' Ioo a.2 b.2) :=
  sheChaosKernel_mem_restrictedNoiseL2_of_subset h hab (measurable_snd measurableSet_Ioo) Subset.rfl

/-- Two kernels built with disjoint endpoint time intervals are independent on the
common white-noise space, even when their deterministic kernels differ. -/
theorem indepFun_sheChaosKernel_of_disjoint_times {q : ℝ → ℝ → ℝ → ℝ} {a' b' : ℝ × ℝ}
    (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    (h' : GaussianKernelBound q (b'.2 - a'.2)) (hab' : a'.2 < b'.2)
    (hdisj : Disjoint (Ioo a.2 b.2) (Ioo a'.2 b'.2)) :
    ProbabilityTheory.IndepFun (⇑(sheChaosKernel h hab)) (⇑(sheChaosKernel h' hab')) whiteNoiseLaw :=
  indepFun_of_mem_restrictedNoiseL2 (hdisj.preimage Prod.snd)
    (sheChaosKernel_mem_restrictedNoiseL2 h hab) (sheChaosKernel_mem_restrictedNoiseL2 h' hab')

theorem whiteNoiseConst_eq_smul (c : ℝ) :
    whiteNoiseConst c = c • whiteNoiseConst 1 := by
  apply Lp.ext
  filter_upwards [coeFn_whiteNoiseConst c, Lp.coeFn_smul c (whiteNoiseConst 1),
    coeFn_whiteNoiseConst 1] with ω hc hsmul h₁
  rw [hc, hsmul]
  change c = c * whiteNoiseConst 1 ω
  rw [h₁, mul_one]

theorem sheChaosTerm_zero (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    sheChaosTerm h hab 0 = whiteNoiseConst (p (b.2 - a.2) a.1 b.1) := by
  let c := p (b.2 - a.2) a.1 b.1
  let z : OrderedWienerTests 0 := ⟨oneSlabProduct.tensor, oneSlabProduct.tensor_mem_orderedWienerTests⟩
  have hz : kernelChainTest h hab 0 = c • z := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [coeFn_kernelChainTest h hab 0, Lp.coeFn_smul c z.val,
      coeFn_slabTensor oneSlabProduct.2] with x hL hS hR
    change (kernelChainTest h hab 0).val x = (c • z.val) x
    rw [hL, hS]
    change c = c * oneSlabProduct.tensor x
    rw [show oneSlabProduct.tensor x = _ from hR]
    simp
  rw [sheChaosTerm, hz, map_smul,
    show orderedWienerIntegral 0 z = oneSlabProduct.integral from orderedWienerIntegral_tensor oneSlabProduct,
    oneSlabProduct_integral, ← whiteNoiseConst_eq_smul]

theorem sheChaosKernel_eq_tsum (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    sheChaosKernel h hab = ∑' n, sheChaosTerm h hab n := by
  have hS := (summable_norm_sheChaosTerm h hab).of_norm
  rw [sheChaosKernel, hS.tsum_eq_zero_add, sheChaosTerm_zero]

/-- The deterministic normalizing constant in the Gaussian bound on a complete
SHE series. -/
@[expose] def sheKernelEnvelope (C T : ℝ) : ℝ := C + ∑' n, chaosEnvelope C T (n + 1)

theorem sheKernelEnvelope_nonneg {C : ℝ} (hC : 0 ≤ C) (T : ℝ) : 0 ≤ sheKernelEnvelope C T :=
  add_nonneg hC (tsum_nonneg fun n ↦ chaosEnvelope_nonneg C T (n + 1))

private theorem norm_whiteNoiseConst (c : ℝ) : ‖whiteNoiseConst c‖ = |c| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [norm_sq_L2_eq_integral_sq, sq_abs,
    integral_congr_ae ((coeFn_whiteNoiseConst c).mono fun _ hw ↦ by rw [hw])]
  simp [integral_const, measureReal_def]

/-- The positive orders alone have the corresponding Gaussian bound. -/
theorem norm_sheChaosKernel_sub_whiteNoiseConst_le (h : GaussianKernelBound p (b.2 - a.2))
    (hab : a.2 < b.2) :
    ‖sheChaosKernel h hab - whiteNoiseConst (p (b.2 - a.2) a.1 b.1)‖ ≤
      (∑' n, chaosEnvelope h.constant (b.2 - a.2) (n + 1)) *
        heatKernel (b.2 - a.2).toNNReal (b.1 - a.1) := by
  let k := heatKernel (b.2 - a.2).toNNReal (b.1 - a.1)
  have hG := (summable_nat_add_iff 1).mpr (summable_chaosEnvelope h.constant (sub_pos.mpr hab))
  have hS := (summable_nat_add_iff 1).mpr (summable_norm_sheChaosTerm h hab)
  rw [sheChaosKernel, add_sub_cancel_left, ← hG.tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hS).trans
    (hS.tsum_le_tsum (fun n ↦ norm_sheChaosTerm_le h hab (n + 1)) (hG.mul_right k))

/-- The full series has a Gaussian spatial bound in (L²), including the
Dirichlet and Robin half-space series. -/
theorem norm_sheChaosKernel_le (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2) :
    ‖sheChaosKernel h hab‖ ≤ sheKernelEnvelope h.constant (b.2 - a.2) *
      heatKernel (b.2 - a.2).toNNReal (b.1 - a.1) := by
  let k := heatKernel (b.2 - a.2).toNNReal (b.1 - a.1)
  have hG := (summable_nat_add_iff 1).mpr (summable_chaosEnvelope h.constant (sub_pos.mpr hab))
  have hS := (summable_nat_add_iff 1).mpr (summable_norm_sheChaosTerm h hab)
  have hSum : (∑' n, ‖sheChaosTerm h hab (n + 1)‖) ≤
      (∑' n, chaosEnvelope h.constant (b.2 - a.2) (n + 1)) * k := by
    rw [← hG.tsum_mul_right]
    exact hS.tsum_le_tsum (fun n ↦ norm_sheChaosTerm_le h hab (n + 1)) (hG.mul_right k)
  have h₀ := h.le_mul_full (b.2 - a.2) a.1 b.1 (sub_pos.mpr hab) le_rfl
  rw [sheChaosKernel]
  calc
    _ ≤ ‖whiteNoiseConst (p (b.2 - a.2) a.1 b.1)‖ + ‖∑' n, sheChaosTerm h hab (n + 1)‖ :=
      norm_add_le _ _
    _ ≤ h.constant * k + (∑' n, chaosEnvelope h.constant (b.2 - a.2) (n + 1)) * k := by
      rw [norm_whiteNoiseConst, abs_of_nonneg (h.nonneg _ _ _ (sub_pos.mpr hab))]
      exact add_le_add h₀ ((norm_tsum_le_tsum_norm hS).trans hSum)
    _ = _ := by rw [sheKernelEnvelope, add_mul]

/-- The deterministic ordered tests form a strongly measurable endpoint family. -/
theorem stronglyMeasurable_kernelChainTest_family (H : ∀ T, GaussianKernelBound p T) (n : ℕ) :
    StronglyMeasurable (fun e : DirectedEndpoints ↦ kernelChainTest
      (H (e.val.2.2 - e.val.1.2)) e.property n) := by
  let f (e : DirectedEndpoints) (z : Fin n → ℝ × ℝ) := kernelChain p n e.val.1 e.val.2 z
  have hm : Measurable (Function.uncurry f) :=
    (measurable_kernelChain (H 0).measurable n).comp
      ((measurable_subtypeVal.comp measurable_fst).fst.prodMk
        ((measurable_subtypeVal.comp measurable_fst).snd.prodMk measurable_snd))
  let hf (e : DirectedEndpoints) : MemLp (f e) 2 volume :=
    memLp_kernelChain_of_gaussianKernelBound (H (e.val.2.2 - e.val.1.2)) e.property n
  have hLp := stronglyMeasurable_toLp_of_uncurry hm hf
  let P := (OrderedWienerTests n).orthogonalProjectionOnto
  have hP := P.continuous.comp_stronglyMeasurable hLp
  convert hP using 1
  funext e
  exact ((OrderedWienerTests n).orthogonalProjectionOnto_mem_subspace_eq_self
    (kernelChainTest (H (e.val.2.2 - e.val.1.2)) e.property n)).symm

/-- The (L²) SHE series depends measurably on the two space-time endpoints. -/
theorem stronglyMeasurable_sheChaosKernel_family (H : ∀ T, GaussianKernelBound p T) :
    StronglyMeasurable (fun e : DirectedEndpoints ↦ sheChaosKernel
      (H (e.val.2.2 - e.val.1.2)) e.property) := by
  let z (e : DirectedEndpoints) := p (e.val.2.2 - e.val.1.2) e.val.1.1 e.val.2.1
  have hmz : Measurable z := (H 0).measurable.comp
    ((measurable_subtypeVal.snd.snd.sub measurable_subtypeVal.fst.snd).prodMk
      (measurable_subtypeVal.fst.fst.prodMk measurable_subtypeVal.snd.fst))
  have hz : StronglyMeasurable (fun e : DirectedEndpoints ↦ whiteNoiseConst (z e)) := by
    rw [show (fun e : DirectedEndpoints ↦ whiteNoiseConst (z e)) =
        (fun e ↦ z e • whiteNoiseConst 1) from funext fun e ↦ whiteNoiseConst_eq_smul (z e)]
    exact hmz.stronglyMeasurable.smul_const _
  let f (n : ℕ) (e : DirectedEndpoints) := sheChaosTerm
    (H (e.val.2.2 - e.val.1.2)) e.property (n + 1)
  have hf (n : ℕ) : StronglyMeasurable (f n) :=
    (orderedWienerIntegral (n + 1)).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_kernelChainTest_family H (n + 1))
  have hs : StronglyMeasurable (fun e : DirectedEndpoints ↦ ∑' n, f n e) := by
    apply stronglyMeasurable_of_tendsto atTop (f := fun j e ↦ ∑ n ∈ Finset.range j, f n e)
    · exact fun j ↦ (Finset.range j).stronglyMeasurable_fun_sum fun n _ ↦ hf n
    · rw [tendsto_pi_nhds]
      intro e
      exact (summable_sheChaosTerm_succ (H (e.val.2.2 - e.val.1.2)) e.property).tendsto_sum_tsum_nat
  exact hz.add hs

/-- All positive-time endpoints admit a jointly measurable random kernel with
the prescribed (L²) chaos series at each endpoint pair. -/
theorem exists_measurable_sheChaosKernel_version (H : ∀ T, GaussianKernelBound p T) :
    ∃ Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ, Measurable Z ∧
      ∀ e : DirectedEndpoints, (fun ω ↦ Z (e, ω)) =ᵐ[whiteNoiseLaw]
        ⇑(sheChaosKernel (H (e.val.2.2 - e.val.1.2)) e.property) :=
  exists_measurable_version_of_stronglyMeasurable_L2 (stronglyMeasurable_sheChaosKernel_family H)

/-- Transport of each ordered deterministic chain gives the corresponding
transport of the entire (L²) chaos series. -/
theorem sheChaosKernel_transport_of_chain_eq {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume)
    (E : (n : ℕ) → (Fin n → ℝ × ℝ) → Fin n → ℝ × ℝ)
    (hE : ∀ n, MeasurePreserving (E n) volume volume)
    (A : ∀ n, OrderedWienerTests n →ₗᵢ[ℝ] OrderedWienerTests n)
    (hA : ∀ n (f : OrderedWienerTests n), ⇑(A n f).val =ᵐ[volume] ⇑f.val ∘ E n)
    (hW : ∀ n (f : OrderedWienerTests n), orderedWienerIntegral n (A n f) =
      Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
        (orderedWienerIntegral n f))
    {q : ℝ → ℝ → ℝ → ℝ} {a' b' : ℝ × ℝ} {c : ℝ}
    (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    (h' : GaussianKernelBound q (b'.2 - a'.2)) (hab' : a'.2 < b'.2)
    (hEq : ∀ n z, kernelChain q n a' b' (E n z) = c * kernelChain p n a b z) :
    Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (sheChaosKernel h' hab') = c • sheChaosKernel h hab := by
  let L : Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_reindexWhiteNoise he)
  have htest (n : ℕ) : A n (kernelChainTest h' hab' n) = c • kernelChainTest h hab n := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hA n (kernelChainTest h' hab' n),
      (hE n).quasiMeasurePreserving.ae_eq_comp (coeFn_kernelChainTest h' hab' n),
      Lp.coeFn_smul c (kernelChainTest h hab n).val,
      coeFn_kernelChainTest h hab n] with z hF hG hsmul hf
    exact hF.trans (hG.trans ((hEq n z).trans ((congrArg (c * ·) hf.symm).trans hsmul.symm)))
  have hterm (n : ℕ) : L (sheChaosTerm h' hab' n) = c • sheChaosTerm h hab n := by
    have hr := hW n (kernelChainTest h' hab' n)
    change _ = L ((orderedWienerIntegral n) (kernelChainTest h' hab' n)) at hr
    rw [sheChaosTerm, sheChaosTerm, ← hr, htest, map_smul]
  rw [sheChaosKernel_eq_tsum h hab, sheChaosKernel_eq_tsum h' hab']
  change L.toContinuousLinearMap (∑' n, sheChaosTerm h' hab' n) = _
  rw [L.toContinuousLinearMap.map_tsum (summable_norm_sheChaosTerm h' hab').of_norm]
  simp only [LinearIsometry.coe_toContinuousLinearMap, hterm]
  exact (summable_norm_sheChaosTerm h hab).of_norm.tsum_const_smul c

/-- A pointwise reindexing and scaling of the deterministic chains gives the same
identity for the full stochastic series. -/
theorem sheChaosKernel_reindex_of_chain_eq {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) {δ : ℝ} (ht : ∀ z, (e z).2 = z.2 + δ)
    {q : ℝ → ℝ → ℝ → ℝ} {a' b' : ℝ × ℝ} {c : ℝ}
    (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    (h' : GaussianKernelBound q (b'.2 - a'.2)) (hab' : a'.2 < b'.2)
    (hEq : ∀ n z, kernelChain q n a' b' (reindexOrderedPoints e n z) =
      c * kernelChain p n a b z) :
    Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (sheChaosKernel h' hab') = c • sheChaosKernel h hab :=
  sheChaosKernel_transport_of_chain_eq he (reindexOrderedPoints e) (measurePreserving_reindexOrderedPoints he)
    (reindexOrderedWienerTests he ht) (fun _ ↦ coeFn_reindexOrderedWienerTests he ht)
    (fun _ ↦ orderedWienerIntegral_reindex he ht) h hab h' hab' hEq

/-- Extend a heat kernel on the half-line by zero in either negative endpoint. -/
@[expose] def halfLineChainKernel (K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ) (d x y : ℝ) :=
  if 0 ≤ x ∧ 0 ≤ y then K d.toNNReal x.toNNReal y.toNNReal else 0

theorem measurable_halfLineChainKernel {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ}
    (hK : Measurable (fun u : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ K u.1 u.2.1 u.2.2)) :
    Measurable (fun u : ℝ × ℝ × ℝ ↦ halfLineChainKernel K u.1 u.2.1 u.2.2) := by
  unfold halfLineChainKernel
  apply Measurable.ite ((measurableSet_le measurable_const measurable_snd.fst).inter
    (measurableSet_le measurable_const measurable_snd.snd)) _ measurable_const
  exact hK.comp ((measurable_fst.real_toNNReal).prodMk
    (measurable_snd.fst.real_toNNReal.prodMk measurable_snd.snd.real_toNNReal))

/-- Transfer a half-line Gaussian bound to the extended kernel on all real endpoints. -/
@[expose] def GaussianKernelBound.of_halfLine {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ} {T C : ℝ}
    (hK : Measurable (fun u : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ K u.1 u.2.1 u.2.2))
    (hpos : ∀ d x y, 0 < d → 0 ≤ K d x y) (hC : 0 ≤ C)
    (hbound : ∀ d x y : ℝ≥0, 0 < d → d ≤ T.toNNReal → K d x y ≤ C * heatKernel d ((y : ℝ) - x)) :
    GaussianKernelBound (halfLineChainKernel K) T where
  measurable := measurable_halfLineChainKernel hK
  nonneg d x y hd := by
    rw [halfLineChainKernel]
    split
    · exact hpos _ _ _ (Real.toNNReal_pos.mpr hd)
    · exact le_rfl
  constant := C
  constant_nonneg := hC
  le_mul_full d x y hd hdT := by
    rw [halfLineChainKernel, fullChainKernel]
    split
    next h =>
      simpa only [Real.coe_toNNReal _ h.1, Real.coe_toNNReal _ h.2] using
        hbound d.toNNReal x.toNNReal y.toNNReal (Real.toNNReal_pos.mpr hd) (Real.toNNReal_mono hdT)
    next => exact mul_nonneg hC (heatKernel_nonneg _ _)

@[simp]
theorem GaussianKernelBound.of_halfLine_constant {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ} {T C : ℝ}
    (hK : Measurable (fun u : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ K u.1 u.2.1 u.2.2))
    (hpos : ∀ d x y, 0 < d → 0 ≤ K d x y) (hC : 0 ≤ C)
    (hbound : ∀ d x y : ℝ≥0, 0 < d → d ≤ T.toNNReal → K d x y ≤ C * heatKernel d ((y : ℝ) - x)) :
    (GaussianKernelBound.of_halfLine hK hpos hC hbound).constant = C := rfl

/-- The Gaussian comparison for the full-line heat kernel. -/
@[expose] def fullSHEKernelBound (T : ℝ) : GaussianKernelBound fullChainKernel T where
  measurable := measurable_fullChainKernel
  nonneg _ _ _ _ := heatKernel_nonneg _ _
  constant := 1
  constant_nonneg := zero_le_one
  le_mul_full _ _ _ _ _ := by rw [one_mul]

/-- The Gaussian comparison for the killed heat kernel. -/
@[expose] def dirichletSHEKernelBound (T : ℝ) :
    GaussianKernelBound (halfLineChainKernel dirichletHeatKernel) T :=
  GaussianKernelBound.of_halfLine
    (by simp only [dirichletHeatKernel, heatKernel_apply]; fun_prop)
    (fun d x y _ ↦ dirichletHeatKernel_nonneg d x y) (by norm_num : 0 ≤ (1 : ℝ))
    (fun d x y _ _ ↦ by simpa only [one_mul] using dirichletHeatKernel_le_full d x y)

/-- The Gaussian comparison on every bounded time horizon for the Robin kernel. -/
def robinSHEKernelBound (α T : ℝ) :
    GaussianKernelBound (halfLineChainKernel (robinHeatKernel α)) T :=
  GaussianKernelBound.of_halfLine (measurable_robinHeatKernel α)
    (fun _ x y hd ↦ (robinHeatKernel_pos hd.ne' α x y).le)
    (show 0 ≤ 2 + 2 * |α - 1 / 2| * Real.exp ((α - 1 / 2) ^ 2 * T.toNNReal) *
      √(Real.pi * T.toNNReal) by positivity)
    (fun _ x y hd hle ↦ robinHeatKernel_le_mul_full_of_le hd.ne' hle α x y)

/-- The full-space delta-to-delta kernel given by its (L²) chaos series. -/
@[expose] def fullSHEKernel (s x t y : ℝ) (hst : s < t) : Lp ℝ 2 whiteNoiseLaw :=
  sheChaosKernel (a := (x, s)) (b := (y, t)) (fullSHEKernelBound (t - s)) hst

/-- The Dirichlet delta-to-delta kernel on the same white-noise space. -/
@[expose] def dirichletSHEKernel (s t : ℝ) (x y : ℝ≥0) (hst : s < t) : Lp ℝ 2 whiteNoiseLaw :=
  sheChaosKernel (a := ((x : ℝ), s)) (b := ((y : ℝ), t)) (dirichletSHEKernelBound (t - s)) hst

/-- The Robin delta-to-delta kernel on the same white-noise space. -/
@[expose] def robinSHEKernel (α s t : ℝ) (x y : ℝ≥0) (hst : s < t) : Lp ℝ 2 whiteNoiseLaw :=
  sheChaosKernel (a := ((x : ℝ), s)) (b := ((y : ℝ), t)) (robinSHEKernelBound α (t - s)) hst

theorem integral_fullSHEKernel (s x t y : ℝ) (hst : s < t) :
    ∫ ω, fullSHEKernel s x t y hst ω ∂whiteNoiseLaw = heatKernel (t - s).toNNReal (y - x) :=
  integral_sheChaosKernel _ _

theorem integral_dirichletSHEKernel (s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    ∫ ω, dirichletSHEKernel s t x y hst ω ∂whiteNoiseLaw = dirichletHeatKernel (t - s).toNNReal x y := by
  rw [dirichletSHEKernel, integral_sheChaosKernel]
  simp [halfLineChainKernel, x.coe_nonneg, y.coe_nonneg]

theorem integral_robinSHEKernel (α s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    ∫ ω, robinSHEKernel α s t x y hst ω ∂whiteNoiseLaw = robinHeatKernel α (t - s).toNNReal x y := by
  rw [robinSHEKernel, integral_sheChaosKernel]
  simp [halfLineChainKernel, x.coe_nonneg, y.coe_nonneg]

private theorem sheChaosKernel_eq_zero_of_chain_eq_zero
    (h : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    (hzero : ∀ n z, kernelChain p n a b z = 0) : sheChaosKernel h hab = 0 := by
  have htest (n : ℕ) : kernelChainTest h hab n = 0 := by
    apply Subtype.ext
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    exact (memLp_kernelChain_of_gaussianKernelBound h hab n).coeFn_toLp.mono
      fun z hz ↦ hz.trans (hzero n z)
  have h₀ : p (b.2 - a.2) a.1 b.1 = 0 := hzero 0 (fun i ↦ Fin.elim0 i)
  have hC : whiteNoiseConst 0 = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (coeFn_whiteNoiseConst 0)
  simp only [sheChaosKernel, h₀, hC, sheChaosTerm, htest, map_zero, tsum_zero, add_zero]

private theorem dirichletChainKernel_zero_left (d y : ℝ) :
    halfLineChainKernel dirichletHeatKernel d 0 y = 0 := by
  rw [halfLineChainKernel]
  split
  · simp only [Real.toNNReal_zero, dirichletHeatKernel_zero_left]
  · rfl

private theorem dirichletChainKernel_zero_right (d x : ℝ) :
    halfLineChainKernel dirichletHeatKernel d x 0 = 0 := by
  rw [halfLineChainKernel]
  split
  · simp only [Real.toNNReal_zero, dirichletHeatKernel_zero_right]
  · rfl

/-- The entire Dirichlet chaos series vanishes at a wall starting endpoint. -/
theorem dirichletSHEKernel_zero_left (s t : ℝ) (y : ℝ≥0) (hst : s < t) :
    dirichletSHEKernel s t 0 y hst = 0 := by
  apply sheChaosKernel_eq_zero_of_chain_eq_zero
  intro n z
  cases n with
  | zero => exact dirichletChainKernel_zero_left _ _
  | succ n =>
    simp only [kernelChain]
    split
    · rw [NNReal.coe_zero, dirichletChainKernel_zero_left, zero_mul]
    · rfl

/-- The entire Dirichlet chaos series vanishes at a wall terminal endpoint. -/
theorem dirichletSHEKernel_zero_right (s t : ℝ) (x : ℝ≥0) (hst : s < t) :
    dirichletSHEKernel s t x 0 hst = 0 := by
  apply sheChaosKernel_eq_zero_of_chain_eq_zero
  have hzero (n : ℕ) (a : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
      kernelChain (halfLineChainKernel dirichletHeatKernel) n a (0, t) z = 0 := by
    induction n generalizing a with
    | zero => exact dirichletChainKernel_zero_right _ _
    | succ n ih =>
      rw [kernelChain]
      split
      · rw [ih, mul_zero]
      · rfl
  exact fun n z ↦ hzero n (x, s) z

end HalfSpaceKPZ
