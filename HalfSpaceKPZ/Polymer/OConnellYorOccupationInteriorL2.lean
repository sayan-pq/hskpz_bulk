module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationL2Envelope
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationSpatialL2
import HalfSpaceKPZ.Polymer.OConnellYorPinnedExponentialOverlap
import HalfSpaceKPZ.Polymer.WhittakerCappedSlice

/-! # Interior spacetime L² convergence of the coalescing occupation densities -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The ordered time simplex stopped a positive time before the terminal pin. -/
@[expose] def oyOccupationPrefixTimeSet (r : ℕ) (t ε : ℝ) : Set (Fin (r+1) → ℝ) :=
  oyJumpSimplex (r+1) 0 t ∩ {q | q (Fin.last r) ≤ t-ε}

theorem measurableSet_oyOccupationPrefixTimeSet (r : ℕ) (t ε : ℝ) :
    MeasurableSet (oyOccupationPrefixTimeSet r t ε) :=
  (isOpen_oyJumpSimplex (r+1) 0 t).measurableSet.inter
    (measurableSet_le (measurable_pi_apply _) measurable_const)

private theorem integrable_gaussianOccupation_sq {m r : ℕ} {t x : ℝ} {k L : ℕ → ℕ}
    (q : Fin (r+1) → ℝ) (hq : StrictMono q) (h₀ : 0 < q 0) (hT : q (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hL : ∀ᶠ N in atTop, L N ≤ N^2)
    (a b : ∀ N, ↥(oyBoundedConfigurations (m+1) (L N)))
    (ha : ∀ N, (a N).val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : ∀ N, (b N).val = oyConsecutiveParticleConfiguration (m+1) (k N)) :
    Integrable (fun z : Fin (r+1) → ℝ ↦ (oyGaussianBridgeStripOccupation m q t x z)^2) := by
  obtain ⟨D,β,hD,hβ,hEnv⟩ := exists_oyPoissonBridgeStripOccupation_scaled_le_exp_abs
    q hq h₀ hT hk hx hL a b ha hb
  let J (z : Fin (r+1) → ℝ) := D*exp (-β*(∑ j, |z j|))
  have hJ : Integrable J := by
    apply ((integrable_prod_exp_neg_mul_abs (ι := Fin (r+1)) hβ).const_mul D).congr
    apply ae_of_all
    intro z
    change D*(∏ j, exp (-β*|z j|)) = _
    rw [← exp_sum,← mul_sum]
  have hG (z : Fin (r+1) → ℝ) : ‖oyGaussianBridgeStripOccupation m q t x z‖ ≤ J z :=
    le_of_tendsto (tendsto_oyPoissonBridgeStripOccupation_scaled q hq h₀ hT hk hx hL a b ha hb z).norm
      (hEnv.mono (fun N hN ↦ hN z))
  refine (hJ.const_mul D).mono'
    ((measurable_oyGaussianBridgeStripOccupation_comp measurable_const measurable_id).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hJD : J z ≤ D := by
    unfold J
    exact mul_le_of_le_one_right hD.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (by positivity)))
  rw [norm_pow,sq]
  exact mul_le_mul ((hG z).trans hJD) (hG z) (norm_nonneg _) hD.le

private theorem integralOn_sq_sub_of_spatial_convergence {Q Z : Type*}
    [MeasurableSpace Q] [MeasurableSpace Z] {ν : Measure Q} {μ : Measure Z}
    [SigmaFinite ν] [SigmaFinite μ] {F : ℕ → Z × Q → ℝ} {G : Z × Q → ℝ}
    (hFm : ∀ N, Measurable (F N)) (hGm : Measurable G)
    {B : Q → ℝ} (hB : Integrable B ν)
    (hF : ∀ᶠ N in atTop, ∀ᵐ q ∂ν, Integrable (fun z ↦ (F N (z,q))^2) μ ∧
      (∫ z, (F N (z,q))^2 ∂μ) ≤ B q)
    (hG : ∀ᵐ q ∂ν, Integrable (fun z ↦ (G (z,q))^2) μ)
    (hLim : ∀ᵐ q ∂ν, Tendsto (fun N ↦ ∫ z, (F N (z,q)-G (z,q))^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ p, (F N p-G p)^2 ∂(μ.prod ν)) atTop (𝓝 0) := by
  let H (N : ℕ) (p : Z × Q) := (F N p-G p)^2
  let f (N : ℕ) (q : Q) := ∫ z, (F N (z,q))^2 ∂μ
  let g (q : Q) := ∫ z, (G (z,q))^2 ∂μ
  let e (N : ℕ) (q : Q) := ∫ z, H N (z,q) ∂μ
  have hHm (N : ℕ) : Measurable (H N) := ((hFm N).sub hGm).pow_const 2
  have hem (N : ℕ) : Measurable (e N) :=
    ((hHm N).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hNon (N : ℕ) (q : Q) : 0 ≤ e N q := integral_nonneg (fun z ↦ sq_nonneg _)
  have hSec (N : ℕ) (q : Q) (hf : Integrable (fun z ↦ (F N (z,q))^2) μ)
      (hg : Integrable (fun z ↦ (G (z,q))^2) μ) :
      Integrable (fun z ↦ H N (z,q)) μ ∧ e N q ≤ 2*f N q+2*g q ∧ g q ≤ 2*f N q+2*e N q := by
    have hUpper (z : Z) : H N (z,q) ≤ 2*(F N (z,q))^2+2*(G (z,q))^2 := by
      dsimp only [H]
      nlinarith only [sq_nonneg (F N (z,q)+G (z,q))]
    have hHI : Integrable (fun z ↦ H N (z,q)) μ := ((hf.const_mul 2).add (hg.const_mul 2)).mono_nonneg
      ((hHm N).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hUpper)
    refine ⟨hHI,?_⟩
    constructor
    · exact (integral_mono hHI ((hf.const_mul 2).add (hg.const_mul 2)) hUpper).trans_eq (by
        change (∫ z, 2*(F N (z,q))^2+2*(G (z,q))^2 ∂μ) = _
        rw [integral_add (hf.const_mul 2) (hg.const_mul 2),integral_const_mul,integral_const_mul])
    · have hInv (z : Z) : (G (z,q))^2 ≤ 2*(F N (z,q))^2+2*H N (z,q) := by
        dsimp only [H]
        nlinarith only [sq_nonneg (2*F N (z,q)-G (z,q))]
      exact (integral_mono hg ((hf.const_mul 2).add (hHI.const_mul 2)) hInv).trans_eq (by
        change (∫ z, 2*(F N (z,q))^2+2*H N (z,q) ∂μ) = _
        rw [integral_add (hf.const_mul 2) (hHI.const_mul 2),integral_const_mul,integral_const_mul])
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hF
  have hRows : ∀ᵐ q ∂ν, ∀ N ≥ N₀, Integrable (fun z ↦ (F N (z,q))^2) μ ∧ f N q ≤ B q := by
    rw [ae_all_iff]
    intro N
    by_cases hN : N ≥ N₀
    · exact (hN₀ N hN).mono (fun q hq _ ↦ hq)
    · exact ae_of_all _ fun q h ↦ (hN h).elim
  have hBoundG : ∀ᵐ q ∂ν, g q ≤ 2*B q := by
    filter_upwards [hG,hLim,hRows] with q hq hLimq hr
    have hZ : Tendsto (fun N ↦ 2*B q+2*e N q) atTop (𝓝 (2*B q)) := by
      simpa only [mul_zero,add_zero] using (hLimq.const_mul (2:ℝ)).const_add (2*B q)
    refine ge_of_tendsto hZ ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (hSec N q (hr N hN).1 hq).2.2.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hr N hN).2 (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have hBoundE : ∀ᶠ N in atTop, ∀ᵐ q ∂ν, Integrable (fun z ↦ H N (z,q)) μ ∧ e N q ≤ 6*B q := by
    filter_upwards [hF] with N hFN
    filter_upwards [hFN,hG,hBoundG] with q hf hg hBg
    refine ⟨(hSec N q hf.1 hg).1,(hSec N q hf.1 hg).2.1.trans ?_⟩
    linarith only [hf.2,hBg]
  have hInt : ∀ᶠ N in atTop, Integrable (H N) (μ.prod ν) := by
    filter_upwards [hBoundE] with N hN
    refine (integrable_prod_iff' (hHm N).aestronglyMeasurable).mpr ⟨hN.mono (fun _ h ↦ h.1),?_⟩
    apply ((hB.const_mul 6).mono_nonneg (hem N).aestronglyMeasurable
      (ae_of_all _ (hNon N)) (hN.mono (fun _ h ↦ h.2))).congr
    exact ae_of_all _ fun q ↦ integral_congr_ae (ae_of_all _ fun z ↦
      (Real.norm_of_nonneg (sq_nonneg (F N (z,q)-G (z,q)))).symm)
  have hConv : Tendsto (fun N ↦ ∫ q, e N q ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (α := Q) (G := ℝ) (μ := ν)]
    apply tendsto_integral_filter_of_dominated_convergence (fun q ↦ 6*B q)
    · exact Eventually.of_forall (fun N ↦ (hem N).aestronglyMeasurable)
    · exact hBoundE.mono (fun N hN ↦ hN.mono (fun q hq ↦ by rw [Real.norm_of_nonneg (hNon N q)]; exact hq.2))
    · exact hB.const_mul 6
    · exact hLim
  exact hConv.congr' (hInt.mono (fun N hN ↦ (integral_prod_symm (H N) hN).symm))

/-- The actual fixed-order diffusive occupation converges in spacetime L²
on ordered times stopped at any positive distance from the terminal pin. -/
theorem tendsto_integral_sq_sub_oyDiffusivePinnedOccupation_prefix {m r : ℕ}
    {t x ε : ℝ} {k : ℕ → ℕ} (ht : 0 < t) (hε : 0 < ε)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (a b : ∀ N, ↥(oyBoundedConfigurations (m+1) (k N+m)))
    (ha : ∀ N, (a N).val = oyConsecutiveParticleConfiguration (m+1) 0)
    (hb : ∀ N, (b N).val = oyConsecutiveParticleConfiguration (m+1) (k N)) :
    Tendsto (fun N ↦ ∫ p : (Fin (r+1) → ℝ) × (Fin (r+1) → ℝ),
      (oyDiffusivePinnedOccupation N t p.2 (a N) (b N) (N^2) p.1 -
        oyGaussianBridgeStripOccupation m p.2 t x p.1)^2
        ∂((volume : Measure (Fin (r+1) → ℝ)).prod (volume.restrict (oyOccupationPrefixTimeSet r t ε))))
      atTop (𝓝 0) := by
  let Z := Fin (r+1) → ℝ
  let S := oyOccupationPrefixTimeSet r t ε
  let ν : Measure Z := volume.restrict S
  have hS : MeasurableSet S := measurableSet_oyOccupationPrefixTimeSet r t ε
  let F (N : ℕ) (p : Z × Z) := oyDiffusivePinnedOccupation N t p.2 (a N) (b N) (N^2) p.1
  let G (p : Z × Z) := oyGaussianBridgeStripOccupation m p.2 t x p.1
  have hFm (N : ℕ) : Measurable (F N) := by
    unfold F oyDiffusivePinnedOccupation
    apply measurable_const.mul
    apply measurable_oyPoissonBridgeStripOccupation_comp _ _ _ _ measurable_snd
    exact Measurable.of_eval (fun j ↦ (measurable_oyDiffusivePoint N).fst.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hGm : Measurable G := measurable_oyGaussianBridgeStripOccupation_comp measurable_snd measurable_fst
  have hL := eventually_oyPoissonTerminalBox_le_sq m hk
  obtain ⟨C,D,hC,hD,hUniform⟩ := eventually_integral_sq_oyDiffusivePinnedOccupation_le
    (Nat.succ_pos m) ht hε hk hx
  let B (q : Z) := C*D^(r+1)*((m+1:ℕ):ℝ)^(r+1)*√t*oyInverseSqrtGapProduct 0 t q
  have hB : Integrable B ν := by
    have h := ((integral_oyInverseSqrtGapProduct (r+1) ht).1.const_mul
      (C*D^(r+1)*((m+1:ℕ):ℝ)^(r+1)*√t))
    exact IntegrableOn.mono_set h (fun _ hq ↦ hq.1)
  have hqMem : ∀ᵐ q ∂ν, q ∈ S := ae_restrict_mem hS
  have hTerminal (q : Z) (hq : q ∈ S) : q (Fin.last r) < t := hq.2.trans_lt (by linarith)
  refine integralOn_sq_sub_of_spatial_convergence (ν := ν) hFm hGm hB ?_ ?_ ?_
  · filter_upwards [hUniform,hL] with N hN hLN
    filter_upwards [hqMem] with q hq
    have hq' : q ∈ oyJumpSimplex (r+1) 0 t := hq.1
    have hUpper := hN (a N) (b N) (ha N) (hb N) r q hq'.1 (hq'.2 0).1 hq.2 (N^2) hLN
    refine ⟨hUpper.1,hUpper.2.trans ?_⟩
    have hEq :
        C*(D/√(q 0)*(∏ j : Fin r,D/√(q j.succ-q j.castSucc)))*((m+1:ℕ):ℝ)^(r+1) =
          C*D^(r+1)*((m+1:ℕ):ℝ)^(r+1)*oyInitialInverseSqrtGapProduct 0 q := by
      rw [oyInitialInverseSqrtGapProduct_eq_inv_sqrt hq'.1 (hq'.2 0).1]
      simp only [div_eq_mul_inv,prod_mul_distrib,Fin.prod_const,pow_succ]
      ring
    rw [hEq]
    have hWeight := oyInitialInverseSqrtGapProduct_le ht hq'
    exact (mul_le_mul_of_nonneg_left hWeight (by positivity : 0 ≤ C*D^(r+1)*((m+1:ℕ):ℝ)^(r+1))).trans_eq
      (by simp only [B,sub_zero]; ring)
  · filter_upwards [hqMem] with q hq
    exact integrable_gaussianOccupation_sq q hq.1.1 (hq.1.2 0).1 (hTerminal q hq) hk hx hL a b ha hb
  · filter_upwards [hqMem] with q hq
    exact tendsto_integral_sq_sub_oyPoissonBridgeStripOccupation_scaled q hq.1.1 (hq.1.2 0).1
      (hTerminal q hq) hk hx hL a b ha hb

end HalfSpaceKPZ.Polymer
