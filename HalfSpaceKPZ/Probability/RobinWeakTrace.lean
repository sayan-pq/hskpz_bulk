module

public import HalfSpaceKPZ.Heat.RobinDerivativeWindow
public import HalfSpaceKPZ.Probability.SHEChaos
public import HalfSpaceKPZ.Probability.WienerRestriction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # The Robin boundary trace tested against ordered Wiener integrals -/

noncomputable section

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ

private theorem measurable_robinCorrection_time_pos (a : ℝ) :
    Measurable (fun q : ℝ≥0 × ℝ ↦ robinCorrection a q.1 q.2) := by
  unfold robinCorrection
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  simp only [heatKernel_apply]
  fun_prop

private theorem measurable_robinHeatKernelAtReal_time_pos (α y : ℝ) :
    Measurable (fun q : ℝ≥0 × ℝ≥0 ↦ robinHeatKernelAtReal α q.1 q.2 y) := by
  unfold robinHeatKernelAtReal
  have h := (measurable_robinCorrection_time_pos (α-1/2)).comp
    (measurable_fst.prodMk (measurable_snd.coe_nnreal_real.add_const y))
  exact ((measurable_heatKernel.comp
    (measurable_fst.prodMk (measurable_const.sub measurable_snd.coe_nnreal_real))).add
    (measurable_heatKernel.comp
      (measurable_fst.prodMk (measurable_const.add measurable_snd.coe_nnreal_real)))).sub
    (h.const_mul _)

/-- The Robin boundary identity is preserved after pairing a terminal
kernel against an integrable weight whose nonzero part is separated
from the zero time-gap face. -/
theorem hasDerivAt_integral_robinTerminal
    {D : Type*} [MeasurableSpace D] {μ : Measure D} (α : ℝ)
    {δ T R : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) (hR : 0 ≤ R)
    {τ x : D → ℝ≥0} (hτ : Measurable τ) (hx : Measurable x)
    {F : D → ℝ} (hF : Integrable F μ)
    (hBound : ∀ᵐ d ∂μ, F d ≠ 0 → δ ≤ (τ d:ℝ) ∧ (τ d:ℝ) ≤ T ∧ (x d:ℝ) ≤ R) :
    HasDerivAt (fun y ↦ ∫ d, F d * robinHeatKernelAtReal α (τ d) (x d) y ∂μ)
      ((α-1/2) * ∫ d, F d * robinHeatKernel α (τ d) (x d) 0 ∂μ) 0 := by
  let G (y : ℝ) (d : D) := F d * robinHeatKernelAtReal α (τ d) (x d) y
  let G' (y : ℝ) (d : D) := F d * deriv (robinHeatKernelAtReal α (τ d) (x d)) y
  let P (d : D) := robinHeatKernel α (τ d) (x d) 0
  have hP : Measurable P := (measurable_robinHeatKernel α).comp
    (hτ.prodMk (hx.prodMk measurable_const))
  have hG (y : ℝ) : AEStronglyMeasurable (G y) μ := hF.aestronglyMeasurable.mul
    ((measurable_robinHeatKernelAtReal_time_pos α y).comp (hτ.prodMk hx)).aestronglyMeasurable
  obtain ⟨C,hC,hC'⟩ := exists_bound_deriv_robinHeatKernelAtReal α hδ hδT hR
  let T' := T.toNNReal
  let B := (2+2*|α-1/2| * Real.exp ((α-1/2)^2*(T':ℝ))*√(Real.pi*(T':ℝ))) *
    (√(2*Real.pi*δ))⁻¹
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hG₀ : Integrable (G 0) μ := by
    apply (hF.norm.mul_const B).mono' (hG 0)
    filter_upwards [hBound] with d hd
    by_cases h : F d = 0
    · simp [G,h]
    · obtain ⟨h₁,h₂,_⟩ := hd h
      have ht : τ d ≠ 0 := (NNReal.coe_pos.mp (hδ.trans_le h₁)).ne'
      have hT' : τ d ≤ T' := by exact_mod_cast (h₂.trans (Real.le_coe_toNNReal T))
      change ‖F d * robinHeatKernel α (τ d) (x d) 0‖ ≤ ‖F d‖ * B
      rw [norm_mul,Real.norm_of_nonneg (robinHeatKernel_pos ht α _ _).le]
      refine mul_le_mul_of_nonneg_left ((robinHeatKernel_le_mul_full_of_le ht hT' α _ _).trans ?_)
        (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (heatKernel_le_inv_sqrt_of_time_ge hδ h₁ _) (by positivity)
  have hEq : G' 0 =ᵐ[μ] fun d ↦ (α-1/2) * G 0 d := by
    filter_upwards [hBound] with d hd
    by_cases h : F d = 0
    · simp [G,G',h]
    · have ht : τ d ≠ 0 := (NNReal.coe_pos.mp (hδ.trans_le (hd h).1)).ne'
      change F d * deriv (robinHeatKernelAtReal α (τ d) (x d)) 0 =
        (α-1/2) * (F d * P d)
      rw [(hasDerivAt_robinHeatKernelAtReal_zero α ht (x d)).deriv]
      exact mul_left_comm _ _ _
  have hDer : ∀ᵐ d ∂μ, ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt (G · d) (G' y d) y := by
    filter_upwards [hBound] with d hd
    intro y _
    by_cases h : F d = 0
    · simp only [G,G',h,zero_mul]
      exact hasDerivAt_const y 0
    · have ht : τ d ≠ 0 := (NNReal.coe_pos.mp (hδ.trans_le (hd h).1)).ne'
      rw [show G' y d = F d * deriv (robinHeatKernelAtReal α (τ d) (x d)) y from rfl,
        (hasDerivAt_robinHeatKernelAtReal α ht (x d) y).deriv]
      exact (hasDerivAt_robinHeatKernelAtReal α ht (x d) y).const_mul (F d)
  have hDom : ∀ᵐ d ∂μ, ∀ y ∈ Ioo (-1:ℝ) 1, ‖G' y d‖ ≤ ‖F d‖*C := by
    filter_upwards [hBound] with d hd
    intro y hy
    by_cases h : F d = 0
    · simp [G',h]
    · obtain ⟨h₁,h₂,h₃⟩ := hd h
      have hy' : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
      exact (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hC' _ _ _ h₁ h₂ h₃ hy') (norm_nonneg _))
  have hG'm : AEStronglyMeasurable (G' 0) μ := (hG₀.const_mul _).aestronglyMeasurable.congr hEq.symm
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)) (.of_forall hG)
    hG₀ hG'm hDom (hF.norm.mul_const C) hDer).2
  rw [integral_congr_ae hEq,integral_const_mul] at h
  exact h

private theorem inner_orderedWienerIntegral_sheChaosKernel
    {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime} (H : GaussianKernelBound p (b.2-a.2))
    (hab : a.2 < b.2) {n : ℕ} (g : OrderedWienerTests n) :
    ⟪orderedWienerIntegral n g,sheChaosKernel H hab⟫_ℝ =
      ⟪g,kernelChainTest H hab n⟫_ℝ := by
  classical
  rw [sheChaosKernel_eq_tsum]
  let L := innerSL ℝ (orderedWienerIntegral n g)
  change L (∑' i, sheChaosTerm H hab i) = _
  rw [L.map_tsum (summable_norm_sheChaosTerm H hab).of_norm]
  rw [tsum_eq_single n (show ∀ i ≠ n, L (sheChaosTerm H hab i) = 0 from
    fun i hi ↦ inner_orderedWienerIntegral_eq_zero hi.symm _ _)]
  exact (orderedWienerIntegral n).inner_map_map _ _

/-- The part of a tested Robin coefficient that precedes its terminal
deterministic kernel factor. -/
@[expose] def robinTerminalWeight (α : ℝ) (a : SpaceTime) {n : ℕ} (g : OrderedWienerTests (n+1))
    (z : Fin (n+1) → SpaceTime) : ℝ :=
  kernelChain (halfLineChainKernel (robinHeatKernel α)) n a (z (Fin.last n)) (Fin.init z) * g.val z

/-- The weak inward Robin derivative of the stochastic heat kernel against
a Wiener test separated from the terminal time face. The test may depend
on all earlier space-time coordinates in its chaos order. -/
theorem hasDerivWithinAt_inner_robinSHEKernel_terminalTrace
    (α s t : ℝ) (x : ℝ≥0) (hst : s < t) {n : ℕ} (g : OrderedWienerTests (n+1))
    {δ R : ℝ} (hδ : 0 < δ) (hδT : δ ≤ t-s) (hR : 0 ≤ R)
    (hg : Integrable (robinTerminalWeight α ((x:ℝ),s) g))
    (hwindow : ∀ᵐ z ∂(volume : Measure (Fin (n+1) → SpaceTime)),
      robinTerminalWeight α ((x:ℝ),s) g z ≠ 0 →
      let w := z (Fin.last n)
      s < w.2 ∧ δ ≤ t-w.2 ∧ 0 ≤ w.1 ∧ w.1 ≤ R) :
    HasDerivWithinAt (fun y : ℝ ↦ ⟪orderedWienerIntegral (n+1) g,
      robinSHEKernel α s t x y.toNNReal hst⟫_ℝ)
      ((α-1/2)*⟪orderedWienerIntegral (n+1) g,robinSHEKernel α s t x 0 hst⟫_ℝ) (Ici 0) 0 := by
  let a : SpaceTime := ((x:ℝ),s)
  let w (z : Fin (n+1) → SpaceTime) := z (Fin.last n)
  let τ (z : Fin (n+1) → SpaceTime) := (t-(w z).2).toNNReal
  let v (z : Fin (n+1) → SpaceTime) := (w z).1.toNNReal
  let F := robinTerminalWeight α a g
  have hw : Measurable w := measurable_pi_apply _
  have hτ : Measurable τ := (measurable_const.sub hw.snd).real_toNNReal
  have hv : Measurable v := hw.fst.real_toNNReal
  have hB : ∀ᵐ z ∂(volume : Measure (Fin (n+1) → SpaceTime)),
      F z ≠ 0 → δ ≤ (τ z:ℝ) ∧ (τ z:ℝ) ≤ t-s ∧ (v z:ℝ) ≤ R := by
    filter_upwards [hwindow] with z hz
    intro h
    have h := hz h
    dsimp only [τ,v]
    rw [Real.coe_toNNReal _ (hδ.le.trans h.2.1),Real.coe_toNNReal _ h.2.2.1]
    exact ⟨h.2.1,sub_le_sub_left h.1.le _,h.2.2.2⟩
  have hD := hasDerivAt_integral_robinTerminal α hδ hδT hR hτ hv hg hB
  have he (y : ℝ) (hy : y ∈ Ici (0:ℝ)) :
      (∫ z, F z * robinHeatKernelAtReal α (τ z) (v z) y) =
        ⟪orderedWienerIntegral (n+1) g,robinSHEKernel α s t x y.toNNReal hst⟫_ℝ := by
    rw [robinSHEKernel, inner_orderedWienerIntegral_sheChaosKernel]
    change _ = ⟪g.val,(kernelChainTest (a := a) (b := ((y.toNNReal:ℝ),t))
      (robinSHEKernelBound α (t-s)) hst (n+1)).val⟫_ℝ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_kernelChainTest (a := a) (b := ((y.toNNReal:ℝ),t))
      (robinSHEKernelBound α (t-s)) hst (n+1),hwindow] with z hz hW
    rw [Real.inner_apply,hz]
    have hsplit := kernelChain_snoc (halfLineChainKernel (robinHeatKernel α)) n a
      ((y.toNNReal:ℝ),t) (w z) (Fin.init z)
    rw [Fin.snoc_init_self] at hsplit
    change F z * robinHeatKernelAtReal α (τ z) (v z) y =
      g.val z * kernelChain (halfLineChainKernel (robinHeatKernel α)) (n+1) a ((y.toNNReal:ℝ),t) z
    rw [hsplit]
    by_cases h : F z = 0
    · rw [h,zero_mul]
      by_cases ho : (w z).2 ∈ Ioo s t
      · rw [ite_eq_left ho,← mul_assoc,mul_comm (g.val z)]
        change 0 = F z * _
        rw [h,zero_mul]
      · rw [ite_eq_right ho,mul_zero]
    · have h' := hW h
      have ho : (w z).2 ∈ Ioo s t := ⟨h'.1,sub_pos.mp (hδ.trans_le h'.2.1)⟩
      rw [ite_eq_left ho,halfLineChainKernel,ite_eq_left ⟨h'.2.2.1,y.toNNReal.coe_nonneg⟩,
        Real.toNNReal_coe,
        ← show (y.toNNReal:ℝ) = y from Real.coe_toNNReal _ hy,robinHeatKernelAtReal_coe]
      simp only [F,robinTerminalWeight,τ,v,w,Real.toNNReal_coe]
      ring
  have hD' := hD.hasDerivWithinAt (s := Ici (0:ℝ))
  have h0 := he 0 (mem_Ici.mpr le_rfl)
  have h0' : (∫ z, F z * robinHeatKernel α (τ z) (v z) 0) =
      ⟪orderedWienerIntegral (n+1) g,robinSHEKernel α s t x 0 hst⟫_ℝ := by
    simpa only [← robinHeatKernelAtReal_coe, NNReal.coe_zero, Real.toNNReal_zero] using h0
  rw [h0'] at hD'
  exact hD'.congr_of_mem (fun y hy ↦ (he y hy).symm) (mem_Ici.mpr le_rfl)

/-- The zeroth chaos has the same weak Robin trace, by the exact mean
identity for the stochastic kernel. -/
theorem hasDerivWithinAt_integral_robinSHEKernel_terminalTrace
    (α s t : ℝ) (x : ℝ≥0) (hst : s < t) :
    HasDerivWithinAt (fun y : ℝ ↦ ∫ ω, robinSHEKernel α s t x y.toNNReal hst ω ∂whiteNoiseLaw)
      ((α-1/2)*∫ ω, robinSHEKernel α s t x 0 hst ω ∂whiteNoiseLaw) (Ici 0) 0 := by
  rw [integral_robinSHEKernel]
  have h := (hasDerivAt_robinHeatKernelAtReal_zero α
    (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne' x).hasDerivWithinAt (s := Ici (0:ℝ))
  apply h.congr_of_mem _ (mem_Ici.mpr le_rfl)
  intro y hy
  rw [integral_robinSHEKernel, ← robinHeatKernelAtReal_coe, Real.coe_toNNReal _ hy]

/-- A compact cutoff for testing a Robin coefficient. All insertion times
stay away from the two endpoints and from one another. -/
@[expose] def robinTraceTestSupport (n : ℕ) (s t δ R : ℝ) : Set (Fin n → SpaceTime) :=
  {z | (∀ j, (z j).1 ∈ Icc 0 R ∧ (z j).2 ∈ Icc (s+δ) (t-δ)) ∧
    ∀ i j, i < j → δ ≤ (z j).2-(z i).2}

private theorem measurableSet_robinTraceTestSupport (n : ℕ) (s t δ R : ℝ) :
    MeasurableSet (robinTraceTestSupport n s t δ R) := by
  classical
  change MeasurableSet
    ({z : Fin n → SpaceTime | ∀ j, (z j).1 ∈ Icc 0 R ∧ (z j).2 ∈ Icc (s+δ) (t-δ)} ∩
      {z | ∀ i j, i < j → δ ≤ (z j).2-(z i).2})
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_Icc.preimage (measurable_pi_apply j).fst).inter
        (measurableSet_Icc.preimage (measurable_pi_apply j).snd)
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    have hm (k : Fin n) : Measurable (fun z : Fin n → SpaceTime ↦ (z k).2) :=
      (measurable_pi_apply k).snd
    by_cases h : i < j
    · simpa [h] using measurableSet_le (f := fun _ : Fin n → SpaceTime ↦ δ)
        measurable_const ((hm j).sub (hm i))
    · simp [h]

private theorem measure_robinTraceTestSupport_lt_top (n : ℕ) (s t δ R : ℝ) :
    volume (robinTraceTestSupport n s t δ R) < ∞ := by
  let K := max R (max |s+δ| |t-δ|)
  refine (measure_mono (t := Metric.closedBall 0 K) ?_).trans_lt measure_closedBall_lt_top
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  have hK : 0 ≤ K := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))
  apply (pi_norm_le_iff_of_nonneg hK).2
  intro j
  have h := hz.1 j
  refine max_le ?_ ?_
  · rw [Real.norm_of_nonneg h.1.1]
    exact h.1.2.trans (le_max_left _ _)
  · rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨
      (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))).trans ((neg_abs_le _).trans h.2.1),
      h.2.2.trans ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

private theorem kernelChain_le_pow_of_separation {p : ℝ → ℝ → ℝ → ℝ} {δ T : ℝ}
    (H : GaussianKernelBound p T) (hδ : 0 < δ) :
    ∀ n (a b : SpaceTime) (z : Fin n → SpaceTime),
      δ ≤ b.2-a.2 → b.2-a.2 ≤ T →
      (∀ j, δ ≤ (z j).2-a.2 ∧ δ ≤ b.2-(z j).2) →
      (∀ i j, i < j → δ ≤ (z j).2-(z i).2) →
      kernelChain p n a b z ≤ (H.constant*(√(2*Real.pi*δ))⁻¹)^(n+1) := by
  let C := H.constant*(√(2*Real.pi*δ))⁻¹
  have hC : 0 ≤ C := mul_nonneg H.constant_nonneg (by positivity)
  have hOne (a b : SpaceTime) (h₁ : δ ≤ b.2-a.2) (h₂ : b.2-a.2 ≤ T) :
      p (b.2-a.2) a.1 b.1 ≤ C := by
    have hd := hδ.trans_le h₁
    exact (H.le_mul_full _ _ _ hd h₂).trans (mul_le_mul_of_nonneg_left
      (heatKernel_le_inv_sqrt_of_time_ge hδ (by rwa [Real.coe_toNNReal _ hd.le]) _) H.constant_nonneg)
  intro n
  induction n with
  | zero =>
    intro a b z h₁ h₂ _ _
    simpa only [kernelChain,Nat.zero_add,pow_one] using hOne a b h₁ h₂
  | succ n ih =>
    intro a b z h₁ h₂ hGap hSep
    have h₃ : a.2 < (z 0).2 := sub_pos.mp (hδ.trans_le (hGap 0).1)
    have h₄ : (z 0).2 < b.2 := sub_pos.mp (hδ.trans_le (hGap 0).2)
    rw [kernelChain,ite_eq_left (show (z 0).2 ∈ Ioo a.2 b.2 from ⟨h₃,h₄⟩)]
    have hLeft := hOne a (z 0) (hGap 0).1 ((sub_le_sub_right h₄.le _).trans h₂)
    have hRight := ih (z 0) b (z ∘ Fin.succ) (hGap 0).2
      ((sub_le_sub_left h₃.le _).trans h₂)
      (fun j ↦ ⟨hSep 0 j.succ (Fin.succ_pos j),(hGap j.succ).2⟩)
      (fun i j hij ↦ hSep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    change _ ≤ C ^ (n+1+1)
    change _ ≤ C ^ (n+1) at hRight
    rw [pow_succ,mul_comm (C ^ (n+1)) C]
    exact mul_le_mul hLeft hRight (kernelChain_nonneg H.nonneg h₄ _) hC

/-- A Wiener test supported in a compact cutoff satisfies the integrability
and time-gap conditions for the weak Robin boundary trace. -/
theorem hasDerivWithinAt_inner_robinSHEKernel_cutoffTrace (α s t : ℝ) (x : ℝ≥0)
    (hst : s < t) {n : ℕ} (g : OrderedWienerTests (n+1)) {δ R : ℝ}
    (hδ : 0 < δ) (hδT : δ ≤ t-s) (hR : 0 ≤ R)
    (hg : ∀ᵐ z ∂(volume : Measure (Fin (n+1) → SpaceTime)),
      z ∉ robinTraceTestSupport (n+1) s t δ R → g.val z = 0) :
    HasDerivWithinAt (fun y : ℝ ↦ ⟪orderedWienerIntegral (n+1) g,
      robinSHEKernel α s t x y.toNNReal hst⟫_ℝ)
      ((α-1/2)*⟪orderedWienerIntegral (n+1) g,robinSHEKernel α s t x 0 hst⟫_ℝ) (Ici 0) 0 := by
  let A := robinTraceTestSupport (n+1) s t δ R
  have hA := measurableSet_robinTraceTestSupport (n+1) s t δ R
  let a : SpaceTime := ((x:ℝ),s)
  let w (z : Fin (n+1) → SpaceTime) := z (Fin.last n)
  let p := halfLineChainKernel (robinHeatKernel α)
  let H := robinSHEKernelBound α (t-s)
  let F (z : Fin (n+1) → SpaceTime) := kernelChain p n a (w z) (Fin.init z)
  let M := (H.constant*(√(2*Real.pi*δ))⁻¹)^(n+1)
  have hG : Integrable (⇑g.val) := by
    let _ : IsFiniteMeasure ((volume : Measure (Fin (n+1) → SpaceTime)).restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_robinTraceTestSupport_lt_top _ _ _ _ _⟩
    have hG' : IntegrableOn (⇑g.val) A := ((Lp.memLp g.val).restrict A).integrable (by norm_num)
    have hG'' : Integrable (A.indicator (⇑g.val)) volume := (integrable_indicator_iff hA).2 hG'
    exact hG''.congr (hg.mono fun z hz ↦ by
      by_cases hz' : z ∈ A
      · exact indicator_of_mem hz' _
      · rw [indicator_of_notMem hz',hz hz'])
  have hFm : Measurable F := by
    have hw : Measurable w := measurable_pi_apply _
    have hi : Measurable (fun z : Fin (n+1) → SpaceTime ↦ Fin.init z) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)
    exact (measurable_kernelChain H.measurable n).comp (measurable_const.prodMk (hw.prodMk hi))
  have hF (z : A) : 0 ≤ F z.val ∧ F z.val ≤ M := by
    have hgap : δ ≤ (w z.val).2 - s := by
      have h := (z.property.1 (Fin.last n)).2.1
      change δ ≤ (z.val (Fin.last n)).2-s
      linarith only [h]
    have hup : (w z.val).2-s ≤ t-s := by
      have h := (z.property.1 (Fin.last n)).2.2
      change (z.val (Fin.last n)).2-s ≤ t-s
      linarith only [h,hδ]
    refine ⟨kernelChain_nonneg H.nonneg (sub_pos.mp (hδ.trans_le hgap)) _,?_⟩
    exact kernelChain_le_pow_of_separation H hδ n a (w z.val) (Fin.init z.val) hgap hup
      (fun j ↦ ⟨by
        have h := (z.property.1 j.castSucc).2.1
        change δ ≤ (z.val j.castSucc).2-s
        linarith only [h],
        z.property.2 j.castSucc (Fin.last n) (Fin.castSucc_lt_last j)⟩)
      (fun i j hij ↦ z.property.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
  apply hasDerivWithinAt_inner_robinSHEKernel_terminalTrace α s t x hst g hδ hδT hR
  · apply (hG.norm.const_mul M).mono' (hFm.mul (Lp.stronglyMeasurable g.val).measurable).aestronglyMeasurable
    filter_upwards [hg] with z hz
    change ‖F z * g.val z‖ ≤ M*‖g.val z‖
    by_cases h : z ∈ A
    · obtain ⟨h₁,h₂⟩ := hF ⟨z,h⟩
      rw [norm_mul,Real.norm_of_nonneg h₁]
      exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    · rw [hz h,norm_zero,mul_zero,mul_zero,norm_zero]
  · filter_upwards [hg] with z hz
    intro h
    have hA' : z ∈ A := by
      by_contra hn
      exact h (by change F z * g.val z = 0; rw [hz hn,mul_zero])
    obtain ⟨⟨hx₁,hx₂⟩,⟨ht₁,ht₂⟩⟩ := hA'.1 (Fin.last n)
    exact ⟨by linarith only [ht₁,hδ],by linarith only [ht₂],hx₁,hx₂⟩

/-- Every square-integrable ordered test on the half-line time slab is an
`L²` limit of tests with compact, time-separated support. -/
theorem exists_robinTraceTestCutoffs {n : ℕ} {s t : ℝ} (hst : s < t)
    (g : OrderedWienerTestsWithin n {w : SpaceTime | 0 ≤ w.1 ∧ w.2 ∈ Ioo s t}) :
    ∃ G : ℕ → OrderedWienerTests n,
      Tendsto (fun m ↦ (G m).val) atTop (𝓝 g.val) ∧
      ∀ m : ℕ, ∀ᵐ z ∂(volume : Measure (Fin n → SpaceTime)),
        z ∉ robinTraceTestSupport n s t (min (t-s) (1 / ((m:ℝ)+1))) (m:ℝ) → (G m).val z = 0 := by
  let μ : Measure (Fin n → SpaceTime) := volume
  let S := {w : SpaceTime | 0 ≤ w.1 ∧ w.2 ∈ Ioo s t}
  let δ (m : ℕ) := min (t-s) (1 / ((m:ℝ)+1))
  let A (m : ℕ) := robinTraceTestSupport n s t (δ m) (m:ℝ)
  have hA (m : ℕ) : MeasurableSet (A m) := measurableSet_robinTraceTestSupport _ _ _ _ _
  have hSub (m : ℕ) : A m ⊆ orderedSimplex n := by
    intro z hz i j hij
    have hδ : 0 < δ m := lt_min (sub_pos.mpr hst) (by positivity)
    exact sub_pos.mp (hδ.trans_le (hz.2 i j hij))
  have hMem (m : ℕ) : MemLp ((A m).indicator (⇑g.val)) 2 μ :=
    (Lp.memLp g.val).indicator (hA m).nullMeasurableSet
  let F (m : ℕ) := (hMem m).toLp ((A m).indicator (⇑g.val))
  have hF (m : ℕ) : ⇑(F m) =ᵐ[μ] (A m).indicator (⇑g.val) := (hMem m).coeFn_toLp
  have hSupp (m : ℕ) : ∀ᵐ z ∂μ, z ∉ A m → F m z = 0 := by
    filter_upwards [hF m] with z hz hn
    rw [hz,indicator_of_notMem hn]
  have hOrd (m : ℕ) : F m ∈ OrderedWienerTests n := by
    apply (mem_supportedL2_iff μ).2
    exact (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).2
      ((hSupp m).mono fun z hz hn ↦ hz fun h ↦ hn (hSub m h))
  refine ⟨fun m ↦ ⟨F m,hOrd m⟩,?_,hSupp⟩
  change Tendsto F atTop (𝓝 g.val)
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_Ioo.preimage measurable_snd)
  have hOutside := (ae_restrict_iff' (measurableSet_orderedSimplexWithin n hS).compl).1
    ((mem_supportedL2_iff μ).1 g.property)
  have hEventually (z : Fin n → SpaceTime) (hz : z ∈ orderedSimplexWithin n S) :
      ∀ᶠ m in atTop, z ∈ A m := by
    have hcoord (i : Fin n) : z i ∈ S := hz.2 i (mem_univ i)
    have hSmall {r : ℝ} (hr : 0 < r) : ∀ᶠ m : ℕ in atTop, δ m ≤ r :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_lt_nhds hr)).mono
        fun m hm ↦ (min_le_right _ _).trans hm.le
    have hPos : ∀ᶠ m : ℕ in atTop, ∀ i, (z i).1 ≤ (m:ℝ) :=
      eventually_all.mpr fun i ↦ tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) (z i).1
    have hTime : ∀ᶠ m : ℕ in atTop, ∀ i, δ m ≤ (z i).2-s ∧ δ m ≤ t-(z i).2 :=
      eventually_all.mpr fun i ↦ (hSmall (sub_pos.mpr (hcoord i).2.1)).and
        (hSmall (sub_pos.mpr (hcoord i).2.2))
    have hPair : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin n, i < j → δ m ≤ (z j).2-(z i).2 := by
      refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
      by_cases hij : i < j
      · exact (hSmall (sub_pos.mpr (hz.1 hij))).mono fun _ hm _ ↦ hm
      · exact .of_forall fun _ h ↦ (hij h).elim
    filter_upwards [hPos,hTime,hPair] with m hp ht hpair
    exact ⟨fun i ↦ ⟨⟨(hcoord i).1,hp i⟩,
      ⟨by linarith only [(ht i).1],by linarith only [(ht i).2]⟩⟩,hpair⟩
  let Q (m : ℕ) (z : Fin n → SpaceTime) := ((A m).indicator (⇑g.val) z - g.val z)^2
  have hQ (m : ℕ) : ‖F m - g.val‖^2 = ∫ z, Q m z ∂μ := by
    rw [norm_sq_L2_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F m) g.val,hF m] with z hz hzm
    simp only [Q,hz,Pi.sub_apply,hzm]
  have hLim : Tendsto (fun m ↦ ∫ z, Q m z ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (α := Fin n → SpaceTime) (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun z ↦ (g.val z)^2)
    · intro m
      exact ((hMem m).aestronglyMeasurable.sub (Lp.memLp g.val).aestronglyMeasurable).pow 2
    · exact (Lp.memLp g.val).integrable_sq
    · intro m
      apply ae_of_all
      intro z
      by_cases h : z ∈ A m
      · simp [Q,indicator_of_mem h, sq_nonneg]
      · simp [Q,indicator_of_notMem h,Real.norm_of_nonneg (sq_nonneg (g.val z))]
    · filter_upwards [hOutside] with z hz
      refine tendsto_const_nhds.congr' ?_
      by_cases h : z ∈ orderedSimplexWithin n S
      · exact (hEventually z h).mono fun m hm ↦ by simp [Q,indicator_of_mem hm]
      · exact .of_forall fun m ↦ by
          have hzero : g.val z = 0 := hz h
          by_cases hm : z ∈ A m <;> simp [Q,hm,hzero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp (hLim.congr fun m ↦ (hQ m).symm)
  rw [Real.sqrt_zero] at h
  exact h.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

end HalfSpaceKPZ
