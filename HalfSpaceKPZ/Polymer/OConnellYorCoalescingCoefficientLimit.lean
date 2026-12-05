module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingResummation
public import HalfSpaceKPZ.Polymer.LpTruncationLimit

/-! # The fixed-order coalescing coefficient from local convergence and a time tail -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- The part of the ordered physical interval separated from its terminal time. -/
@[expose] def oyCoalescingInterior (r : ℕ) (t δ : ℝ) : Set (Fin (r+1) → ℝ × ℝ) :=
  oyCoalescingTimeSupport (r+1) t ∩ {z | (z (Fin.last r)).2 ≤ t-δ}

theorem measurableSet_oyCoalescingInterior (r : ℕ) (t δ : ℝ) : MeasurableSet (oyCoalescingInterior r t δ) := by
  apply (measurableSet_oyCoalescingTimeSupport (r+1) t).inter
  change MeasurableSet ((fun z : Fin (r+1) → ℝ × ℝ ↦ (z (Fin.last r)).2) ⁻¹' Iic (t-δ))
  exact measurableSet_Iic.preimage (measurable_snd.comp (measurable_pi_apply _))

private theorem eLpNorm_two_eq_ofReal_sqrt_sq_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ z,f z^2 ∂μ)) := by
  let F := hf.toLp f
  have h : ‖F‖^2 = ∫ z,f z^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq F,L2.inner_def]
    exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun z hz ↦ by
      change ⟪F z,F z⟫_ℝ = f z ^ 2
      rw [Real.inner_apply,show F z = f z from hz,pow_two])
  rw [← Lp.eNorm_toLp hf,← h,Real.sqrt_sq (norm_nonneg F),ofReal_norm]

/-- Local squared-error convergence and the uniform terminal tail identify
the strong limit as the exact Gaussian occupation test in the ordered space. -/
theorem exists_tendsto_oyCoalescingOrderTest_of_local_and_tail {m r : ℕ} {t x : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t) (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x)) :
    let f (N : ℕ) := oyCoalescingOrderCoefficient m r N (k N) t
    let g := oyGaussianCoalescingOrderCoefficient m r t x
    (∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦ ∫ z in oyCoalescingInterior r t δ,(f N z-g z)^2) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      (∫ z in (oyCoalescingInterior r t δ)ᶜ,(f N z)^2) ≤ ε) →
    ∃ G : OrderedWienerTests (r+1), ⇑G.val =ᵐ[volume] g ∧
      Tendsto (fun N : ℕ ↦ orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N (k N) t))
        atTop (𝓝 G) := by
  intro f g hLocal hTail
  let μ : Measure (Fin (r+1) → ℝ × ℝ) := volume
  let F (N : ℕ) := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N (k N) t)
  have hBox := eventually_oyPoissonTerminalBox_le_sq m hk
  have hActual : ∀ᶠ N : ℕ in atTop, ⇑(F N).val =ᵐ[μ] f N := by
    filter_upwards [hBox,eventually_gt_atTop (0:ℕ)] with N hB hN
    exact ae_oyCoalescingOrderCoefficient_eq_actual hN hB ht
  have hf (N : ℕ) : AEStronglyMeasurable (f N) μ :=
    (measurable_oyCoalescingOrderCoefficient m r N (k N) t).aestronglyMeasurable
  have hg : AEStronglyMeasurable g μ := (measurable_oyGaussianCoalescingOrderCoefficient m r t x).aestronglyMeasurable
  have hPoint : ∀ᵐ z ∂μ,Tendsto (fun N ↦ f N z) atTop (𝓝 (g z)) :=
    ae_of_all _ (tendsto_oyCoalescingOrderCoefficient hk hx)
  obtain ⟨K,hK⟩ := exists_eventually_oyRescaledNonintersectingWick_coeff_norm_le
    (m := m+1) (Nat.succ_pos _) ht hk hx (L := fun N ↦ N^2) (by simpa only [Nat.add_sub_cancel] using hBox)
  have hBound : ∀ᶠ N : ℕ in atTop,eLpNorm (f N) 2 μ ≤ ENNReal.ofReal (K*(1/2:ℝ)^(r+1)) := by
    filter_upwards [hActual,hK] with N ha hh
    rw [← eLpNorm_congr_ae ha,← Lp.eNorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hh (r+1))
  have hG : MemLp g 2 μ := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr
    ((eLpNorm_limit_le_of_eventually μ 2 f g hf hg hPoint hBound).trans_lt ENNReal.ofReal_lt_top)
  have hF : ∀ᶠ N : ℕ in atTop, MemLp (f N) 2 μ := hActual.mono fun N h ↦
    (Lp.memLp (F N).val).ae_eq h
  let G : OrderedWienerTests (r+1) := ⟨hG.toLp g,(mem_supportedL2_iff μ).mpr (by
    have hOut : ∀ᵐ z ∂μ.restrict (orderedSimplex (r+1))ᶜ, z ∈ (orderedSimplex (r+1))ᶜ :=
      ae_restrict_mem (measurableSet_orderedSimplex (r+1)).compl
    filter_upwards [(MemLp.coeFn_toLp hG).filter_mono (ae_mono (Measure.restrict_le_self)) ,
      hOut] with z hz hS
    rw [hz]
    exact indicator_of_notMem (fun h : z ∈ oyCoalescingTimeSupport (r+1) t ↦ hS h.1) _)⟩
  refine ⟨G,MemLp.coeFn_toLp hG,tendsto_subtype_rng.mpr ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun N ↦ (F N).val) G.val).mpr
  refine (tendsto_eLpNorm_sub_of_truncations μ (p := 2) (by norm_num) f g hf hg hPoint ?_).congr' ?_
  · intro δ hδ
    let A := min δ 1
    have hA : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hA₀ : 0 < A.toReal := ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne' hA
    obtain ⟨ε,hε,hOut⟩ := hTail (A.toReal^2) (sq_pos_of_pos hA₀)
    let S := oyCoalescingInterior r t ε
    refine ⟨S,measurableSet_oyCoalescingInterior r t ε,?_,?_⟩
    · have h := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp (hLocal ε hε)
      simp only [Function.comp_apply,Real.sqrt_zero,ENNReal.ofReal_zero] at h
      refine h.congr' (hF.mono fun N hfN ↦ ?_)
      exact (eLpNorm_two_eq_ofReal_sqrt_sq_integral ((hfN.sub hG).restrict S)).symm
    · filter_upwards [hF,hOut] with N hfN hOut
      rw [eLpNorm_two_eq_ofReal_sqrt_sq_integral (hfN.restrict Sᶜ)]
      refine (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hOut)).trans ?_
      rw [Real.sqrt_sq hA₀.le,ENNReal.ofReal_toReal hA]
      exact min_le_left _ _
  · filter_upwards [hActual] with N ha
    exact eLpNorm_congr_ae (ha.symm.sub (MemLp.coeFn_toLp hG).symm)

end HalfSpaceKPZ.Polymer
