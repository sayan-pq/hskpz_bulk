module

public import HalfSpaceKPZ.Polymer.TropicalNativeTerminalRows

/-! # Joint chronological-to-Brownian convergence with the terminal mark -/

noncomputable section
public section

open Filter MeasureTheory Set HalfSpaceKPZ
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Visible melon observations together with the shorter terminal rows. -/
@[expose] def tropicalBrownianMarkedReadout {d : ℕ} {J : Type*} (t : J → ℝ≥0) (T : ℝ≥0)
    (f : C(Fin (d+1) × ℝ,ℝ)) :
    (J → Fin (d+1) → ℝ) × (TropicalHiddenIndex (d+1) → ℝ) :=
  (fun j i ↦ tropicalNativeMelonPath d f (i.rev,(t j:ℝ)),
    tropicalNativeHiddenRows 0 (T:ℝ) (d+1) (tropicalDriverLineSequence f))

/-- The exact marked physical readout from the chronological drivers. -/
@[expose] def tropicalChronologicalMarkedReadout {d : ℕ} {J : Type*} (N : ℕ) (t : J → ℝ≥0)
    (T : ℝ≥0) (ω : ℕ → TropicalWord d) :
    (J → Fin (d+1) → ℝ) × (TropicalHiddenIndex (d+1) → ℝ) :=
  (fun j ↦ tropicalChronologicalDysonReadout N (t j) ω,
    affineLatticePoint (rankThreeMesh N) (-((N:ℝ)*(T:ℝ))*rankThreeMesh N)
      (tropicalChronologicalTerminalTriangle N T ω).hiddenCoordinates)

private theorem continuous_tropicalDriverLineSequence_local (d : ℕ) :
    Continuous (tropicalDriverLineSequence (d := d)) := by
  apply continuous_pi
  intro j
  unfold tropicalDriverLineSequence
  split
  · exact ContinuousMap.continuous_precomp _
  · exact continuous_const

private theorem tendsto_tropicalMarkedCorrection (t : ℝ≥0) (i : ℕ) :
    Tendsto (fun N : ℕ ↦ ((i:ℝ)+(poissonDriverVertex N t:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N)
      atTop (𝓝 0) := by
  have hInv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := hInv.const_mul ((i:ℝ)+1)
  rw [mul_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hh
  exact Eventually.of_forall fun N ↦ by
    have he : (poissonDriverVertex N t:ℝ) = (⌊(N:ℝ)*(t:ℝ)⌋:ℤ) := by
      unfold poissonDriverVertex
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),he]
    change _ ≤ ((i:ℝ)+1)*(Real.sqrt (N:ℝ))⁻¹
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply abs_le.mpr
    have h₀ := Int.floor_le ((N:ℝ)*(t:ℝ))
    have h₁ := Int.lt_floor_add_one ((N:ℝ)*(t:ℝ))
    exact ⟨by linarith only [h₁,Nat.cast_nonneg (α := ℝ) i],by linarith only [h₀]⟩

/-- The native Brownian marked law is the joint weak limit of all
finite chronological visible evaluations and the full terminal mark. -/
theorem tendsto_tropicalChronologicalMarkedReadout (d : ℕ) {J : Type*} [Fintype J]
    (t : J → ℝ≥0) (T : ℝ≥0) :
    Tendsto (fun N ↦ (tropicalPoissonClockLaw d).map
      (tropicalChronologicalMarkedReadout N t T)) atTop
      (𝓝 ((brownianRankedDriverLaw d).map (tropicalBrownianMarkedReadout t T))) := by
  let m (N : ℕ) := N*N
  have hm (R : ℕ) : ∀ᶠ N : ℕ in atTop, N*R<m N := by
    filter_upwards [eventually_gt_atTop R] with N hN
    exact Nat.mul_lt_mul_of_pos_left hN (Nat.zero_lt_of_lt hN)
  let E := C(Fin (d+1) × ℝ,ℝ)
  let A (N : ℕ) (f : E) := (fun j ↦ tropicalMelonFloorReadout N (t j) (tropicalNativeMelonPath d f),
    tropicalNativeHiddenFloorReadout N T f)
  let B := tropicalBrownianMarkedReadout (d := d) t T
  have cLines := continuous_tropicalDriverLineSequence_local d
  have cVis := continuous_tropicalNativeMelonPath d
  have cHid := continuous_tropicalNativeHiddenRows 0 (d+1)
  have mA (N : ℕ) : Measurable (A N) := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun j ↦ (measurable_tropicalMelonFloorReadout N (t j)).comp cVis.measurable
    · apply Measurable.of_eval
      intro i
      unfold tropicalNativeHiddenFloorReadout
      exact (((continuous_apply i).comp (cHid.comp (cLines.prodMk continuous_const))).measurable).add_const _
  have mB : Measurable B := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (ContinuousMap.measurable_eval _).comp cVis.measurable
    · exact (cHid.comp (cLines.prodMk continuous_const)).measurable
  have hWeak := HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (tendsto_tropicalCenteredChronologicalDriver d hm) A B mA mB
  have hRead : ∀ᵐ f ∂(brownianRankedDriverLaw d : Measure E),
      Tendsto (fun p : ℕ × E ↦ A p.1 p.2) (atTop ×ˢ 𝓝 f) (𝓝 (B f)) := by
    apply ae_of_all
    intro f
    apply Tendsto.prodMk_nhds
    · refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
      have ht : Tendsto (fun N : ℕ ↦ tropicalMicroEdge N (poissonDriverVertex N (t j))) atTop (𝓝 (t j:ℝ)) :=
        tendsto_poissonGrid_floor_div (t j:ℝ) (t j).2
      have he : Tendsto (fun p : ℕ × E ↦ tropicalNativeMelonPath d p.2
          (i.rev,tropicalMicroEdge p.1 (poissonDriverVertex p.1 (t j))))
          (atTop ×ˢ 𝓝 f) (𝓝 (tropicalNativeMelonPath d f (i.rev,(t j:ℝ)))) :=
        continuous_eval.continuousAt.tendsto.comp
          ((cVis.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds (ht.comp tendsto_fst)))
      have hc := (tendsto_tropicalMarkedCorrection (t j) i.val).comp
        (tendsto_fst : Tendsto (Prod.fst : ℕ × E → ℕ) (atTop ×ˢ 𝓝 f) atTop)
      simpa only [A,B,tropicalBrownianMarkedReadout,tropicalMelonFloorReadout,
        Function.comp_apply,add_zero] using he.add hc
    · refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have ht : Tendsto (fun N : ℕ ↦ tropicalMicroEdge N (poissonDriverVertex N T)) atTop (𝓝 (T:ℝ)) :=
        tendsto_poissonGrid_floor_div (T:ℝ) T.2
      have he : Tendsto (fun p : ℕ × E ↦
          tropicalNativeHiddenRows 0 (tropicalMicroEdge p.1 (poissonDriverVertex p.1 T)) (d+1)
            (tropicalDriverLineSequence p.2) i)
          (atTop ×ˢ 𝓝 f) (𝓝 (tropicalNativeHiddenRows 0 (T:ℝ) (d+1) (tropicalDriverLineSequence f) i)) :=
        (((continuous_apply i).comp cHid).continuousAt.tendsto.comp
          ((cLines.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds (ht.comp tendsto_fst)))
      have hc := (tendsto_tropicalMarkedCorrection T 0).comp
        (tendsto_fst : Tendsto (Prod.fst : ℕ × E → ℕ) (atTop ×ˢ 𝓝 f) atTop)
      simpa only [A,B,tropicalBrownianMarkedReadout,tropicalNativeHiddenFloorReadout,
        Function.comp_apply,Nat.cast_zero,zero_add,add_zero] using he.add hc
  apply (hWeak hRead).congr'
  have hBounds (u : ℝ≥0) : ∀ᶠ N in atTop, poissonDriverVertex N u ≤ m N := by
    let R : ℕ := ⌈(u:ℝ)⌉₊
    filter_upwards [hm R] with N hN
    have hR : (u:ℝ)≤(R:ℝ) := Nat.le_ceil _
    have hI : ⌊(N:ℝ)*(u:ℝ)⌋ ≤ (N*R:ℕ) := by
      rw [Int.floor_le_iff]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg N)]
    exact (by simpa only [poissonDriverVertex,Int.toNat_natCast] using Int.toNat_le_toNat hI :
      poissonDriverVertex N u≤N*R).trans hN.le
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_all.mpr (fun j : J ↦ hBounds (t j)),
    hBounds T] with N hN htN hTN
  let X := tropicalCenteredChronologicalDriver (d := d) N (m N)
  have mX : Measurable X := measurable_tropicalCenteredChronologicalDriver _ _
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (mA N) mX]
  congr 1
  funext ω
  refine Prod.ext ?_ (tropicalNativeHiddenFloorReadout_chronological hN T hTN ω)
  funext j
  exact tropicalMelonFloorReadout_chronological hN (t j) (htN j) ω

end HalfSpaceKPZ.Polymer
