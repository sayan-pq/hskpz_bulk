module

public import HalfSpaceKPZ.Polymer.TropicalBrownianFiberRowVolume
public import HalfSpaceKPZ.Probability.ConsecutiveGridDensity

/-! # Disintegrate the real terminal triangle into consecutive row links -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set HalfSpaceKPZ
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem gelfandTsetlinLinkDensity_eq_fiberVolumeRatio {n : ℕ} {x : Fin (n+2) → ℝ}
    {y : Fin (n+1) → ℝ} (hx : StrictMono x) (hy : y ∈ gelfandTsetlinInterlacingRow x) :
    gelfandTsetlinLinkDensity x y =
      volume (tropicalHiddenFiber (fun i ↦ y i.rev)) *
        (volume (tropicalHiddenFiber (fun i ↦ x i.rev)))⁻¹ := by
  let S := tropicalHiddenFiber (fun i ↦ x i.rev)
  let R := tropicalHiddenFiber (fun i ↦ y i.rev)
  have hS : 0 < volume.real S := ENNReal.toReal_pos
    (volume_tropicalHiddenFiber_pos (fun _ _ hij ↦ hx (Fin.rev_lt_rev.mpr hij))).ne'
    (volume_tropicalHiddenFiber_rev_ne_top x)
  have hRot := strictMono_of_mem_gelfandTsetlinInterlacingRow hy
  have hReal : gelfandTsetlinRowDensity x y = volume.real R / volume.real S := by
    unfold R S
    rw [volumeReal_tropicalHiddenFiber_eq_gelfandTsetlin,
      volumeReal_tropicalHiddenFiber_eq_gelfandTsetlin,gelfandTsetlinFiberVolume_eq_vandermonde hx,
      gelfandTsetlinFiberVolume_eq_vandermonde hRot,Finset.prod_range_succ,gelfandTsetlinRowDensity]
    have hX : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
    have hC : (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    have hF : ((n+1).factorial:ℝ) ≠ 0 := by positivity
    field_simp
    rw [Finset.prod_range_succ (fun j ↦ (j.factorial:ℝ)) (n+1),
      Finset.prod_range_succ (fun j ↦ (j.factorial:ℝ)) n]
    ring
  rw [gelfandTsetlinLinkDensity,ite_eq_left hy,hReal,ENNReal.ofReal_div_of_pos hS,
    measureReal_def,measureReal_def,ENNReal.ofReal_toReal (volume_tropicalHiddenFiber_rev_ne_top y),
    ENNReal.ofReal_toReal (volume_tropicalHiddenFiber_rev_ne_top x),div_eq_mul_inv]

/-- The newest hidden row is sampled by the Dyson row link, and its
remaining lower coordinates have the same uniform interlacing-fiber law
at the new row. -/
theorem map_tropicalBrownianTerminalFiberKernel_splitRow {n : ℕ}
    {x : Fin (n+2) → ℝ} (hx : StrictMono x) :
    (tropicalBrownianTerminalFiberKernel (n+2) x).map (tropicalHiddenSplitRow (n+1)) =
      (gelfandTsetlinRowKernel (n+1) x).compProd (tropicalBrownianTerminalFiberKernel (n+1)) := by
  let Y := Fin (n+1) → ℝ
  let Z := TropicalHiddenIndex (n+1) → ℝ
  let U := tropicalHiddenFiber (fun i ↦ x i.rev)
  let V (y : Y) := tropicalHiddenFiber (fun i ↦ y i.rev)
  let O := gelfandTsetlinInterlacingRow x
  let S : Set (Y × Z) := {p | p.1 ∈ O ∧ p.2 ∈ V p.1}
  let g (p : Y × Z) := (V p.1).indicator (fun _ ↦ (volume (V p.1))⁻¹) p.2
  let f := gelfandTsetlinLinkDensity x
  have hU : MeasurableSet {p : Y × Z | p.2 ∈ V p.1} :=
    ((isClosed_tropicalHiddenInterlaces_joint (n+1)).preimage
      ((continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk continuous_snd)).measurableSet
  have hO : MeasurableSet O := measurableSet_gelfandTsetlinInterlacingRow x
  have hS : MeasurableSet S := (measurable_fst hO).inter hU
  have mG : Measurable g :=
    (((measurable_tropicalHiddenFiber_volume (n+1)).comp measurable_fst).inv).indicator hU
  have mF : Measurable f := (measurable_gelfandTsetlinLinkDensity (n+1)).comp measurable_prodMk_left
  have hAE : ∀ᵐ y ∂(volume.withDensity f), y ∈ O := by
    rw [ae_iff]
    change (volume.withDensity f) Oᶜ = 0
    rw [withDensity_apply _ hO.compl]
    calc
      _ = ∫⁻ _ : Y in Oᶜ, (0:ℝ≥0∞) := by
        apply setLIntegral_congr_fun hO.compl
        intro y hy
        exact ite_eq_right (show ¬ y ∈ gelfandTsetlinInterlacingRow x from hy)
      _ = _ := lintegral_zero
  have hK : ∀ᵐ y ∂volume.withDensity f, tropicalBrownianTerminalFiberKernel (n+1) y =
      volume.withDensity (fun z ↦ g (y,z)) := hAE.mono fun y hy ↦ by
    rw [tropicalBrownianTerminalFiberKernel_apply (strictMono_of_mem_gelfandTsetlinInterlacingRow hy)]
    change _ = volume.withDensity ((V y).indicator (fun _ ↦ (volume (V y))⁻¹))
    rw [withDensity_indicator (isClosed_tropicalHiddenFiber _).measurableSet,withDensity_const]
  rw [tropicalBrownianTerminalFiberKernel_apply hx,
    Measure.map_smul _ (tropicalHiddenSplitRow (n+1)).measurable.aemeasurable,
    map_restrict_tropicalHiddenFiber_split,
    gelfandTsetlinRowKernel_apply_of_strictMono hx,
    ← withDensity_prod_eq_compProd_of_ae_sections volume volume f g mF mG
      (tropicalBrownianTerminalFiberKernel (n+1)) hK]
  change (volume U)⁻¹ • volume.restrict S = (volume.prod volume).withDensity (fun p ↦ f p.1*g p)
  rw [← withDensity_const,← withDensity_indicator hS,Measure.volume_eq_prod]
  apply congrArg (Measure.withDensity _)
  funext p
  by_cases hy : p.1 ∈ O
  · by_cases hz : p.2 ∈ V p.1
    · rw [indicator_of_mem (show p ∈ S from ⟨hy,hz⟩)]
      change _ = gelfandTsetlinLinkDensity x p.1 *
        (V p.1).indicator (fun _ ↦ (volume (V p.1))⁻¹) p.2
      rw [gelfandTsetlinLinkDensity_eq_fiberVolumeRatio hx hy,indicator_of_mem hz]
      have hStrict := strictMono_of_mem_gelfandTsetlinInterlacingRow hy
      have hPos : volume (V p.1) ≠ 0 :=
        (volume_tropicalHiddenFiber_pos (fun _ _ hij ↦ hStrict (Fin.rev_lt_rev.mpr hij))).ne'
      have hnTop : volume (V p.1) ≠ ⊤ := volume_tropicalHiddenFiber_rev_ne_top p.1
      change (volume U)⁻¹ = (volume (V p.1)*(volume U)⁻¹)*(volume (V p.1))⁻¹
      rw [mul_right_comm,ENNReal.mul_inv_cancel hPos hnTop,one_mul]
    · rw [indicator_of_notMem (show p ∉ S from fun hp ↦ hz hp.2)]
      change _ = f p.1*(V p.1).indicator (fun _ ↦ (volume (V p.1))⁻¹) p.2
      rw [indicator_of_notMem hz,mul_zero]
  · rw [indicator_of_notMem (show p ∉ S from fun hp ↦ hy hp.1)]
    change _ = gelfandTsetlinLinkDensity x p.1 * g p
    rw [gelfandTsetlinLinkDensity,ite_eq_right hy,zero_mul]

/-- The largest hidden row alone has the exact canonical row-link law,
in increasing particle coordinates. -/
theorem map_tropicalBrownianTerminalFiberKernel_firstRow {n : ℕ}
    {x : Fin (n+2) → ℝ} (hx : StrictMono x) :
    (tropicalBrownianTerminalFiberKernel (n+2) x).map
      (fun z (i : Fin (n+1)) ↦ z (.inr i.rev)) =
      gelfandTsetlinRowKernel (n+1) x := by
  let I := tropicalHiddenSplitRow (n+1)
  have he : (fun z (i : Fin (n+1)) ↦ z (.inr i.rev)) = Prod.fst ∘ I := by
    funext z i
    exact (tropicalHiddenSplitRow_fst_apply z i).symm
  rw [he,← Measure.map_map measurable_fst I.measurable,
    map_tropicalBrownianTerminalFiberKernel_splitRow hx]
  exact Measure.fst_compProd _ _

/-- A strict top row produces a strictly interlacing hidden row almost
surely under the canonical row link. -/
theorem ae_gelfandTsetlinRowKernel_mem_interlacing {n : ℕ}
    {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    ∀ᵐ y ∂gelfandTsetlinRowKernel n x, y ∈ gelfandTsetlinInterlacingRow x := by
  rw [gelfandTsetlinRowKernel_apply_of_strictMono hx,ae_iff]
  change (volume.withDensity (gelfandTsetlinLinkDensity x)) (gelfandTsetlinInterlacingRow x)ᶜ = 0
  rw [withDensity_apply _ (measurableSet_gelfandTsetlinInterlacingRow x).compl]
  calc
    _ = ∫⁻ _ : Fin n → ℝ in (gelfandTsetlinInterlacingRow x)ᶜ, (0:ℝ≥0∞) := by
      apply setLIntegral_congr_fun (measurableSet_gelfandTsetlinInterlacingRow x).compl
      intro y hy
      exact ite_eq_right hy
    _ = _ := lintegral_zero

/-- Simulate all lower rows by the canonical consecutive row links, from
the visible row down to the last scalar. -/
@[expose] def gelfandTsetlinTriangleKernel :
    (n : ℕ) → Kernel (Fin (n+1) → ℝ) (TropicalHiddenIndex (n+1) → ℝ)
  | 0 => Kernel.deterministic (fun _ ↦ 0) measurable_const
  | n+1 => ((gelfandTsetlinRowKernel (n+1)).compProd
      ((gelfandTsetlinTriangleKernel n).comap Prod.snd measurable_snd)).map
        (tropicalHiddenSplitRow (n+1)).symm

instance (n : ℕ) : IsMarkovKernel (gelfandTsetlinTriangleKernel n) := by
  induction n with
  | zero => exact Kernel.isMarkovKernel_deterministic measurable_const
  | succ n ih =>
    change IsMarkovKernel (((gelfandTsetlinRowKernel (n+1)).compProd
      ((gelfandTsetlinTriangleKernel n).comap Prod.snd measurable_snd)).map
        (tropicalHiddenSplitRow (n+1)).symm)
    exact Kernel.IsMarkovKernel.map _ (tropicalHiddenSplitRow (n+1)).symm.measurable

/-- The full continuous terminal-fiber kernel is exactly iteration of
the usual Gelfand–Tsetlin row links. -/
theorem gelfandTsetlinTriangleKernel_eq_terminalFiber {n : ℕ}
    {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    gelfandTsetlinTriangleKernel n x = tropicalBrownianTerminalFiberKernel (n+1) x := by
  induction n with
  | zero =>
    have : IsEmpty (TropicalHiddenIndex 1) := inferInstanceAs (IsEmpty (Empty ⊕ Fin 0))
    have hS : tropicalHiddenFiber (fun i ↦ x i.rev) = Set.univ := by
      ext z
      exact ⟨fun _ ↦ mem_univ _,fun _ ↦ ⟨fun i ↦ Fin.elim0 i,trivial⟩⟩
    rw [gelfandTsetlinTriangleKernel,Kernel.deterministic_apply,
      tropicalBrownianTerminalFiberKernel_apply hx,hS,Measure.restrict_univ,
      Measure.volume_pi_eq_dirac 0,measure_univ,inv_one,one_smul]
  | succ n ih =>
    let A := gelfandTsetlinTriangleKernel n
    let I := tropicalHiddenSplitRow (n+1)
    let κ := gelfandTsetlinRowKernel (n+1)
    let η : Kernel ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) (TropicalHiddenIndex (n+1) → ℝ) :=
      A.comap Prod.snd measurable_snd
    have hSec : Kernel.sectR η x = A := by
      ext y s hs
      simp only [η,Kernel.sectR_apply,Kernel.comap_apply]
    change ((κ.compProd η).map I.symm) x = _
    rw [Kernel.map_apply _ I.symm.measurable,Kernel.compProd_apply_eq_compProd_sectR,hSec]
    have hAE : A =ᵐ[κ x] tropicalBrownianTerminalFiberKernel (n+1) :=
      (ae_gelfandTsetlinRowKernel_mem_interlacing hx).mono
        fun y hy ↦ ih (strictMono_of_mem_gelfandTsetlinInterlacingRow hy)
    rw [Measure.compProd_congr hAE,← map_tropicalBrownianTerminalFiberKernel_splitRow hx]
    change Measure.map I.symm
      (Measure.map I (tropicalBrownianTerminalFiberKernel (n+2) x)) = _
    rw [Measure.map_map I.symm.measurable I.measurable]
    have he : (I.symm : ((Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ)) → _) ∘ I = id :=
      funext I.symm_apply_apply
    rw [he,Measure.map_id]

end HalfSpaceKPZ.Polymer
