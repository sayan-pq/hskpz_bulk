import AggarwalHuang.DysonLocalFarMorseFrames
import AggarwalHuang.DysonPhaseCycleAllCells

/-! # Actual half-quantile windows supply every local/far phase-cell estimate -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 1400000 in
theorem dyson_phase_cycle_halfPhase_window_cells_integrable_integral_le_log_eight
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hW₁ : ∀ q,finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hW₂ : ∀ q,finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₁ : Tendsto W₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₂ : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let F := dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    ∀ mask : FourPhaseMask,Integrable F (fourPhaseCellMeasure μ ν mask) ∧
      (∫ p,‖F p‖ ∂fourPhaseCellMeasure μ ν mask) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  subst a
  subst b
  obtain ⟨F,R,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hab ha hb hShift
  have hShiftEq : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  exact dyson_phase_cycle_all_local_far_cells_integrable_integral_le_log_eight
    (x := x) (ht := ht) (hv₁ := hv₁) (hv₂ := hv₂) (hMass₁ := hMass₁) (hMass₂ := hMass₂)
    (k₁ := k) (k₂ := k) (hBand₁ := hBand₁) (hBand₂ := hBand₂)
    (hP := by linarith only [hP]) (hN := hN) (hT := hT) (hInv := hInv)
    (hA := hA) (hAP := hAP) (hX := hX) (ha := haAbs) (hb := hbAbs) (hShiftEq := hShiftEq)
    (W₁ := W₁) (W₂ := W₂) (Z₁ := Z₁) (Z₂ := Z₂)
    (hWU₁ := hWU₁) (hWU₂ := hWU₂) (hZU₁ := hZU₁) (hZU₂ := hZU₂)
    (hW₁ := hW₁) (hW₂ := hW₂) (hZ₁ := hZ₁) (hZ₂ := hZ₂)
    (hZE₁ := hZE₁) (hZE₂ := hZE₂) (hWE₁ := hWE₁) (hWE₂ := hWE₂)
    (G₁ := F.leftChart) (G₂ := F.rightChart) (hG₁ := F.left_map) (hG₂ := F.right_map)
    (hSrc₁ := F.left_source) (hSrc₂ := F.right_source) (hTarget₁ := F.left_target) (hTarget₂ := F.right_target)
    (d := F.leftDirection) (e := F.rightDirection) (hd := F.left_unit) (hNear := F.directions_near) (he := F.right_norm)
    (r := F.radius) (κ := F.coefficient) (hr := F.radius_pos) (hκ := F.coefficient_pos)
    (hD := F.left_hessian) (hE := F.right_hessian) (hScale := F.scale)
    (hSmall₁ := F.local_left) (hSmall₂ := F.local_right) (hCenters := F.centers)
    (GR₁ := R.leftChart) (GR₂ := R.rightChart) (hGR₁ := R.left_map) (hGR₂ := R.right_map)
    (hSrcR₁ := R.left_source) (hSrcR₂ := R.right_source) (hTargetR₁ := R.left_target) (hTargetR₂ := R.right_target)
    (dR := R.leftDirection) (eR := R.rightDirection) (hdR := R.left_unit) (hNearR := R.directions_near) (heR := R.right_norm)
    (rR := R.radius) (κR := R.coefficient) (hrR := R.radius_pos) (hκR := R.coefficient_pos)
    (hDR := R.left_hessian) (hER := R.right_hessian) (hScaleR := R.scale)
    (hSmallR₁ := R.local_left) (hSmallR₂ := R.local_right) (hCentersR := R.centers)

set_option maxHeartbeats 1400000 in
theorem dyson_phase_cycle_halfPhase_window_full_integrable_integral_le_log_eight
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hW₁ : ∀ q,finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hW₂ : ∀ q,finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₁ : Tendsto W₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₂ : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let F := dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    IntegrableOn F ((Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) fourPoleRealVolume ∧
      (∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0),‖F p‖ ∂fourPoleRealVolume) ≤
        16000000000000000000000000000000000000*(Real.log P)^8 := by
  subst a
  subst b
  obtain ⟨F,R,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hab ha hb hShift
  have hShiftEq : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  exact dyson_phase_cycle_full_integrable_integral_le_log_eight
    (x := x) (ht := ht) (hv₁ := hv₁) (hv₂ := hv₂) (hMass₁ := hMass₁) (hMass₂ := hMass₂)
    (k₁ := k) (k₂ := k) (hBand₁ := hBand₁) (hBand₂ := hBand₂)
    (hP := by linarith only [hP]) (hN := hN) (hT := hT) (hInv := hInv)
    (hA := hA) (hAP := hAP) (hX := hX) (ha := haAbs) (hb := hbAbs) (hShiftEq := hShiftEq)
    (W₁ := W₁) (W₂ := W₂) (Z₁ := Z₁) (Z₂ := Z₂)
    (hWU₁ := hWU₁) (hWU₂ := hWU₂) (hZU₁ := hZU₁) (hZU₂ := hZU₂)
    (hW₁ := hW₁) (hW₂ := hW₂) (hZ₁ := hZ₁) (hZ₂ := hZ₂)
    (hZE₁ := hZE₁) (hZE₂ := hZE₂) (hWE₁ := hWE₁) (hWE₂ := hWE₂)
    (G₁ := F.leftChart) (G₂ := F.rightChart) (hG₁ := F.left_map) (hG₂ := F.right_map)
    (hSrc₁ := F.left_source) (hSrc₂ := F.right_source) (hTarget₁ := F.left_target) (hTarget₂ := F.right_target)
    (d := F.leftDirection) (e := F.rightDirection) (hd := F.left_unit) (hNear := F.directions_near) (he := F.right_norm)
    (r := F.radius) (κ := F.coefficient) (hr := F.radius_pos) (hκ := F.coefficient_pos)
    (hD := F.left_hessian) (hE := F.right_hessian) (hScale := F.scale)
    (hSmall₁ := F.local_left) (hSmall₂ := F.local_right) (hCenters := F.centers)
    (GR₁ := R.leftChart) (GR₂ := R.rightChart) (hGR₁ := R.left_map) (hGR₂ := R.right_map)
    (hSrcR₁ := R.left_source) (hSrcR₂ := R.right_source) (hTargetR₁ := R.left_target) (hTargetR₂ := R.right_target)
    (dR := R.leftDirection) (eR := R.rightDirection) (hdR := R.left_unit) (hNearR := R.directions_near) (heR := R.right_norm)
    (rR := R.radius) (κR := R.coefficient) (hrR := R.radius_pos) (hκR := R.coefficient_pos)
    (hDR := R.left_hessian) (hER := R.right_hessian) (hScaleR := R.scale)
    (hSmallR₁ := R.local_left) (hSmallR₂ := R.local_right) (hCentersR := R.centers)

set_option maxHeartbeats 1400000 in
theorem dyson_signed_phase_cycle_halfPhase_window_full_integrable_integral_le_log_eight
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hW₁ : ∀ q,finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hW₂ : ∀ q,finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₁ : Tendsto W₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₂ : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (e₁ e₂ f₁ f₂ : Bool) :
    let F := dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂
    IntegrableOn F ((Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) fourPoleRealVolume ∧
      (∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0),‖F p‖ ∂fourPoleRealVolume) ≤
        16000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p in (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0),F p ∂fourPoleRealVolume‖ ≤
        16000000000000000000000000000000000000*(Real.log P)^8 := by
  subst a
  subst b
  obtain ⟨F,R,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hab ha hb hShift
  have hShiftEq : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  exact dyson_signed_phase_cycle_full_integrable_integral_le_log_eight
    (x := x) (ht := ht) (hv₁ := hv₁) (hv₂ := hv₂) (hMass₁ := hMass₁) (hMass₂ := hMass₂)
    (k₁ := k) (k₂ := k) (hBand₁ := hBand₁) (hBand₂ := hBand₂)
    (hP := by linarith only [hP]) (hN := hN) (hT := hT) (hInv := hInv)
    (hA := hA) (hAP := hAP) (hX := hX) (ha := haAbs) (hb := hbAbs) (hShiftEq := hShiftEq)
    (W₁ := W₁) (W₂ := W₂) (Z₁ := Z₁) (Z₂ := Z₂)
    (hWU₁ := hWU₁) (hWU₂ := hWU₂) (hZU₁ := hZU₁) (hZU₂ := hZU₂)
    (hW₁ := hW₁) (hW₂ := hW₂) (hZ₁ := hZ₁) (hZ₂ := hZ₂)
    (hZE₁ := hZE₁) (hZE₂ := hZE₂) (hWE₁ := hWE₁) (hWE₂ := hWE₂)
    (G₁ := F.leftChart) (G₂ := F.rightChart) (hG₁ := F.left_map) (hG₂ := F.right_map)
    (hSrc₁ := F.left_source) (hSrc₂ := F.right_source) (hTarget₁ := F.left_target) (hTarget₂ := F.right_target)
    (d := F.leftDirection) (e := F.rightDirection) (hd := F.left_unit) (hNear := F.directions_near) (he := F.right_norm)
    (r := F.radius) (κ := F.coefficient) (hr := F.radius_pos) (hκ := F.coefficient_pos)
    (hD := F.left_hessian) (hE := F.right_hessian) (hScale := F.scale)
    (hSmall₁ := F.local_left) (hSmall₂ := F.local_right) (hCenters := F.centers)
    (GR₁ := R.leftChart) (GR₂ := R.rightChart) (hGR₁ := R.left_map) (hGR₂ := R.right_map)
    (hSrcR₁ := R.left_source) (hSrcR₂ := R.right_source) (hTargetR₁ := R.left_target) (hTargetR₂ := R.right_target)
    (dR := R.leftDirection) (eR := R.rightDirection) (hdR := R.left_unit) (hNearR := R.directions_near) (heR := R.right_norm)
    (rR := R.radius) (κR := R.coefficient) (hrR := R.radius_pos) (hκR := R.coefficient_pos)
    (hDR := R.left_hessian) (hER := R.right_hessian) (hScaleR := R.scale)
    (hSmallR₁ := R.local_left) (hSmallR₂ := R.local_right) (hCentersR := R.centers) e₁ e₂ f₁ f₂

end
end AggarwalHuang
