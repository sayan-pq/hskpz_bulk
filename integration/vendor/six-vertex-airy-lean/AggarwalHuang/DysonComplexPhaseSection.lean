import AggarwalHuang.DysonComplexPhaseCovering
import AggarwalHuang.CoveringIntervalLift

/-!
# Actual holomorphic inverse sections on convex complex phase regions

Covering-space lifting constructs a continuous inverse through any given
upper fiber point. The true local holomorphic inverse charts identify it
locally, providing its complex derivative throughout the region.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dysonComplexPhase_continuous_section {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    {J : Set ℂ} (hJ : IsOpen J) (hConvex : Convex ℝ J)
    (hBand : ∀ z ∈ J,|z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hAvoid : finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v) ∉ J)
    {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w₀ ∈ J) :
    let E := dysonGraphEdge t x u v
    let z₀ : J := ⟨finiteDysonPhase t E x w₀,hPhase⟩
    ∃ W : C(J,ℂ),W z₀=w₀ ∧ (∀ z,0 < (W z).im) ∧
      (∀ z,finiteDysonPhase t E x (W z)=z.val) ∧ Function.Injective W := by
  intro E z₀
  let H := {w : ℂ | 0 < w.im}
  let f := dysonUpperPhaseMap x t E
  let g := J.restrictPreimage f
  let e₀ : f ⁻¹' J := ⟨⟨w₀,hw₀⟩,hPhase⟩
  have he : g e₀=z₀ := rfl
  have hCov : IsCoveringMap g := isCoveringMap_dysonUpperPhaseMap_restrict_band x ht hv hMass k hJ hBand hAvoid
  letI : ContractibleSpace J := hConvex.contractibleSpace ⟨z₀.val,z₀.property⟩
  letI : LocallyPathConnectedSpace J := hConvex.locallyPathConnectedSpace
  obtain ⟨s,hs,-⟩ := existsUnique_continuous_covering_section hCov z₀ e₀ he
  let W : C(J,ℂ) := ⟨fun q => ((s q).val.val:ℂ),
    continuous_subtype_val.comp (continuous_subtype_val.comp s.continuous)⟩
  have hP (z : J) : finiteDysonPhase t E x (W z)=z.val := by
    exact congrArg Subtype.val (hs.2 z)
  refine ⟨W,?_,fun z => (s z).val.prop,hP,?_⟩
  · change ((s z₀).val.val:ℂ)=w₀
    rw [hs.1]
  · intro z q heq
    apply Subtype.ext
    have h := congrArg (finiteDysonPhase t E x) heq
    simpa only [hP] using h

theorem exists_dysonComplexPhase_holomorphic_section {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    {J : Set ℂ} (hJ : IsOpen J) (hConvex : Convex ℝ J)
    (hBand : ∀ z ∈ J,|z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hAvoid : finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v) ∉ J)
    {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w₀ ∈ J) :
    let E := dysonGraphEdge t x u v
    ∃ W : ℂ → ℂ,W (finiteDysonPhase t E x w₀)=w₀ ∧
      (∀ z ∈ J,0 < (W z).im) ∧
      (∀ z ∈ J,finiteDysonPhase t E x (W z)=z) ∧
      (∀ z ∈ J,HasDerivAt W (deriv (finiteDysonPhase t E x) (W z))⁻¹ z) ∧
      DifferentiableOn ℂ W J ∧ Set.InjOn W J := by
  classical
  intro E
  obtain ⟨V,hV₀,hUpper,hRight,hInj⟩ := exists_dysonComplexPhase_continuous_section x ht hv hMass k
    hJ hConvex hBand hAvoid hw₀ hPhase
  let W : ℂ → ℂ := fun z => if hz : z ∈ J then V ⟨z,hz⟩ else w₀
  have hW (z : ℂ) (hz : z ∈ J) : W z=V ⟨z,hz⟩ := dif_pos hz
  have hWU (z : ℂ) (hz : z ∈ J) : 0 < (W z).im := by rw [hW z hz]; exact hUpper _
  have hWR (z : ℂ) (hz : z ∈ J) : finiteDysonPhase t E x (W z)=z := by
    rw [hW z hz]
    exact hRight _
  have hWC : ContinuousOn W J := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact V.continuous.congr (fun z => (hW z z.prop).symm)
  have hD (z : ℂ) (hz : z ∈ J) :
      HasDerivAt W (deriv (finiteDysonPhase t E x) (W z))⁻¹ z := by
    have hwS : W z ≠ stieltjesSpectralPoint u v := by
      intro he
      apply hAvoid
      rw [←he,hWR z hz]
      exact hz
    obtain ⟨G,hG,hwG,hSource,hTarget,hInv,hDG,-⟩ :=
      exists_finiteDysonPhase_localInverse x ht hv hMass (hWU z hz) hwS
    have hzG : z ∈ G.target := by
      change finiteDysonPhase t E x (W z) ∈ G.target at hTarget
      rwa [hWR z hz] at hTarget
    have hCont : ContinuousAt W z := hWC.continuousAt (hJ.mem_nhds hz)
    have hJEvent : ∀ᶠ q in 𝓝 z,q ∈ J := hJ.mem_nhds hz
    have hGEvent : ∀ᶠ q in 𝓝 z,W q ∈ G.source := hCont (G.open_source.mem_nhds hwG)
    have hEvent : ∀ᶠ q in 𝓝 z,q ∈ J ∧ W q ∈ G.source := hJEvent.and hGEvent
    have hEq : W =ᶠ[𝓝 z] G.symm := hEvent.mono fun q hq => by
      have h := G.left_inv hq.2
      rw [hG,hWR q hq.1] at h
      exact h.symm
    have hInverseValue : G.symm z=W z := by
      change G.symm (finiteDysonPhase t E x (W z))=W z at hInv
      rwa [hWR z hz] at hInv
    have hDeriv := hDG z hzG
    rw [hInverseValue] at hDeriv
    exact hDeriv.congr_of_eventuallyEq hEq
  refine ⟨W,?_,hWU,hWR,hD,fun z hz => (hD z hz).differentiableAt.differentiableWithinAt,?_⟩
  · rw [hW _ hPhase]
    exact hV₀
  · intro z hz q hq he
    have h := congrArg (finiteDysonPhase t E x) he
    simpa only [hWR z hz,hWR q hq] using h

end
end AggarwalHuang
