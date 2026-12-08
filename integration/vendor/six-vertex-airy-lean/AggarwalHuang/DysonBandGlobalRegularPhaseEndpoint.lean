import AggarwalHuang.DysonPhaseLiftUniqueness
import AggarwalHuang.DysonBandGlobalSteepBranch

/-!
# A regular point of a band critical phase seeds a global ascent

The actual local phase inverse supplies a linear initial lift through
the prescribed regular point. Global continuation agrees with that
lift on a complete initial interval, so its endpoint is constructed
with the prescribed value.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_band_global_ascent_from_regular_critical_phase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hOff : w₀ ≠ stieltjesSpectralPoint u v)
    (hAt : finiteDysonPhase t (dysonGraphEdge t x u v) x w₀=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 w₀) := by
  intro P s
  obtain ⟨G,hG,hW₀,hSource,hTarget,hInv,-,-⟩ :=
    exists_finiteDysonPhase_localInverse x ht hv hMass hw₀ hOff
  change P w₀=P s at hAt
  change (G : ℂ → ℂ)=P at hG
  change P w₀ ∈ G.target at hTarget
  change G.symm (P w₀)=w₀ at hInv
  have hPs : P s ∈ G.target := hAt ▸ hTarget
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (G.open_target.mem_nhds hPs)
  let Q := δ/2
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let localRay := fun q : ℝ => G.symm (P s+(q:ℂ))
  have hArg (q : ℝ) (hq : q ∈ Icc 0 Q) : P s+(q:ℂ) ∈ G.target := by
    apply hBall
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1]
    dsimp only [Q] at hq
    linarith only [hq.2,hδ]
  have hLocalUpper (q : ℝ) (hq : q ∈ Icc 0 Q) : 0 < (localRay q).im :=
    (hSource (G.map_target (hArg q hq))).1
  have hLocalOff (q : ℝ) (hq : q ∈ Icc 0 Q) : localRay q ≠ s :=
    (hSource (G.map_target (hArg q hq))).2
  have hLocalPhase (q : ℝ) (hq : q ∈ Icc 0 Q) : P (localRay q)=P s+(q:ℂ) := by
    calc
      _ = G (localRay q) := (congrFun hG (localRay q)).symm
      _ = _ := G.right_inv (hArg q hq)
  have hLocalCont : ContinuousOn localRay (Icc 0 Q) :=
    G.continuousOn_symm.comp (by fun_prop) hArg
  have hLocalLimit : Tendsto localRay (𝓝 0) (𝓝 w₀) := by
    have hArgCont : Continuous (fun q : ℝ => P s+(q:ℂ)) := by fun_prop
    have hArgLimit : Tendsto (fun q : ℝ => P s+(q:ℂ)) (𝓝 0) (𝓝 (P s)) := by
      simpa only [Complex.ofReal_zero,add_zero] using hArgCont.tendsto 0
    have hInvAt : G.symm (P s)=w₀ := by rw [←hAt]; exact hInv
    unfold localRay
    simpa only [hInvAt,Function.comp_def] using (G.continuousAt_symm hPs).tendsto.comp hArgLimit
  let q₀ := Q/2
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; positivity
  have hq₀Q : q₀ < Q := by dsimp only [q₀]; linarith only [hQ]
  obtain ⟨W,hBase,hUpper,hPhase₀,hInj⟩ := exists_dyson_band_global_steep_branch x ht hv hMass k hBand
    (Or.inl (rfl : (1:ℝ)=1)) hq₀ (hLocalUpper q₀ ⟨hq₀.le,hq₀Q.le⟩)
    (by simpa only [Complex.ofReal_one,mul_one] using hLocalPhase q₀ ⟨hq₀.le,hq₀Q.le⟩)
  have hPhase (q : Ioi (0:ℝ)) : P (W q)=P s+(q.val:ℂ) := by
    simpa only [Complex.ofReal_one,mul_one] using hPhase₀ q
  let K := Ioo 0 Q
  haveI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (0:ℝ) Q).isPreconnected
  let L : C(K,ℂ) := ⟨fun q => localRay q.val,hLocalCont.comp_continuous continuous_subtype_val
    (fun q => ⟨q.prop.1.le,q.prop.2.le⟩)⟩
  let Z : C(K,ℂ) := ⟨fun q => W ⟨q.val,q.prop.1⟩,W.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hEq : L=Z := by
    apply finiteDysonPhase_lift_unique x ht hv hMass L Z
      (fun q => hLocalUpper q.val ⟨q.prop.1.le,q.prop.2.le⟩)
      (fun q => hLocalOff q.val ⟨q.prop.1.le,q.prop.2.le⟩)
      (fun q => (hLocalPhase q.val ⟨q.prop.1.le,q.prop.2.le⟩).trans (hPhase ⟨q.val,q.prop.1⟩).symm)
      ⟨q₀,hq₀,hq₀Q⟩
    exact hBase.symm
  have hNearEq (q : Ioi (0:ℝ)) (hq : q.val < Q) : W q=localRay q.val :=
    (congrFun (congrArg (fun F : C(K,ℂ) => (F : K → ℂ)) hEq) ⟨q.val,q.prop,hq⟩).symm
  refine ⟨W,hUpper,hPhase,hInj,?_⟩
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hNear : ∀ᶠ q : Ioi (0:ℝ) in Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0),q.val < Q :=
    hVal.eventually (isOpen_Iio.mem_nhds hQ)
  have hEventually : W =ᶠ[Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)] (fun q => localRay q.val) :=
    hNear.mono hNearEq
  exact (hLocalLimit.comp hVal).congr' hEventually.symm

end
end AggarwalHuang
