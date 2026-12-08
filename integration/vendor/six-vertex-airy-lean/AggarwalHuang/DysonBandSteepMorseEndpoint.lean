import AggarwalHuang.DysonBandGlobalSteepBranch
import AggarwalHuang.DysonGlobalSteepMorseEndpoint

/-!
# Actual saddle endpoints of global steep branches throughout a phase band
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_band_global_steep_branch_from_morse {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (hσ : σ=1 ∨ σ= -1) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    let Q := ‖dysonSaddleHessian x u v‖*(v/1600)^2/2
    ∃ W : C(Ioi (0:ℝ),ℂ), (∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧ Function.Injective W ∧
      (∀ (q : ℝ) (hq : q ∈ Ioo 0 Q),W ⟨q,hq.1⟩=
        dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q) ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) := by
  intro P s Q
  have hh : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hσNe : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  let q₀ := Q/2
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; positivity
  have hq₀Q : q₀ < Q := by dsimp only [q₀]; linarith only [hQ]
  let ray := dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖
  have hRayUpper (q : ℝ) (hq : q ∈ Icc 0 Q) : 0 < (ray q).im :=
    dysonPhaseMorseRay_upper x hv hSrc hTarget d hd hq.1 hq.2
  have hRayPhase (q : ℝ) (hq : q ∈ Icc 0 Q) : P (ray q)=P s+(q:ℂ)*(σ:ℂ) := by
    have h := dysonPhaseMorseRay_phase x ht hv hMass hG hSrc hTarget d hd hDirection hq.1 hq.2
    change P (ray q)-P s=(σ*q:ℝ) at h
    push_cast at h
    linear_combination h
  obtain ⟨W,hBase,hUpper,hPhase,hInj⟩ := exists_dyson_band_global_steep_branch x ht hv hMass k hBand hσ
    hq₀ (hRayUpper q₀ ⟨hq₀.le,hq₀Q.le⟩) (hRayPhase q₀ ⟨hq₀.le,hq₀Q.le⟩)
  let K := Ioo 0 Q
  haveI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (0:ℝ) Q).isPreconnected
  have hRayCont : ContinuousOn ray (Icc 0 Q) := continuousOn_dysonPhaseMorseRay hv hh G hTarget d hd
  let L : C(K,ℂ) := ⟨fun q => ray q.val,hRayCont.comp_continuous continuous_subtype_val
    (fun q => ⟨q.prop.1.le,q.prop.2.le⟩)⟩
  let Z : C(K,ℂ) := ⟨fun q => W ⟨q.val,q.prop.1⟩,W.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hLiftEq : L=Z := by
    apply finiteDysonPhase_lift_unique x ht hv hMass L Z
      (fun q => hRayUpper q.val ⟨q.prop.1.le,q.prop.2.le⟩)
      (fun q => dysonPhaseMorseRay_ne_saddle x ht hv hMass hG hSrc hTarget d hd hσNe hDirection
        q.prop.1 q.prop.2.le)
      (fun q => (hRayPhase q.val ⟨q.prop.1.le,q.prop.2.le⟩).trans (hPhase ⟨q.val,q.prop.1⟩).symm)
      ⟨q₀,hq₀,hq₀Q⟩
    exact hBase.symm
  have hNearEq (q : ℝ) (hq : q ∈ Ioo 0 Q) : W ⟨q,hq.1⟩=ray q := by
    exact (congrFun (congrArg (fun f : C(K,ℂ) => (f : K → ℂ)) hLiftEq) ⟨q,hq⟩).symm
  refine ⟨W,hUpper,hPhase,hInj,hNearEq,?_⟩
  have hRayLimit := tendsto_dysonPhaseMorseRay_saddle x ht hv hMass hG hSrc hTarget d
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hNear : ∀ᶠ q : Ioi (0:ℝ) in Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0),q.val < Q :=
    hVal.eventually (isOpen_Iio.mem_nhds hQ)
  have hEq : W =ᶠ[Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)] (fun q => ray q.val) :=
    hNear.mono fun q hq => hNearEq q.val ⟨q.prop,hq⟩
  exact (hRayLimit.comp hVal).congr' hEq.symm


theorem exists_dyson_band_global_steep_branch_with_endpoint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ), (∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) := by
  intro P s
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,hc,hDes,hAsc,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hDirection : ∃ d : ℂ,‖d‖=1 ∧
      dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    rcases hσ with h|h
    · refine ⟨c,hc,?_⟩
      simpa only [h,one_mul] using hAsc
    · refine ⟨b,hb,?_⟩
      simpa only [h,neg_one_mul,Complex.ofReal_neg] using hDes
  obtain ⟨d,hd,hD⟩ := hDirection
  obtain ⟨W,hUpper,hPhase,hInj,-,hEndpoint⟩ :=
    exists_dyson_band_global_steep_branch_from_morse x ht hv hMass k hBand hσ hG hSrc hTarget d hd hD
  exact ⟨W,hUpper,hPhase,hInj,hEndpoint⟩

end
end AggarwalHuang
