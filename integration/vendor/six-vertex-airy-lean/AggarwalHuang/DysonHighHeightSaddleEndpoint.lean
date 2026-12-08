import AggarwalHuang.DysonHighDescentHeightArc
import AggarwalHuang.HeightCurveVelocityEndpoint
import AggarwalHuang.DysonPhaseHighGraphVelocity

/-! # The actual high-height descent at its saddle endpoint and at infinity -/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_highHeight_saddle_endpoint {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop)
    (hStrict : StrictMono (fun q => (W q).im))
    (hHeightEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (τ : ℂ)
    (hVelocity : Tendsto (fun q : Ioi (0:ℝ) =>
      (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W q))⁻¹)/
        (((-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W q))⁻¹).im:ℝ):ℂ))
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 τ)) :
    let s := stieltjesSpectralPoint u v
    let P := positiveHeightCurvePath W hStrict hHeightEnd hHeight s
    let V (q : ℝ) := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹
    let VH := positiveHeightCurveVelocity W hStrict hHeightEnd hHeight V
    P v=s ∧ ContinuousOn P (Ici v) ∧ (∀ y ∈ Ici v,(P y).im=y) ∧
      (∀ y,v < y → HasDerivAt P (VH y) y) ∧ ContinuousOn VH (Ioi v) ∧
      Tendsto VH (𝓝[>] v) (𝓝 τ) ∧ HasDerivWithinAt P τ (Ioi v) v := by
  intro s P V VH
  let D := dyson_high_descent_height_data x ht hv hMass W hUpper hPhase hEndpoint hHeight
  have hPv : P v=s := by simp [P,positiveHeightCurvePath,positiveHeightInverseParameter]
  have hPath := tendsto_positiveHeightCurvePath_saddle W hStrict hHeightEnd hHeight s hEndpoint
  have hAt : ContinuousWithinAt P (Ioi v) v := by
    change Tendsto P (𝓝[>] v) (𝓝 (P v))
    rw [hPv]
    exact hPath
  have hPI : ContinuousOn P (Ioi v) := continuousOn_positiveHeightCurvePath W hStrict hHeightEnd hHeight s
  have hPC : ContinuousOn P (Ici v) := by
    intro y hy
    have hy' : v ≤ y := hy
    rcases hy'.eq_or_lt with he|he
    · subst y
      exact (continuousWithinAt_Ioi_iff_Ici (a := v) (f := P)).mp hAt
    · exact (hPI.continuousAt (isOpen_Ioi.mem_nhds he)).continuousWithinAt
  have hDeriv (y : ℝ) (hy : v < y) : HasDerivAt P (VH y) y :=
    hasDerivAt_positiveHeightCurvePath W hStrict hHeightEnd hHeight s V D.2.2.2.1 D.2.2.2.2 hy
  have hVReal : Tendsto (fun q : ℝ => V q/((V q).im:ℂ)) (𝓝[>] 0) (𝓝 τ) := by
    apply tendsto_positive_real_of_subtype_zero
    simpa only [V,positiveCurveExtension_of_pos W s (show 0 < _ from Subtype.property _)] using hVelocity
  have hVL := tendsto_positiveHeightCurveVelocity_saddle W hStrict hHeightEnd hHeight V τ hVReal
  refine ⟨hPv,hPC,?_,hDeriv,continuousOn_positiveHeightCurveVelocity W hStrict hHeightEnd hHeight V
    D.2.2.1 D.2.2.2.2,hVL,?_⟩
  · intro y hy
    have hy' : v ≤ y := hy
    rcases hy'.eq_or_lt with he|he
    · subst y
      rw [hPv,stieltjesSpectralPoint_im]
    · exact positiveHeightCurvePath_im W hStrict hHeightEnd hHeight s he
  · exact hasDerivWithinAt_right_of_continuous_derivative_limit P VH v τ (Ioi v)
      self_mem_nhdsWithin hAt (fun y hy => hDeriv y hy) hVL

theorem dyson_highHeight_velocity_tendsto_I {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (W : C(Ioi (0:ℝ),ℂ))
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hStrict : StrictMono (fun q => (W q).im))
    (hHeightEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) :
    let s := stieltjesSpectralPoint u v
    let V (q : ℝ) := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹
    Tendsto (positiveHeightCurveVelocity W hStrict hHeightEnd hHeight V) atTop (𝓝 I) := by
  intro s V
  let E := dysonGraphEdge t x u v
  let Φ := finiteDysonPhase t E x
  have hImag : ∀ᶠ q in atTop,(Φ (W q)).im=(Φ s).im := Eventually.of_forall fun q => by
    have h := hPhase q
    change Φ (W q)=Φ s-(q.val:ℂ) at h
    rw [h,Complex.sub_im,Complex.ofReal_im,sub_zero]
  have hReal := tendsto_re_observation_of_fixed_phase_and_im_atTop x ht E (Φ s).im W hHeight hImag
  have hNorm := tendsto_heightNormalized_phase_descent_velocity_I x ht E W hReal hHeight
  have hRestr : Tendsto (fun q : Ioi (0:ℝ) => V q.val/((V q.val).im:ℂ)) atTop (𝓝 I) := by
    simpa only [V,positiveCurveExtension_of_pos W s (show 0 < _ from Subtype.property _)] using hNorm
  have hR : Tendsto (fun q : ℝ => V q/((V q).im:ℂ)) atTop (𝓝 I) :=
    tendsto_comp_val_Ioi_atTop.mp hRestr
  exact tendsto_positiveHeightCurveVelocity_atTop W hStrict hHeightEnd hHeight V I hR

theorem dyson_highHeight_path_re_tendsto_observation {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (W : C(Ioi (0:ℝ),ℂ))
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hStrict : StrictMono (fun q => (W q).im))
    (hHeightEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) :
    Tendsto (fun y => (positiveHeightCurvePath W hStrict hHeightEnd hHeight (stieltjesSpectralPoint u v) y).re)
      atTop (𝓝 (dysonGraphEdge t x u v)) := by
  let E := dysonGraphEdge t x u v
  let Φ := finiteDysonPhase t E x
  let s := stieltjesSpectralPoint u v
  have hImag : ∀ᶠ q in atTop,(Φ (W q)).im=(Φ s).im := Eventually.of_forall fun q => by
    have h := hPhase q
    change Φ (W q)=Φ s-(q.val:ℂ) at h
    rw [h,Complex.sub_im,Complex.ofReal_im,sub_zero]
  have hReal := tendsto_re_observation_of_fixed_phase_and_im_atTop x ht E (Φ s).im W hHeight hImag
  have hRestr : Tendsto (fun q : Ioi (0:ℝ) => (positiveCurveExtension W s q.val).re) atTop (𝓝 E) := by
    convert hReal using 1
    funext q
    rw [positiveCurveExtension_of_pos W s q.prop]
  have hExt : Tendsto (fun q : ℝ => (positiveCurveExtension W s q).re) atTop (𝓝 E) :=
    tendsto_comp_val_Ioi_atTop.mp hRestr
  exact hExt.comp (tendsto_positiveHeightInverseParameter_atTop W hStrict hHeightEnd hHeight)

end
end AggarwalHuang
