import AggarwalHuang.DysonBandInversePhaseDerivative
import AggarwalHuang.DysonMixedSteepPolePair
import AggarwalHuang.DysonPhaseLiftUniqueness

/-! # The actual ascent agrees with its inverse phase chart on the real diameter -/

namespace AggarwalHuang

open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1900000

theorem exists_dyson_ascent_inverse_disk_restricts_to_branch {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (Z : C(Ioi (0:ℝ), ℂ)) (hUpper : ∀ p, 0 < (Z p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ))
    (q : Ioi (0:ℝ)) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let c := Φ (Z q)
    let R := dysonBandPhaseInverseRadius q.val
    ∃ F : ℂ → ℂ, F c = Z q ∧
      (∀ ζ ∈ ball c R, 0 < (F ζ).im) ∧ DifferentiableOn ℂ F (ball c R) ∧
      InjOn F (ball c R) ∧ (∀ ζ ∈ ball c R, deriv F ζ = (deriv Φ (F ζ))⁻¹) ∧
      ∀ p : Ioi (0:ℝ), |p.val-q.val| < R → F (Φ (Z p)) = Z p := by
  intro Φ c R
  have hq : 0 < q.val := q.prop
  have hR : 0 < R := dysonBandPhaseInverseRadius_pos hq
  have hRq : R ≤ q.val/2 := min_le_left _ _
  have hRQuarter : R ≤ 1/4 := min_le_right _ _
  have hPhase' (p : Ioi (0:ℝ)) : Φ (Z p) = Φ (stieltjesSpectralPoint u v)+(p.val:ℂ) := hPhase p
  have hBand' : |(Φ (Z q)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
    rw [hPhase']
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hBand
  have hCrit : R ≤ ‖Φ (Z q)-Φ (stieltjesSpectralPoint u v)‖ := by
    rw [hPhase',add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    linarith only [hRq,hq]
  obtain ⟨F,hAt,hFU,hFPhase,hD,hDiff,hInj⟩ := exists_dysonComplexPhase_inverse_ball_of_band_margin
    x ht hv hMass k (hUpper q) hR (by linarith only [hBand',hRQuarter]) hCrit
  change F c = Z q at hAt
  change ∀ ζ ∈ ball c R, Φ (F ζ) = ζ at hFPhase
  change DifferentiableOn ℂ F (ball c R) at hDiff
  have hArc (p : ℝ) (hp : p ∈ Ioo (q.val-R) (q.val+R)) :
      Φ (stieltjesSpectralPoint u v)+(p:ℂ) ∈ ball c R := by
    have hAbs : |p-q.val| < R := abs_lt.mpr ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    rw [mem_ball,dist_eq_norm,show c = Φ (stieltjesSpectralPoint u v)+(q.val:ℂ) from hPhase' q]
    have hEq : Φ (stieltjesSpectralPoint u v)+(p:ℂ)-
        (Φ (stieltjesSpectralPoint u v)+(q.val:ℂ)) = ((p-q.val:ℝ):ℂ) := by push_cast; ring
    rw [hEq,Complex.norm_real,Real.norm_eq_abs]
    exact hAbs
  let J := Ioo (q.val-R) (q.val+R)
  haveI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo _ _).isPreconnected
  have hPos (p : J) : 0 < p.val := by
    have hp : q.val-R < p.val := p.prop.1
    linarith only [hp,hRq,hq]
  let A : C(J,ℂ) := ⟨fun p => F (Φ (stieltjesSpectralPoint u v)+(p.val:ℂ)),
    hDiff.continuousOn.comp_continuous (continuous_const.add (Complex.continuous_ofReal.comp
      continuous_subtype_val)) (fun p => hArc p.val p.prop)⟩
  let B : C(J,ℂ) := ⟨fun p => Z ⟨p.val,hPos p⟩,
    Z.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hAPhase (p : J) : Φ (A p) = Φ (stieltjesSpectralPoint u v)+(p.val:ℂ) :=
    hFPhase _ (hArc p.val p.prop)
  have hBPhase (p : J) : Φ (B p) = Φ (stieltjesSpectralPoint u v)+(p.val:ℂ) :=
    hPhase' ⟨p.val,hPos p⟩
  let q₀ : J := ⟨q.val,by constructor <;> linarith only [hR]⟩
  have hSame : A q₀ = B q₀ := by
    change F (Φ (stieltjesSpectralPoint u v)+(q.val:ℂ)) = Z q
    rw [←hPhase' q]
    exact hAt
  have hAB : A = B := finiteDysonPhase_lift_unique x ht hv hMass A B
    (fun p => hFU _ (hArc p.val p.prop)) (fun p he => by
      have h := hAPhase p
      rw [he] at h
      have hZ : (p.val:ℂ) = 0 := (add_left_cancel (show Φ (stieltjesSpectralPoint u v)+(p.val:ℂ) =
        Φ (stieltjesSpectralPoint u v)+0 by rw [add_zero,←h])).symm.symm
      exact (hPos p).ne' (Complex.ofReal_eq_zero.mp hZ))
    (fun p => (hAPhase p).trans (hBPhase p).symm) q₀ hSame
  refine ⟨F,hAt,hFU,hDiff,hInj,fun ζ hζ => (hD ζ hζ).deriv,?_⟩
  intro p hp
  have hpJ : p.val ∈ J := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hp
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
  rw [hPhase' p]
  exact congrArg (fun G : C(J,ℂ) => G ⟨p.val,hpJ⟩) hAB

end

end AggarwalHuang
