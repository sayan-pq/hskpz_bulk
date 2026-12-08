import AggarwalHuang.DysonBoundaryGlobalPhaseCovering
import AggarwalHuang.CoveringIntervalLift

/-!
# Constructed global steep branches of the actual Dyson phase

Each prescribed upper point of a half-phase level has a global continuous
inverse real-phase branch on every convex open interval avoiding the unique
critical real phase. Covering-space lifting supplies the branch itself.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_dysonHalfPhase_global_section {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ) {J : Set ℝ}
    (hJ : IsOpen J) (hConvex : Convex ℝ J)
    (hAvoid : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re ∉ J)
    {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x w₀).im=Real.pi*((k:ℝ)+1/2))
    (hReal : (finiteDysonPhase t (dysonGraphEdge t x u v) x w₀).re ∈ J) :
    let E := dysonGraphEdge t x u v
    let q₀ : J := ⟨(finiteDysonPhase t E x w₀).re,hReal⟩
    ∃ W : C(J,ℂ),W q₀=w₀ ∧ (∀ q,0 < (W q).im) ∧
      (∀ q,finiteDysonPhase t E x (W q)=(q.val:ℂ)+((Real.pi*((k:ℝ)+1/2):ℝ):ℂ)*I) ∧
      Function.Injective W := by
  intro E q₀
  let L := dysonHalfPhaseLevel x t E k
  let f := dysonHalfPhaseCoordinate x t E k
  let g := J.restrictPreimage f
  let z₀ : L := ⟨w₀,hw₀,hPhase⟩
  let e₀ : f ⁻¹' J := ⟨z₀,hReal⟩
  have he : g e₀=q₀ := rfl
  have hCov : IsCoveringMap g := isCoveringMap_dysonHalfPhaseCoordinate_restrict_base x ht hv hMass k hJ hAvoid
  obtain ⟨s,hs,-⟩ := existsUnique_convexReal_covering_section hConvex hCov q₀ e₀ he
  let W : C(J,ℂ) := ⟨fun q => ((s q).val.val:ℂ),
    continuous_subtype_val.comp (continuous_subtype_val.comp s.continuous)⟩
  have hP (q : J) : finiteDysonPhase t E x (W q)=
      (q.val:ℂ)+((Real.pi*((k:ℝ)+1/2):ℝ):ℂ)*I := by
    have hRe := congrArg Subtype.val (hs.2 q)
    change (finiteDysonPhase t E x (W q)).re=q.val at hRe
    have hIm := (s q).val.prop.2
    apply Complex.ext
    · simpa using hRe
    · simpa [W] using hIm
  refine ⟨W,?_,fun q => (s q).val.prop.1,hP,?_⟩
  · change ((s q₀).val.val:ℂ)=w₀
    rw [hs.1]
  · intro q r hqr
    apply Subtype.ext
    have h := congrArg (fun z => (finiteDysonPhase t E x z).re) hqr
    change (finiteDysonPhase t E x (W q)).re = (finiteDysonPhase t E x (W r)).re at h
    rw [hP q,hP r] at h
    simpa using h

end
end AggarwalHuang
