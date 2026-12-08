import AggarwalHuang.DysonBoundaryGlobalPhaseProper
import AggarwalHuang.DysonPhaseLocalInverse
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Actual real charts on the noncritical half-phase level

The complex inverse phase chart restricts to an actual local homeomorphism
between the half-phase level and its real phase coordinate.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem isLocalHomeomorphOn_dysonHalfPhaseCoordinate_off_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ) :
    IsLocalHomeomorphOn (dysonHalfPhaseCoordinate x t (dysonGraphEdge t x u v) k)
      {w : dysonHalfPhaseLevel x t (dysonGraphEdge t x u v) k |
        (w:ℂ) ≠ stieltjesSpectralPoint u v} := by
  classical
  let E := dysonGraphEdge t x u v
  let L := dysonHalfPhaseLevel x t E k
  let θ := Real.pi*((k:ℝ)+1/2)
  let P := finiteDysonPhase t E x
  let f := dysonHalfPhaseCoordinate x t E k
  let H := fun q : ℝ => (q:ℂ)+(θ:ℂ)*I
  have hH : Continuous H := by dsimp only [H]; fun_prop
  apply IsLocalHomeomorphOn.mk
  intro w hw
  obtain ⟨G,hG,hwG,hSource,-,-,-,-⟩ := exists_finiteDysonPhase_localInverse x ht hv hMass w.prop.1 hw
  change (G : ℂ → ℂ)=P at hG
  let T := {q : ℝ | H q ∈ G.target}
  let S := {z : L | (z:ℂ) ∈ G.source}
  have hPhaseInv (q : ℝ) (hq : q ∈ T) : P (G.symm (H q))=H q := by
    rw [←hG]
    exact G.right_inv hq
  let inv : ℝ → L := fun q => if hq : q ∈ T then
    ⟨G.symm (H q),(hSource (G.map_target hq)).1,by
      change (P (G.symm (H q))).im=θ
      rw [hPhaseInv q hq]
      simp [H]⟩ else w
  have hInv (q : ℝ) (hq : q ∈ T) : (inv q:ℂ)=G.symm (H q) := by
    dsimp only [inv]
    rw [dif_pos hq]
  have hCoordinate (z : L) : H (f z)=G (z:ℂ) := by
    rw [hG]
    apply Complex.ext
    · simp [H,f,dysonHalfPhaseCoordinate,P]
    · simpa only [H,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero] using z.prop.2.symm
  have hMap (z : L) (hz : z ∈ S) : f z ∈ T := by
    change H (f z) ∈ G.target
    rw [hCoordinate]
    exact G.map_source hz
  let e : OpenPartialHomeomorph L ℝ := {
    toFun := f
    invFun := inv
    source := S
    target := T
    map_source' := hMap
    map_target' := by
      intro q hq
      change (inv q:ℂ) ∈ G.source
      rw [hInv q hq]
      exact G.map_target hq
    left_inv' := by
      intro z hz
      apply Subtype.ext
      rw [hInv (f z) (hMap z hz),hCoordinate,G.left_inv hz]
    right_inv' := by
      intro q hq
      change (P (inv q:ℂ)).re=q
      rw [hInv q hq,hPhaseInv q hq]
      simp [H]
    open_source := G.open_source.preimage continuous_subtype_val
    open_target := G.open_target.preimage hH
    continuousOn_toFun := (continuous_dysonHalfPhaseCoordinate x ht E k).continuousOn
    continuousOn_invFun := by
      apply continuousOn_iff_continuous_restrict.mpr
      have hComplex : Continuous (fun q : T => G.symm (H (q:ℝ))) :=
        G.continuousOn_invFun.comp_continuous (hH.comp continuous_subtype_val) (fun q => q.prop)
      have hInvC : Continuous (fun q : T => (inv (q:ℝ):ℂ)) :=
        hComplex.congr (fun q => (hInv q q.prop).symm)
      exact continuous_induced_rng.mpr hInvC }
  exact ⟨e,hwG,fun _ _ => rfl⟩

end
end AggarwalHuang
