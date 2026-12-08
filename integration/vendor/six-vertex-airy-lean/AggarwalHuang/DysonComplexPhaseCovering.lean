import AggarwalHuang.DysonComplexPhaseBand
import AggarwalHuang.DysonPhaseLocalInverse
import AggarwalHuang.ProperRealRestriction
import AggarwalHuang.ProperLocalHomeomorphCovering

/-!
# Complex phase coverings away from the saddle value

An open complex phase region in a half-integer phase band has a proper
phase map from its actual upper-half-plane preimage. Away from the sole
critical value the genuine inverse phase charts make this map a covering.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonUpperPhaseMap {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (w : {w : ℂ | 0 < w.im}) : ℂ := finiteDysonPhase t E x w

theorem continuous_dysonUpperPhaseMap {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) : Continuous (dysonUpperPhaseMap x t E) :=
  (continuousOn_finiteDysonPhase_upper x ht E).comp_continuous
    continuous_subtype_val (fun w => w.prop)

theorem isProperMap_dysonUpperPhaseMap_restrict_band {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ)
    (J : Set ℂ) (hBand : ∀ z ∈ J,|z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    IsProperMap (J.restrictPreimage (dysonUpperPhaseMap x t E)) := by
  let f := dysonUpperPhaseMap x t E
  let g := J.restrictPreimage f
  have hCont := continuous_dysonUpperPhaseMap x ht E
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hCont.restrictPreimage,?_⟩
  intro K hK
  let L := (Subtype.val : J → ℂ) '' K
  have hLC : IsCompact L := hK.image continuous_subtype_val
  obtain ⟨R,hR⟩ := hLC.isBounded.subset_closedBall (0:ℂ)
  let S := dysonComplexPhaseBandStrip x t E k (-R) R
  have hSC : IsCompact S := isCompact_dysonComplexPhaseBandStrip x ht E k (-R) R
  have hPC : ContinuousOn (finiteDysonPhase t E x) S :=
    (continuousOn_finiteDysonPhase_upper x ht E).mono (fun _ hw => hw.1)
  have hClosed : IsClosed (S ∩ (finiteDysonPhase t E x) ⁻¹' L) :=
    hPC.preimage_isClosed_of_isClosed hSC.isClosed hLC.isClosed
  have hCompact : IsCompact (S ∩ (finiteDysonPhase t E x) ⁻¹' L) :=
    hSC.of_isClosed_subset hClosed inter_subset_left
  let p : (f ⁻¹' J) → ℂ := fun w => w.val.val
  have hp : Topology.IsEmbedding p :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  apply hp.isCompact_iff.mpr
  have hEq : p '' (g ⁻¹' K)=S ∩ (finiteDysonPhase t E x) ⁻¹' L := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hLK : f z.val ∈ L := ⟨g z,hz,rfl⟩
      have hNorm : ‖f z.val‖ ≤ R := by
        have h := hR hLK
        simpa only [Metric.mem_closedBall,dist_zero_right] using h
      have hAbs : |(f z.val).re| ≤ R := (Complex.abs_re_le_norm _).trans hNorm
      exact ⟨⟨z.val.prop,hBand _ z.prop,(abs_le.mp hAbs).1,(abs_le.mp hAbs).2⟩,hLK⟩
    · rintro ⟨hw,hL⟩
      obtain ⟨z,hz,hEq⟩ := hL
      have hwJ : finiteDysonPhase t E x w ∈ J := hEq ▸ z.prop
      let w' : f ⁻¹' J := ⟨⟨w,hw.1⟩,hwJ⟩
      refine ⟨w',?_,rfl⟩
      have hValue : g w'=z := Subtype.ext hEq.symm
      change g w' ∈ K
      rwa [hValue]
  rw [hEq]
  exact hCompact

theorem isLocalHomeomorphOn_dysonUpperPhaseMap_off_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) :
    IsLocalHomeomorphOn (dysonUpperPhaseMap x t (dysonGraphEdge t x u v))
      {w : {w : ℂ | 0 < w.im} | (w:ℂ) ≠ stieltjesSpectralPoint u v} := by
  classical
  let E := dysonGraphEdge t x u v
  let H := {w : ℂ | 0 < w.im}
  let f := dysonUpperPhaseMap x t E
  apply IsLocalHomeomorphOn.mk
  intro w hw
  obtain ⟨G,hG,hwG,hSource,-,-,-,-⟩ := exists_finiteDysonPhase_localInverse x ht hv hMass w.prop hw
  let S := {z : H | (z:ℂ) ∈ G.source}
  let inv : ℂ → H := fun q => if hq : q ∈ G.target then
    ⟨G.symm q,(hSource (G.map_target hq)).1⟩ else w
  have hInv (q : ℂ) (hq : q ∈ G.target) : (inv q:ℂ)=G.symm q := by
    dsimp only [inv]
    rw [dif_pos hq]
  have hMap (z : H) (hz : z ∈ S) : f z ∈ G.target := by
    change finiteDysonPhase t E x z ∈ G.target
    rw [←hG]
    exact G.map_source hz
  let e : OpenPartialHomeomorph H ℂ := {
    toFun := f
    invFun := inv
    source := S
    target := G.target
    map_source' := hMap
    map_target' := by
      intro q hq
      change (inv q:ℂ) ∈ G.source
      rw [hInv q hq]
      exact G.map_target hq
    left_inv' := by
      intro z hz
      apply Subtype.ext
      rw [hInv (f z) (hMap z hz)]
      change G.symm (finiteDysonPhase t E x z)=z
      rw [←hG]
      exact G.left_inv hz
    right_inv' := by
      intro q hq
      change finiteDysonPhase t E x (inv q:ℂ)=q
      rw [hInv q hq,←hG]
      exact G.right_inv hq
    open_source := G.open_source.preimage continuous_subtype_val
    open_target := G.open_target
    continuousOn_toFun := (continuous_dysonUpperPhaseMap x ht E).continuousOn
    continuousOn_invFun := by
      apply continuousOn_iff_continuous_restrict.mpr
      have hComplex : Continuous (fun q : G.target => G.symm (q:ℂ)) :=
        G.continuousOn_invFun.comp_continuous continuous_subtype_val (fun q => q.prop)
      have hInvC : Continuous (fun q : G.target => (inv (q:ℂ):ℂ)) :=
        hComplex.congr (fun q => (hInv q q.prop).symm)
      exact continuous_induced_rng.mpr hInvC }
  exact ⟨e,hwG,fun _ _ => rfl⟩

theorem isCoveringMap_dysonUpperPhaseMap_restrict_band {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    {J : Set ℂ} (hJ : IsOpen J)
    (hBand : ∀ z ∈ J,|z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hAvoid : finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v) ∉ J) :
    IsCoveringMap (J.restrictPreimage (dysonUpperPhaseMap x t (dysonGraphEdge t x u v))) := by
  let E := dysonGraphEdge t x u v
  let f := dysonUpperPhaseMap x t E
  have hSub : f ⁻¹' J ⊆ {w : {w : ℂ | 0 < w.im} | (w:ℂ) ≠ stieltjesSpectralPoint u v} := by
    intro w hw he
    apply hAvoid
    change finiteDysonPhase t E x (w:ℂ) ∈ J at hw
    rwa [he] at hw
  have hLocal := isLocalHomeomorph_restrictPreimage_of_open
    (continuous_dysonUpperPhaseMap x ht E)
    (isLocalHomeomorphOn_dysonUpperPhaseMap_off_saddle x ht hv hMass) hJ hSub
  exact isCoveringMap_of_proper_localHomeomorph hLocal
    (isProperMap_dysonUpperPhaseMap_restrict_band x ht E k J hBand)

end
end AggarwalHuang
