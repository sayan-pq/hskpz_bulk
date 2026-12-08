import AggarwalHuang.LowerHeightSourceExtension
import AggarwalHuang.PositiveHeightGraphGluing

/-!
# Exact phase images of canonical height paths

These are pointwise consequences of the genuine phase-coordinate
identities. No continuity or analytic premise on the phase is needed.
-/
namespace AggarwalHuang
open Set Filter Complex
open scoped Topology
noncomputable section

section Upper
variable (Φ : ℂ → ℂ) (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (s : ℂ)

theorem phase_positiveHeightCurvePath
    (hPhase : ∀ q : Ioi (0:ℝ),Φ (W q)=Φ s-(q.val:ℂ)) {y : ℝ} (hy : v < y) :
    Φ (positiveHeightCurvePath W hStrict hEnd hTop s y)=
      Φ s-(positiveHeightInverseParameter W hStrict hEnd hTop y:ℂ) := by
  rw [positiveHeightCurvePath_of_gt W hStrict hEnd hTop s hy,
    positiveHeightInverseParameter_of_gt W hStrict hEnd hTop hy]
  exact hPhase ((positiveHeightOrderIso W hStrict hEnd hTop).symm ⟨y,hy⟩)

@[simp] theorem positiveHeightCurvePath_saddle :
    positiveHeightCurvePath W hStrict hEnd hTop s v=s := by
  unfold positiveHeightCurvePath positiveHeightInverseParameter
  rw [dif_neg (lt_irrefl _),positiveCurveExtension_zero]

@[simp] theorem phase_positiveHeightCurvePath_saddle :
    Φ (positiveHeightCurvePath W hStrict hEnd hTop s v)=Φ s := by
  rw [positiveHeightCurvePath_saddle]
end Upper

section Lower
variable (Φ : ℂ → ℂ) (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (s : ℂ)

theorem phase_lowerHeightCurvePath
    (hPhase : ∀ q : Ioi (0:ℝ),Φ (W q)=Φ s-(q.val:ℂ))
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    Φ (lowerHeightCurvePath W hStrict hEnd hTop s y)=
      Φ s-(lowerHeightInverseParameter W hStrict hEnd hTop y:ℂ) := by
  rw [lowerHeightCurvePath_of_mem W hStrict hEnd hTop s hy,
    lowerHeightInverseParameter_of_mem W hStrict hEnd hTop hy]
  exact hPhase ((lowerHeightOrderIso W hStrict hEnd hTop).symm ⟨y,hy⟩)

theorem phase_lowerHeightSourceExtension (a : ℂ)
    (hPhase : ∀ q : Ioi (0:ℝ),Φ (W q)=Φ s-(q.val:ℂ))
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    Φ (lowerHeightSourceExtension W hStrict hEnd hTop s a y)=
      Φ s-(lowerHeightInverseParameter W hStrict hEnd hTop y:ℂ) := by
  rw [lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hy.1]
  exact phase_lowerHeightCurvePath Φ W hStrict hEnd hTop s hPhase hy

@[simp] theorem phase_lowerHeightSourceExtension_saddle (a : ℂ) (hv : 0 < v) :
    Φ (lowerHeightSourceExtension W hStrict hEnd hTop s a v)=Φ s := by
  rw [lowerHeightSourceExtension_saddle W hStrict hEnd hTop s a hv]
end Lower

/-- The image of a glued positive-height path is contained in the
horizontal descending phase ray, when its two genuine pieces are. -/
theorem positiveHeightGluedPath_phase_horizontalRay
    (Φ : ℂ → ℂ) (L H : ℝ → ℂ) (v : ℝ) (s : ℂ)
    (hLow : ∀ y ∈ Ioo (0:ℝ) v,∃ q : ℝ,0 ≤ q ∧ Φ (L y)=Φ s-(q:ℂ))
    (hHigh : ∀ y ∈ Ioi v,∃ q : ℝ,0 ≤ q ∧ Φ (H y)=Φ s-(q:ℂ))
    (hSaddle : Φ (L v)=Φ s) {y : ℝ} (hy : 0 < y) :
    ∃ q : ℝ,0 ≤ q ∧ Φ (positiveHeightGluedPath L H v y)=Φ s-(q:ℂ) := by
  rcases lt_trichotomy y v with h | rfl | h
  · obtain ⟨q,hq,hPhase⟩ := hLow y ⟨hy,h⟩
    exact ⟨q,hq,by simpa only [positiveHeightGluedPath,if_pos h.le] using hPhase⟩
  · exact ⟨0,le_rfl,by simpa only [positiveHeightGluedPath,le_refl,ite_true,
      Complex.ofReal_zero,sub_zero] using hSaddle⟩
  · obtain ⟨q,hq,hPhase⟩ := hHigh y h
    exact ⟨q,hq,by simpa only [positiveHeightGluedPath,if_neg (not_le.mpr h)] using hPhase⟩

theorem positiveHeightGluedPath_phase_im_re
    (Φ : ℂ → ℂ) (L H : ℝ → ℂ) (v : ℝ) (s : ℂ)
    (hLow : ∀ y ∈ Ioo (0:ℝ) v,∃ q : ℝ,0 ≤ q ∧ Φ (L y)=Φ s-(q:ℂ))
    (hHigh : ∀ y ∈ Ioi v,∃ q : ℝ,0 ≤ q ∧ Φ (H y)=Φ s-(q:ℂ))
    (hSaddle : Φ (L v)=Φ s) {y : ℝ} (hy : 0 < y) :
    (Φ (positiveHeightGluedPath L H v y)).im=(Φ s).im ∧
      (Φ (positiveHeightGluedPath L H v y)).re ≤ (Φ s).re := by
  obtain ⟨q,hq,hPhase⟩ := positiveHeightGluedPath_phase_horizontalRay Φ L H v s hLow hHigh hSaddle hy
  rw [hPhase]
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.sub_re,Complex.ofReal_re]
  exact ⟨trivial,sub_le_self _ hq⟩

/-- The canonical lower source extension and canonical upper height path
therefore have exactly the required common descending phase image. -/
theorem canonicalHeightGluedPath_phase_im_re
    (Φ : ℂ → ℂ) (s a : ℂ) {v : ℝ} (hv : 0 < v)
    (L H : C(Ioi (0:ℝ),ℂ))
    (hLStrict : StrictAnti (fun q => (L q).im))
    (hLEnd : Tendsto (fun q => (L q).im)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hLTop : Tendsto (fun q => (L q).im) atTop (𝓝 0))
    (hHStrict : StrictMono (fun q => (H q).im))
    (hHEnd : Tendsto (fun q => (H q).im)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hHTop : Tendsto (fun q => (H q).im) atTop atTop)
    (hLPhase : ∀ q : Ioi (0:ℝ),Φ (L q)=Φ s-(q.val:ℂ))
    (hHPhase : ∀ q : Ioi (0:ℝ),Φ (H q)=Φ s-(q.val:ℂ))
    {y : ℝ} (hy : 0 < y) :
    let P := positiveHeightGluedPath
      (lowerHeightSourceExtension L hLStrict hLEnd hLTop s a)
      (positiveHeightCurvePath H hHStrict hHEnd hHTop s) v
    (Φ (P y)).im=(Φ s).im ∧ (Φ (P y)).re ≤ (Φ s).re := by
  intro P
  apply positiveHeightGluedPath_phase_im_re Φ _ _ v s
  · intro z hz
    exact ⟨lowerHeightInverseParameter L hLStrict hLEnd hLTop z,
      (lowerHeightInverseParameter_pos L hLStrict hLEnd hLTop hz).le,
      phase_lowerHeightSourceExtension Φ L hLStrict hLEnd hLTop s a hLPhase hz⟩
  · intro z hz
    exact ⟨positiveHeightInverseParameter H hHStrict hHEnd hHTop z,
      (positiveHeightInverseParameter_pos H hHStrict hHEnd hHTop hz).le,
      phase_positiveHeightCurvePath Φ H hHStrict hHEnd hHTop s hHPhase hz⟩
  · exact phase_lowerHeightSourceExtension_saddle Φ L hLStrict hLEnd hLTop s a hv
  · exact hy

end
end AggarwalHuang
