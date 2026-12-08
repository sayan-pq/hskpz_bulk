import AggarwalHuang.SmallSupportDysonLeftEdge
import AggarwalHuang.DeformedDysonCountScaling
import SixVertexJams.DysonZeroBridgeDensity
import Mathlib.MeasureTheory.Group.Measure

/-!
# Exact reflection of the deformed Dyson transition

The negated and reversed source has the reflected transition law.
This follows directly from the normalized Karlin--McGregor density.
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

theorem continuous_reflectDysonSource (n : ℕ) : Continuous (reflectDysonSource (n:=n)) :=
  continuous_pi fun i => (continuous_apply i.rev).neg

theorem measurable_reflectDysonSource (n : ℕ) : Measurable (reflectDysonSource (n:=n)) :=
  (continuous_reflectDysonSource n).measurable

theorem measurePreserving_reflectDysonSource (n : ℕ) :
    MeasurePreserving (reflectDysonSource (n:=n))
      (volume : Measure (Fin n → ℝ)) volume := by
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
  have hP : MeasurePreserving P (volume : Measure (Fin n → ℝ)) volume :=
    volume_measurePreserving_piCongrLeft _ _
  have hPi (z : Fin n → ℝ) (i : Fin n) : P z i=z i.rev := by
    simpa only [P,Fin.revPerm_apply,Fin.rev_rev] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) Fin.revPerm z i.rev)
  convert (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).comp hP using 1
  funext z i
  simp only [Function.comp_apply,Pi.neg_apply,hPi,reflectDysonSource]

private theorem determinant_vandermonde_reflection_factor {n : ℕ} :
    ∃ S : ℝ, ∀ z : Fin n → ℝ,
      (vandermonde (reflectDysonSource z)).det=S*(vandermonde z).det := by
  let S : ℝ := (Equiv.Perm.sign (Fin.revPerm (n:=n)):ℝ)*(∏ j : Fin n,(-1:ℝ)^j.val)
  refine ⟨S,fun z => ?_⟩
  have hVec : reflectDysonSource z=fun i => (-1:ℝ)*z i.rev := by
    funext i
    simp only [reflectDysonSource,neg_one_mul]
  have hPerm : (vandermonde (fun i : Fin n => z i.rev)).det=
      (Equiv.Perm.sign (Fin.revPerm (n:=n)):ℝ)*(vandermonde z).det := by
    have hEq : vandermonde (fun i : Fin n => z i.rev) =
        (vandermonde z).submatrix Fin.revPerm id := by
      ext i j
      simp [vandermonde,Matrix.submatrix_apply]
    rw [hEq]
    exact Matrix.det_permute Fin.revPerm (vandermonde z)
  rw [hVec,determinant_vandermonde_scale,hPerm]
  dsimp only [S]
  ring

theorem det_heatMatrix_reflectDysonSource {n : ℕ} (t : ℝ) (x z : Fin n → ℝ) :
    (heatMatrix t (reflectDysonSource x) (reflectDysonSource z)).det=(heatMatrix t x z).det := by
  have hEq : heatMatrix t (reflectDysonSource x) (reflectDysonSource z)=
      (heatMatrix t x z).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [heatMatrix,reflectDysonSource,Matrix.submatrix_apply,Fin.revPerm_apply,heatDensity]
    congr 2
    ring
  rw [hEq,Matrix.det_submatrix_equiv_self]

theorem chamberHeatDensity_reflectDysonSource {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x z : Fin n → ℝ} (hx : StrictMono x) (hz : StrictMono z) :
    chamberHeatDensity t (reflectDysonSource x) (reflectDysonSource z)=chamberHeatDensity t x z := by
  obtain ⟨S,hS⟩ := determinant_vandermonde_reflection_factor (n:=n)
  have hxV : (vandermonde x).det≠0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hzV : (vandermonde z).det≠0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz.injective
  have hS0 : S≠0 := by
    intro hZero
    have hV := hS x
    rw [hZero,zero_mul] at hV
    exact (Matrix.det_vandermonde_ne_zero_iff.mpr
      (strictMono_reflectDysonSource hx).injective) hV
  unfold chamberHeatDensity
  rw [normalizedHeatKernel_eq_det_div ht.ne' (strictMono_reflectDysonSource hx)
      (strictMono_reflectDysonSource hz),normalizedHeatKernel_eq_det_div ht.ne' hx hz,
    det_heatMatrix_reflectDysonSource,hS x,hS z]
  field_simp

private theorem reflection_map_withDensity_comp {α : Type*} [MeasurableSpace α]
    {g : α → α} (hg : Measurable g) {w : α → ℝ≥0∞} (hw : Measurable w) (μ : Measure α) :
    (μ.withDensity (w ∘ g)).map g=(μ.map g).withDensity w := by
  ext1 S hS
  rw [Measure.map_apply hg hS,withDensity_apply _ (hg hS),withDensity_apply _ hS,
    Measure.restrict_map hg hS,lintegral_map hw hg]
  rfl

theorem dysonMotionMeasure_map_reflectDysonSource {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) :
    (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩).map reflectDysonSource=
      dysonMotionMeasure t ⟨reflectDysonSource x.val,(strictMono_reflectDysonSource x.property).monotone⟩ := by
  let μ := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  let w (z : Fin n → ℝ) := ENNReal.ofReal (chamberHeatDensity t (reflectDysonSource x.val) z)
  let w₀ (z : Fin n → ℝ) := ENNReal.ofReal (chamberHeatDensity t x.val z)
  have hPre : reflectDysonSource ⁻¹' (strictChamber n) = strictChamber n := by
    ext z
    change StrictMono (reflectDysonSource z) ↔ StrictMono z
    exact ⟨fun h => by simpa only [reflectDysonSource_reflect] using
      strictMono_reflectDysonSource h,strictMono_reflectDysonSource⟩
  have hμ : μ.map reflectDysonSource=μ := by
    have h := Measure.restrict_map (μ:=(volume : Measure (Fin n → ℝ)))
      (measurable_reflectDysonSource n) (isOpen_strictChamber n).measurableSet
    rw [hPre,(measurePreserving_reflectDysonSource n).map_eq] at h
    exact h.symm
  have hw : Measurable w := (measurable_chamberHeatDensity ht _).ennreal_ofReal
  have hW : w₀=ᵐ[μ] w ∘ reflectDysonSource := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure (Fin n → ℝ)))
      (isOpen_strictChamber n).measurableSet] with z hz
    simp only [Function.comp_apply,w,w₀,chamberHeatDensity_reflectDysonSource ht x.property
      (show StrictMono z from hz)]
  change (μ.withDensity w₀).map reflectDysonSource=μ.withDensity w
  rw [withDensity_congr_ae hW,
    reflection_map_withDensity_comp (measurable_reflectDysonSource n) hw μ,hμ]

end
end AggarwalHuang
