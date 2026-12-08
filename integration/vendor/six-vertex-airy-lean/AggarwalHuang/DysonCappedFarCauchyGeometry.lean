import AggarwalHuang.DysonCappedFarKernelMass
import AggarwalHuang.DysonRadialDistinctAscentCauchy

/-! # The actual radial and affine-cap pieces of a selected far arc -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

def dysonClosedFarCapInterval (T : ℝ) (left : Bool) : Set ℝ :=
  if left then Icc (-T-1) (-T) else Icc T (T+1)

def dysonClosedCappedFarInterval (r T : ℝ) (left : Bool) : Set ℝ :=
  if left then Icc (-T-1) (-r) else Icc r (T+1)

def dysonFarVerticalCapPath (S : ℝ → ℂ) (T : ℝ) (left : Bool) : ℝ → ℂ :=
  if left then fun p => verticalLinePoint (S (-T)).re
    (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) p)
  else fun p => verticalLinePoint (S T).re
    (affineIntervalParameter (S T).im 0 T (T+1) p)

theorem dysonClosedCappedFarInterval_eq_union {r T : ℝ} (hrT : r ≤ T) (left : Bool) :
    dysonClosedCappedFarInterval r T left=
      dysonClosedFarCapInterval T left ∪ dysonClosedRadialArmInterval r T left := by
  cases left
  · exact (by
      change Icc r (T+1)=Icc T (T+1) ∪ Icc r T
      rw [union_comm,Icc_union_Icc_eq_Icc hrT (by linarith)])
  · exact (by
      change Icc (-T-1) (-r)=Icc (-T-1) (-T) ∪ Icc (-T) (-r)
      rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)])

theorem continuous_dysonFarVerticalCapPath (S : ℝ → ℂ) (T : ℝ) (left : Bool) :
    Continuous (dysonFarVerticalCapPath S T left) := by
  cases left <;> simp only [dysonFarVerticalCapPath,Bool.false_eq_true,↓reduceIte] <;>
    unfold verticalLinePoint affineIntervalParameter <;> fun_prop

theorem dysonFarVerticalCapPath_re (S : ℝ → ℂ) (T : ℝ) (left : Bool) (p : ℝ) :
    (dysonFarVerticalCapPath S T left p).re=(S (if left then -T else T)).re := by
  cases left <;> simp only [dysonFarVerticalCapPath,Bool.false_eq_true,↓reduceIte,verticalLinePoint_re]

theorem injective_dysonFarVerticalCapPath (S : ℝ → ℂ) (hUpper : ∀ p,0 < (S p).im)
    (T : ℝ) (left : Bool) : Function.Injective (dysonFarVerticalCapPath S T left) := by
  intro p q he
  have h := congrArg Complex.im he
  cases left
  · simp only [dysonFarVerticalCapPath,Bool.false_eq_true,↓reduceIte,verticalLinePoint_im] at h
    exact injective_affineIntervalParameter (hUpper T).ne' (by linarith : T ≠ T+1) h
  · simp only [dysonFarVerticalCapPath,↓reduceIte,verticalLinePoint_im] at h
    exact injective_affineIntervalParameter (hUpper (-T)).ne (by linarith : -T-1 ≠ -T) h

theorem DysonRealCappedFarArcPair.selectArc_radial_path
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool) :
    ∀ p ∈ dysonClosedRadialArmInterval r T left,(C.selectArc left).path p=S p := by
  cases left
  · exact C.right_radial
  · exact C.left_radial

theorem DysonRealCappedFarArcPair.selectArc_cap_path
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool) :
    ∀ p ∈ dysonClosedFarCapInterval T left,
      (C.selectArc left).path p=dysonFarVerticalCapPath S T left p := by
  cases left
  · exact C.right_cap
  · exact C.left_cap

theorem DysonRealCappedFarArcPair.selectArc_weak_upper
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool) :
    ∀ p ∈ dysonClosedCappedFarInterval r T left,0 ≤ ((C.selectArc left).path p).im := by
  cases left
  · exact fun p hp => (C.right_data p hp).1
  · exact fun p hp => (C.left_data p hp).1

theorem DysonRealCappedFarArcPair.continuousOn_selectArc_path
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left : Bool) :
    ContinuousOn (C.selectArc left).path (dysonClosedCappedFarInterval r T left) := by
  cases left
  · exact C.rightArc.continuousOn_path
  · exact C.leftArc.continuousOn_path

theorem ae_affine_cap_avoids_radial_image_of_countable_projection
    (S₁ S₂ : ℝ → ℂ) (hUpper₁ : ∀ p,0 < (S₁ p).im) (T : ℝ) (left : Bool)
    (J : Set ℝ)
    (hCount : ({q ∈ J | (S₂ q).re=(S₁ (if left then -T else T)).re} : Set ℝ).Countable) :
    ∀ᵐ p ∂volume.restrict (dysonClosedFarCapInterval T left),
      ∀ q ∈ J,dysonFarVerticalCapPath S₁ T left p ≠ S₂ q := by
  have hBad := (hCount.image S₂).preimage (injective_dysonFarVerticalCapPath S₁ hUpper₁ T left)
  filter_upwards [hBad.ae_notMem (volume.restrict (dysonClosedFarCapInterval T left))] with p hp
  intro q hq he
  apply hp
  refine ⟨q,⟨hq,?_⟩,he.symm⟩
  rw [←he,dysonFarVerticalCapPath_re]

end
end AggarwalHuang
