module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeMemory
public import HalfSpaceKPZ.Polymer.BrownianKarlinMcGregor

/-! # The zero-regulator branch of the rank-three tropical Brownian update -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Three starting offsets in ascending Brownian driver order. -/
@[expose] def tropicalRankThreeInactiveStart (x : TropicalRankThreeState) : Fin 3 → ℝ :=
  let d := min (x.middle 0-x.bottom) (x.upper 1-x.middle 1)
  ![0,d,d+(x.upper 0-x.middle 0)]

/-- Brownian paths in ascending order, supplied to the tropical sweep in
its descending order. -/
@[expose] def tropicalRankThreeBrownianDriver (w : Fin 3 → C(ℝ≥0,ℝ))
    (i : ℕ) : C(ℝ,ℝ) :=
  let j : Fin 3 := if i=0 then 2 else if i=1 then 1 else 0
  (w j).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩

/-- The affine map from the translated Brownian endpoint back to the
full tropical state on a branch where no new running maximum is set. -/
@[expose] def tropicalRankThreeInactiveEndpoint (x : TropicalRankThreeState)
    (y : Fin 3 → ℝ) : TropicalRankThreeState :=
  let z := tropicalRankThreeInactiveStart x
  ⟨![x.upper 0+y 2-z 2,x.upper 1+y 1-z 1,x.upper 2+y 0-z 0],
    ![x.middle 0+y 1-z 1,x.middle 1+y 0-z 0],x.bottom+y 0-z 0⟩

private theorem tropicalPitman_maximum_eq_of_le (g : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {old t : ℝ} (ht : 0 ≤ t) (h : ∀ u ∈ Icc 0 t, g (base+1) u-g base u ≤ old) :
    max old (pitmanRunningMaximum (g (base+1)-g base) 0 t) = old := by
  obtain ⟨u,hu,he⟩ := (exists_pitmanRunningMaximum_eq (g (base+1)-g base) ht).1
  rw [← he,sub_apply,max_eq_left (h u hu)]

private theorem tropicalRankThreeInactiveStart_adjacent (x : TropicalRankThreeState)
    (v : Fin 3 → ℝ) :
    Monotone (fun i ↦ tropicalRankThreeInactiveStart x i+v i) ↔
      v 0-v 1 ≤ min (x.middle 0-x.bottom) (x.upper 1-x.middle 1) ∧
      v 1-v 2 ≤ x.upper 0-x.middle 0 := by
  rw [Fin.monotone_iff_le_succ,Fin.forall_fin_two]
  change (0+v 0 ≤ min (x.middle 0-x.bottom) (x.upper 1-x.middle 1)+v 1 ∧
    min (x.middle 0-x.bottom) (x.upper 1-x.middle 1)+v 1 ≤
      min (x.middle 0-x.bottom) (x.upper 1-x.middle 1)+(x.upper 0-x.middle 0)+v 2) ↔ _
  constructor <;> rintro ⟨h₀,h₁⟩ <;> exact ⟨by linarith only [h₀],by linarith only [h₁]⟩

/-- Staying in the translated closed chamber keeps all three actual
regulators constant. The entire update is then affine in the endpoint. -/
theorem tropicalRankThreeUpdate_eq_inactiveEndpoint_of_monotone
    (x : TropicalRankThreeState) (w : Fin 3 → C(ℝ≥0,ℝ)) (T : ℝ≥0)
    (hw : ∀ t ≤ T, Monotone (fun i ↦ tropicalRankThreeInactiveStart x i+w i t)) :
    tropicalRankThreeUpdate x (tropicalRankThreeBrownianDriver w) T =
      tropicalRankThreeInactiveEndpoint x (fun i ↦ tropicalRankThreeInactiveStart x i+w i T) := by
  let g := tropicalRankThreeBrownianDriver w
  let a := x.bottom-x.middle 1
  let b := x.middle 0+x.middle 1-x.upper 1-x.upper 2
  let c := x.middle 1-x.upper 2
  let f₀ (i : ℕ) := g i + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x i)
  let f₁ := tropicalPitmanPairFromMaximum f₀ 1 a
  let f₂ := tropicalPitmanPairFromMaximum f₁ 0 b
  let f₃ := tropicalPitmanPairFromMaximum f₂ 1 c
  have htimes {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : t.toNNReal ≤ T := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact ht.2
  have h₀ (t : ℝ) : f₀ 0 t = w 2 t.toNNReal+(x.upper 0-b) := by
    change w 2 t.toNNReal+tropicalRankThreeInputHeight x 0 = _
    simp only [tropicalRankThreeInputHeight,ite_true,b]
    ring
  have h₁ (t : ℝ) : f₀ 1 t = w 1 t.toNNReal+(x.middle 0-a) := by
    change w 1 t.toNNReal+tropicalRankThreeInputHeight x 1 = _
    simp [tropicalRankThreeInputHeight,a]
    ring
  have h₂ (t : ℝ) : f₀ 2 t = w 0 t.toNNReal+x.bottom := rfl
  have hbound (v : ℝ) (hv : v ∈ Icc (0:ℝ) T) :=
    (tropicalRankThreeInactiveStart_adjacent x (fun i ↦ w i v.toNNReal)).mp (hw _ (htimes hv))
  have hA (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      max a (pitmanRunningMaximum (f₀ 2-f₀ 1) 0 t) = a := by
    apply tropicalPitman_maximum_eq_of_le f₀ 1 ht.1
    intro v hv
    rw [h₂,h₁]
    have hh := (hbound v ⟨hv.1,hv.2.trans ht.2⟩).1.trans (min_le_left _ _)
    linarith only [hh]
  have hf₁₀ (t : ℝ) : f₁ 0 t = w 2 t.toNNReal+(x.upper 0-b) := by
    change f₀ 0 t+0 = _
    rw [add_zero,h₀]
  have hf₁₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      f₁ 1 t = w 1 t.toNNReal+x.middle 0 := by
    change f₀ 1 t+max a (pitmanRunningMaximum (f₀ 2-f₀ 1) 0 t) = _
    rw [hA t ht,h₁]
    ring
  have hf₁₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      f₁ 2 t = w 0 t.toNNReal+x.middle 1 := by
    change f₀ 2 t+ -(max a (pitmanRunningMaximum (f₀ 2-f₀ 1) 0 t)) = _
    rw [hA t ht,h₂]
    dsimp [a]
    ring
  have hB (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      max b (pitmanRunningMaximum (f₁ 1-f₁ 0) 0 t) = b := by
    apply tropicalPitman_maximum_eq_of_le f₁ 0 ht.1
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) T := ⟨hv.1,hv.2.trans ht.2⟩
    rw [hf₁₁ v hv',hf₁₀]
    have hh := (hbound v hv').2
    linarith only [hh]
  have hf₂₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : f₂ 0 t = w 2 t.toNNReal+x.upper 0 := by
    change f₁ 0 t+max b (pitmanRunningMaximum (f₁ 1-f₁ 0) 0 t) = _
    rw [hB t ht,hf₁₀]
    ring
  have hf₂₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      f₂ 1 t = w 1 t.toNNReal+x.middle 0-b := by
    change f₁ 1 t+ -(max b (pitmanRunningMaximum (f₁ 1-f₁ 0) 0 t)) = _
    rw [hB t ht,hf₁₁ t ht,sub_eq_add_neg]
  have hf₂₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : f₂ 2 t = w 0 t.toNNReal+x.middle 1 := by
    change f₁ 2 t+0 = _
    rw [add_zero,hf₁₂ t ht]
  have hC (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      max c (pitmanRunningMaximum (f₂ 2-f₂ 1) 0 t) = c := by
    apply tropicalPitman_maximum_eq_of_le f₂ 1 ht.1
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) T := ⟨hv.1,hv.2.trans ht.2⟩
    rw [hf₂₂ v hv',hf₂₁ v hv']
    have hh := (hbound v hv').1.trans (min_le_right _ _)
    dsimp [b,c]
    linarith only [hh]
  have hf₃₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : f₃ 0 t = w 2 t.toNNReal+x.upper 0 := by
    change f₂ 0 t+0 = _
    rw [add_zero,hf₂₀ t ht]
  have hf₃₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : f₃ 1 t = w 1 t.toNNReal+x.upper 1 := by
    change f₂ 1 t+max c (pitmanRunningMaximum (f₂ 2-f₂ 1) 0 t) = _
    rw [hC t ht,hf₂₁ t ht]
    dsimp [b,c]
    ring
  have hf₃₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : f₃ 2 t = w 0 t.toNNReal+x.upper 2 := by
    change f₂ 2 t+ -(max c (pitmanRunningMaximum (f₂ 2-f₂ 1) 0 t)) = _
    rw [hC t ht,hf₂₂ t ht]
    dsimp [c]
    ring
  have hT : (T:ℝ) ∈ Icc (0:ℝ) T := ⟨T.2,le_rfl⟩
  change TropicalRankThreeState.mk ![f₃ 0 T,f₃ 1 T,f₃ 2 T] ![f₁ 1 T,f₁ 2 T] (f₀ 2 T) = _
  rw [hf₃₀ _ hT,hf₃₁ _ hT,hf₃₂ _ hT,hf₁₁ _ hT,hf₁₂ _ hT,h₂,Real.toNNReal_coe]
  unfold tropicalRankThreeInactiveEndpoint
  have hcancel (p q r : ℝ) : p+(q+r)-q = r+p := by ring
  simp only [hcancel]

end HalfSpaceKPZ.Polymer
