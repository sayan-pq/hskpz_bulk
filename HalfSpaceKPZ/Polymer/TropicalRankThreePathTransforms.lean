module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeMemory

/-! # Exact time change and diffusive affine scaling of the rank-three sweep -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

private theorem pitmanRunningMaximum_clamp (f : C(ℝ,ℝ)) (a t : ℝ) :
    pitmanRunningMaximum f a t = pitmanRunningMaximum f a (max a t) := by
  simp only [pitmanRunningMaximum,max_eq_right (le_max_left a t)]

/-- A continuous nondecreasing time change transports the running
maximum on the whole interval, including flat portions of the clock. -/
theorem pitmanRunningMaximum_comp (f φ : C(ℝ,ℝ)) (hφ : Monotone φ) (a t : ℝ) :
    pitmanRunningMaximum (f.comp φ) a t = pitmanRunningMaximum f (φ a) (φ t) := by
  set T := max a t with hT
  have ha : a≤T := le_max_left _ _
  have hImg := φ.continuous.continuousOn.image_Icc_of_monotoneOn ha (hφ.monotoneOn (Icc a T))
  have hClock : φ T = max (φ a) (φ t) := by rw [hT,hφ.map_max]
  rw [pitmanRunningMaximum_clamp (f.comp φ) a t,← hT,
    pitmanRunningMaximum_clamp f (φ a) (φ t),← hClock,
    pitmanRunningMaximum_eq_sSup _ ha,pitmanRunningMaximum_eq_sSup _ (hφ ha),← hImg,image_image]
  rfl

/-- Nonnegative scaling commutes with the clamped running maximum. -/
theorem pitmanRunningMaximum_smul (f : C(ℝ,ℝ)) {c : ℝ} (hc : 0≤c) (a t : ℝ) :
    pitmanRunningMaximum (c • f) a t = c * pitmanRunningMaximum f a t := by
  set T := max a t with hT
  have ha : a≤T := le_max_left _ _
  rw [pitmanRunningMaximum_clamp (c • f) a t,← hT,pitmanRunningMaximum_clamp f a t,← hT]
  obtain ⟨⟨u,hu,hU⟩,hUM⟩ := exists_pitmanRunningMaximum_eq f ha
  obtain ⟨⟨v,hv,hV⟩,hVM⟩ := exists_pitmanRunningMaximum_eq (c • f) ha
  rw [← hU,← hV]
  change c*f v = c*f u
  apply le_antisymm
  · exact mul_le_mul_of_nonneg_left ((hUM v hv).trans_eq hU.symm) hc
  · have h := (hVM u hu).trans_eq hV.symm
    exact h

private theorem tropicalPitmanPairFromMaximum_comp (f : ℕ → C(ℝ,ℝ)) (i : ℕ) (old : ℝ)
    (φ : C(ℝ,ℝ)) (hφ : Monotone φ) (h0 : φ 0=0) :
    tropicalPitmanPairFromMaximum (fun j ↦ (f j).comp φ) i old =
      fun j ↦ (tropicalPitmanPairFromMaximum f i old j).comp φ := by
  have hgap : (f (i+1)).comp φ-(f i).comp φ = (f (i+1)-f i).comp φ := by
    ext v
    rfl
  funext j
  ext v
  simp only [tropicalPitmanPairFromMaximum,ContinuousMap.coe_mk,ContinuousMap.comp_apply,hgap,
    pitmanRunningMaximum_comp _ _ hφ,h0]

private theorem tropicalPitmanPairFromMaximum_affine (f : ℕ → C(ℝ,ℝ)) (i : ℕ) (old : ℝ)
    {c : ℝ} (hc : 0≤c) (h : C(ℝ,ℝ)) :
    tropicalPitmanPairFromMaximum (fun j ↦ c • f j+h) i (c*old) =
      fun j ↦ c • tropicalPitmanPairFromMaximum f i old j + h := by
  have hgap : (c • f (i+1)+h)-(c • f i+h) = c • (f (i+1)-f i) := by
    ext v
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  funext j
  ext v
  simp only [tropicalPitmanPairFromMaximum,ContinuousMap.coe_mk,add_apply,smul_apply,smul_eq_mul,hgap,
    pitmanRunningMaximum_smul _ hc,← mul_max_of_nonneg _ _ hc]
  split_ifs <;> ring

/-- Finite-start rank-three update commutes with a nondecreasing
continuous clock that fixes the initial time. -/
theorem tropicalRankThreeUpdate_comp (x : TropicalRankThreeState) (g : ℕ → C(ℝ,ℝ))
    (φ : C(ℝ,ℝ)) (hφ : Monotone φ) (h0 : φ 0=0) (t : ℝ) :
    tropicalRankThreeUpdate x (fun j ↦ (g j).comp φ) t = tropicalRankThreeUpdate x g (φ t) := by
  have hInput : (fun j ↦ (g j).comp φ + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)) =
      fun j ↦ (g j + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)).comp φ := by
    funext j
    ext v
    rfl
  simp only [tropicalRankThreeUpdate,hInput,tropicalPitmanPairFromMaximum_comp _ _ _ φ hφ h0,
    ContinuousMap.comp_apply,add_apply,ContinuousMap.const_apply]

/-- Apply the same affine map to each row of the state. -/
@[expose] def tropicalRankThreeAffineState (c d : ℝ) (x : TropicalRankThreeState) : TropicalRankThreeState :=
  ⟨fun j ↦ c*x.upper j+d,fun j ↦ c*x.middle j+d,c*x.bottom+d⟩

private theorem tropicalRankThreeInputHeight_affine (x : TropicalRankThreeState) (c d : ℝ) (j : ℕ) :
    tropicalRankThreeInputHeight (tropicalRankThreeAffineState c d x) j =
      c*tropicalRankThreeInputHeight x j+d := by
  simp only [tropicalRankThreeInputHeight,tropicalRankThreeAffineState]
  split_ifs <;> ring

private theorem tropicalRankThreeMaxima_affine (x : TropicalRankThreeState) (c d : ℝ) :
    tropicalRankThreeMaxima (tropicalRankThreeAffineState c d x) =
      (c*(tropicalRankThreeMaxima x).1,c*(tropicalRankThreeMaxima x).2.1,c*(tropicalRankThreeMaxima x).2.2) := by
  simp only [tropicalRankThreeMaxima,tropicalRankThreeAffineState]
  congr 2 <;> ring

/-- Finite-start rank-three update commutes with nonnegative spatial
scaling and a common additive path on all drivers. -/
theorem tropicalRankThreeUpdate_affine (x : TropicalRankThreeState) (g : ℕ → C(ℝ,ℝ))
    {c : ℝ} (hc : 0≤c) (d : ℝ) (h : C(ℝ,ℝ)) (t : ℝ) :
    tropicalRankThreeUpdate (tropicalRankThreeAffineState c d x) (fun j ↦ c • g j+h) t =
      tropicalRankThreeAffineState c (d+h t) (tropicalRankThreeUpdate x g t) := by
  let q := h + ContinuousMap.const ℝ d
  have hInput : (fun j ↦ c • g j+h +
      ContinuousMap.const ℝ (tropicalRankThreeInputHeight (tropicalRankThreeAffineState c d x) j)) =
      fun j ↦ c • (g j+ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)) + q := by
    funext j
    ext v
    simp only [q,add_apply,smul_apply,smul_eq_mul,ContinuousMap.const_apply,tropicalRankThreeInputHeight_affine]
    ring
  unfold tropicalRankThreeUpdate
  have hBottom : c • g 2+h+ContinuousMap.const ℝ
      (tropicalRankThreeInputHeight (tropicalRankThreeAffineState c d x) 2) =
      c • (g 2+ContinuousMap.const ℝ (tropicalRankThreeInputHeight x 2))+q := congrFun hInput 2
  simp only [hInput,hBottom,tropicalRankThreeMaxima_affine,tropicalPitmanPairFromMaximum_affine _ _ _ hc q]
  let f₀ := fun j ↦ g j + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x j)
  let f₁ := tropicalPitmanPairFromMaximum f₀ 1 (tropicalRankThreeMaxima x).1
  let f₂ := tropicalPitmanPairFromMaximum f₁ 0 (tropicalRankThreeMaxima x).2.1
  let f₃ := tropicalPitmanPairFromMaximum f₂ 1 (tropicalRankThreeMaxima x).2.2
  change TropicalRankThreeState.mk ![(c • f₃ 0+q) t,(c • f₃ 1+q) t,(c • f₃ 2+q) t]
    ![(c • f₁ 1+q) t,(c • f₁ 2+q) t] ((c • f₀ 2+q) t) =
    tropicalRankThreeAffineState c (d+h t) ⟨![f₃ 0 t,f₃ 1 t,f₃ 2 t],![f₁ 1 t,f₁ 2 t],f₀ 2 t⟩
  have hEval (f : C(ℝ,ℝ)) : (c • f+q) t = c*f t+(d+h t) := by
    simp only [q,add_apply,smul_apply,smul_eq_mul,ContinuousMap.const_apply]
    ring
  simp only [hEval,tropicalRankThreeAffineState]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

end HalfSpaceKPZ.Polymer
