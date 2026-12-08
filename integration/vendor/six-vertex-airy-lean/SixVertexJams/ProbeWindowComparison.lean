import SixVertexJams.FiniteProbeWindow

/-!
# Comparing the finite lattice maximum with compact path maxima
-/

namespace SixVertexJams.Probe

open Set Spectral WindowLowerTail

noncomputable section

/-- The maximum of the difference of two continuous paths on a window. -/
def pathWindowMaximum (T : ℝ) (f w : ContinuousPath) : ℝ :=
  ⨆ t : Icc (-T) T, f t - w t

theorem exists_pathWindowMaximum (f w : ContinuousPath) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t ∈ Icc (-T) T, pathWindowMaximum T f w = f t - w t := by
  let I := Icc (-T) T
  have hI : I.Nonempty := ⟨0, by constructor <;> linarith⟩
  letI : Nonempty I := hI.to_subtype
  let F (t : ℝ) := f t - w t
  have hF : Continuous F := f.continuous.sub w.continuous
  obtain ⟨t, ht, hMax⟩ := isCompact_Icc.exists_isMaxOn hI hF.continuousOn
  refine ⟨t, ht, le_antisymm (ciSup_le fun x : I => hMax x.prop) ?_⟩
  have hFI : Continuous (fun x : I => F x) := hF.comp continuous_subtype_val
  exact le_ciSup (isCompact_range hFI).bddAbove (⟨t, ht⟩ : I)

theorem le_pathWindowMaximum (f w : ContinuousPath) {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    f t - w t ≤ pathWindowMaximum T f w := by
  let F (t : ℝ) := f t - w t
  have hF : Continuous F := f.continuous.sub w.continuous
  have hFI : Continuous (fun x : Icc (-T) T => F x) := hF.comp continuous_subtype_val
  exact le_ciSup (isCompact_range hFI).bddAbove (⟨t, ht⟩ : Icc (-T) T)

open Classical in
/-- The integer cuts in the closed rescaled window. -/
def probeWindowCuts (n : ℕ) (H center T : ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => |probeGridTime H center j.val| ≤ T

open Classical in
theorem mem_probeWindowCuts {n : ℕ} {H center T : ℝ} {j : Fin (n + 1)} :
    j ∈ probeWindowCuts n H center T ↔ |probeGridTime H center j.val| ≤ T := by
  simp [probeWindowCuts]

def probeGridMaximum {n : ℕ} (H center : ℝ) (f w : ContinuousPath)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (fun j => f (probeGridTime H center j.val) - w (probeGridTime H center j.val))

theorem probeGridMaximum_le_pathWindowMaximum {n : ℕ} {H center T : ℝ}
    (f w : ContinuousPath) (hS : (probeWindowCuts n H center T).Nonempty) :
    probeGridMaximum H center f w _ hS ≤ pathWindowMaximum T f w :=
  Finset.sup'_le _ _ fun _ hj => le_pathWindowMaximum f w (abs_le.mp (mem_probeWindowCuts.mp hj))

private theorem probeGridTime_bracket {H center U T t : ℝ} (hH : 0 < H)
    (hMesh : U + H⁻¹ ≤ T) (ht : |t| ≤ U)
    (hr : 0 ≤ center + H * t) :
    let j := ⌊center + H * t⌋₊
    |probeGridTime H center j| ≤ T ∧ |probeGridTime H center (j + 1)| ≤ T := by
  intro j
  have hL : (j : ℝ) ≤ center + H * t := Nat.floor_le hr
  have hR : center + H * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hU : H⁻¹ * H = 1 := by field_simp
  have ht' := abs_le.mp ht
  unfold probeGridTime
  push_cast
  constructor <;> rw [abs_le] <;> constructor
  · apply (le_div_iff₀ hH).mpr
    have h := mul_le_mul_of_nonneg_right hMesh hH.le
    have h' := mul_le_mul_of_nonneg_left ht'.1 hH.le
    nlinarith only [h, h', hR, hU]
  · apply (div_le_iff₀ hH).mpr
    have h := mul_le_mul_of_nonneg_right hMesh hH.le
    have h' := mul_le_mul_of_nonneg_left ht'.2 hH.le
    nlinarith only [h, h', hL, hU, hH]
  · apply (le_div_iff₀ hH).mpr
    have h := mul_le_mul_of_nonneg_right hMesh hH.le
    have h' := mul_le_mul_of_nonneg_left ht'.1 hH.le
    nlinarith only [h, h', hR, hU, hH]
  · apply (div_le_iff₀ hH).mpr
    have h := mul_le_mul_of_nonneg_right hMesh hH.le
    have h' := mul_le_mul_of_nonneg_left ht'.2 hH.le
    nlinarith only [h, h', hL, hU]

/-- For the finite probe, a smaller compact window lies below the lattice
maximum once both bracketing cuts belong to the prescribed larger window. -/
theorem pathWindowMaximum_le_probeGridMaximum (P : Parameters) {n : ℕ}
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) (u Q center : ℝ)
    (a : Fin (n + 1)) {H U T : ℝ} (hH : 0 < H) (hU : 0 ≤ U)
    (hMesh : U + H⁻¹ ≤ T) (hLeft : 0 ≤ center - H * U) (hRight : center + H * U < n)
    (hS : (probeWindowCuts n H center T).Nonempty) :
    let f := probeHeightPath P σ u Q H center
    let w := anchoredProbePath P.weights u Q H center a x
    pathWindowMaximum U f w ≤ probeGridMaximum H center f w _ hS := by
  intro f w
  obtain ⟨t, ht, hMax⟩ := exists_pathWindowMaximum f w hU
  rw [hMax]
  have htL := mul_le_mul_of_nonneg_left ht.1 hH.le
  have htR := mul_le_mul_of_nonneg_left ht.2 hH.le
  let p := center + H * t
  let j := ⌊p⌋₊
  let θ := p - (j : ℝ)
  have hp₀ : 0 ≤ p := by dsimp [p]; linarith only [hLeft, htL]
  have hpn : p < n := by dsimp [p]; linarith only [hRight, htR]
  have hj : j < n := by exact_mod_cast (Nat.floor_le hp₀).trans_lt hpn
  have hj₀ : j < n + 1 := hj.trans (Nat.lt_succ_self n)
  have hj₁ : j + 1 < n + 1 := Nat.succ_lt_succ hj
  have hθ : θ ∈ Icc 0 1 := bracket_weight hp₀
  have hTimes := probeGridTime_bracket hH hMesh (abs_le.mpr ht) hp₀
  let i₀ : Fin (n + 1) := ⟨j, hj₀⟩
  let i₁ : Fin (n + 1) := ⟨j + 1, hj₁⟩
  have h₀ : i₀ ∈ probeWindowCuts n H center T := mem_probeWindowCuts.mpr hTimes.1
  have h₁ : i₁ ∈ probeWindowCuts n H center T := mem_probeWindowCuts.mpr hTimes.2
  let M := probeGridMaximum H center f w (probeWindowCuts n H center T) hS
  let d (i : Fin (n + 1)) := f (probeGridTime H center i.val) - w (probeGridTime H center i.val)
  have hM₀ : f (probeGridTime H center j) - w (probeGridTime H center j) ≤ M :=
    Finset.le_sup' d h₀
  have hM₁ : f (probeGridTime H center (j + 1)) - w (probeGridTime H center (j + 1)) ≤ M :=
    Finset.le_sup' d h₁
  have he : ((j : ℝ) + θ - center) / H = t := by
    dsimp only [θ, p]
    field_simp
    ring
  have hf := probeHeightPath_between P σ u Q hH.ne' center j hθ
  have hw := anchoredProbePath_between P.weights u Q hH.ne' center a x j hθ
  rw [he] at hf hw
  change f t = _ at hf
  change w t = _ at hw
  change f t - w t ≤ M
  rw [hf, hw]
  have hc₀ := mul_le_mul_of_nonneg_left hM₀ (sub_nonneg.mpr hθ.2)
  have hc₁ := mul_le_mul_of_nonneg_left hM₁ hθ.1
  nlinarith only [hc₀, hc₁]

end

end SixVertexJams.Probe
