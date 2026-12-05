module

public import HalfSpaceKPZ.Polymer.TropicalAscendingSweepTerminalMarks

/-! # Recover the incoming row of paths using its terminal marks -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The future minimum of a continuous path up to a fixed terminal time. -/
@[expose] def pitmanFutureMinimum (d : C(ℝ,ℝ)) (T : ℝ) : C(ℝ,ℝ) :=
  let e : C(ℝ,ℝ) := ⟨fun u ↦ -d (-u),(d.continuous.comp continuous_neg).neg⟩
  ⟨fun s ↦ -pitmanRunningMaximum e (-T) (-s),
    ((continuous_pitmanRunningMaximum e (-T)).comp continuous_neg).neg⟩

theorem pitmanFutureMinimum_eq_sInf (d : C(ℝ,ℝ)) {s T : ℝ} (hsT : s ≤ T) :
    pitmanFutureMinimum d T s = sInf (d '' Icc s T) := by
  let e : C(ℝ,ℝ) := ⟨fun u ↦ -d (-u),(d.continuous.comp continuous_neg).neg⟩
  obtain ⟨⟨v,hv,he⟩,hBound⟩ := exists_pitmanRunningMaximum_eq e (neg_le_neg hsT)
  change -pitmanRunningMaximum e (-T) (-s) = _
  rw [← he]
  change -(-d (-v)) = _
  rw [neg_neg]
  have hV : -v ∈ Icc s T := ⟨by linarith only [hv.2],by linarith only [hv.1]⟩
  apply le_antisymm _ (csInf_le (isCompact_Icc.image d.continuous).bddBelow ⟨-v,hV,rfl⟩)
  apply le_csInf ((nonempty_Icc.mpr hsT).image _)
  rintro _ ⟨w,hw,rfl⟩
  have hh := hBound (-w) ⟨neg_le_neg hw.2,neg_le_neg hw.1⟩
  rw [← he] at hh
  change -d (-(-w)) ≤ -d (-v) at hh
  simpa only [neg_neg,neg_le_neg_iff] using hh

/-- Reverse a pair with a given terminal mark. -/
@[expose] def lineEnsembleTropicalPitmanPairRecover (g : ℕ → C(ℝ,ℝ)) (j : ℕ) (T m : ℝ)
    (i : ℕ) : C(ℝ,ℝ) :=
  let R := pitmanFutureMinimum (g j-g (j+1)) T
  let M : C(ℝ,ℝ) := ⟨fun u ↦ min m (R u),continuous_const.min R.continuous⟩
  if i = j then g i-M else if i = j+1 then g i+M else g i

/-- Reverse the ascending sweep from its output, largest pair first. -/
@[expose] def tropicalAscendingSweepRecover (T : ℝ) (M : ℕ → ℝ) :
    ℕ → (ℕ → C(ℝ,ℝ)) → (ℕ → C(ℝ,ℝ))
  | 0, g => g
  | n+1, g => tropicalAscendingSweepRecover T M n
      (lineEnsembleTropicalPitmanPairRecover g n T (M n))

end HalfSpaceKPZ.Polymer
