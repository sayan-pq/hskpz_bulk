import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Compact path sets from anchored local Hölder bounds
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

def localHolderConstraints (B α : ℝ) (C : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  |f 0| ≤ B ∧ ∀ r : ℕ, ∀ s ∈ Icc (-(r:ℝ)) r, ∀ t ∈ Icc (-(r:ℝ)) r,
    |f t-f s| ≤ C r*|t-s|^α

theorem isCompact_localHolderConstraints (B : ℝ) {α : ℝ} (hα : 0 < α) (C : ℕ → ℝ) :
    IsCompact {f : C(ℝ,ℝ) | localHolderConstraints B α C f} := by
  let D : Set (ℝ → ℝ) := {f | localHolderConstraints B α C f}
  let K : Set C(ℝ,ℝ) := {f | localHolderConstraints B α C f}
  have hE : Equicontinuous (fun f : D => (f.val : ℝ → ℝ)) := by
    intro s
    refine Metric.equicontinuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨r,hr⟩ := exists_nat_gt (|s|+1)
    have hs : s ∈ Icc (-(r:ℝ)) r := abs_le.mp (by linarith only [hr])
    have hSmall : ContinuousAt (fun x : ℝ => C r*x^α) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const hα.le)).continuousAt
    obtain ⟨d,hd,hD⟩ := Metric.continuousAt_iff.mp hSmall ε hε
    refine ⟨min d 1,lt_min hd zero_lt_one,fun t hst f => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hst' := hst.trans_le (min_le_left d 1)
    have ht : t ∈ Icc (-(r:ℝ)) r := abs_le.mp (by
      have hT := abs_sub_le t s 0
      simp only [sub_zero] at hT
      linarith only [hT,hr,hst.trans_le (min_le_right d 1)])
    have hPow := hD (x := |t-s|) (by simpa [Real.dist_eq] using hst')
    have hPow' : C r*|t-s|^α < ε := by
      simp only [Real.dist_eq,Real.zero_rpow hα.ne',mul_zero,sub_zero] at hPow
      exact (le_abs_self _).trans_lt hPow
    rw [abs_sub_comm]
    exact ((f.property.2 r s hs t ht).trans_lt hPow')
  have hClosed : IsClosed D := by
    have hD : D = {f : ℝ → ℝ | |f 0| ≤ B} ∩
        ⋂ r : ℕ, ⋂ s, ⋂ (_ : s ∈ Icc (-(r:ℝ)) r), ⋂ t, ⋂ (_ : t ∈ Icc (-(r:ℝ)) r),
        {f : ℝ → ℝ | |f t-f s| ≤ C r*|t-s|^α} := by
      ext f
      simp only [D,localHolderConstraints,mem_setOf_eq,mem_inter_iff,mem_iInter]
    rw [hD]
    exact (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le
          (continuous_abs.comp ((continuous_apply t).sub (continuous_apply s))) continuous_const)
  choose r hr using (fun x : ℝ => exists_nat_gt |x|)
  let H (x : ℝ) := B+C (r x)*|x|^α
  let Box : Set (ℝ → ℝ) := {f | ∀ x, f x ∈ Icc (-H x) (H x)}
  have hBox : IsCompact Box := isCompact_pi_infinite fun _ => isCompact_Icc
  have hSub : D ⊆ Box := by
    intro f hf x
    have hx : x ∈ Icc (-(r x:ℝ)) (r x) := abs_le.mp (hr x).le
    have h₀ : (0:ℝ) ∈ Icc (-(r x:ℝ)) (r x) :=
      ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩
    have he := hf.2 (r x) 0 h₀ x hx
    have h := abs_sub_le (f x) (f 0) 0
    simp only [sub_zero] at he h
    exact abs_le.mp (show |f x| ≤ H x from by dsimp only [H]; linarith only [he,hf.1,h])
  have hD : IsCompact D := hBox.of_isClosed_subset hClosed hSub
  have hImage : ContinuousMap.toFun '' K = D := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f,hE.continuous ⟨f,hf⟩⟩,hf,rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous K
  · rw [hImage]
    exact hD
  · let I (f : K) : D := ⟨f.val,f.property⟩
    exact hE.comp I

end

end AggarwalHuang
