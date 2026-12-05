module

public import HalfSpaceKPZ.Polymer.BrownianMelonEdgeDiameter
public import HalfSpaceKPZ.Polymer.BrownianMelonSweepRecordObstruction
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap

/-! # Native suffix paths in the original Airy edge chart -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Delete the first Brownian driver while retaining the original full
melon's deterministic edge chart. -/
@[expose] def standardAiryEdgeBrownianMelonDeletedPaths (d : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) :=
  let N : ℝ := (d:ℝ)+2
  brownianMelonRescaledPaths d N (2*N^(2/3:ℝ)) (N^(-(1/3):ℝ))
    (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ)) (fun j ↦ w (j+1))

@[expose] def deletionChart (p : ℝ × ℝ × ℝ × ℝ) (f : ℕ → C(ℝ,ℝ)) : ℕ → C(ℝ,ℝ) :=
  lineEnsembleAffineRescale f p.2.1 p.1 p.2.2.1 0 (fun _ ↦ p.2.2.2)

theorem continuous_deletionChart :
    Continuous (fun p : (ℝ × ℝ × ℝ × ℝ) × (ℕ → C(ℝ,ℝ)) ↦ deletionChart p.1 p.2) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((ℝ × ℝ × ℝ × ℝ) × (ℕ → C(ℝ,ℝ))) × ℝ ↦
    p.1.1.2.2.1*p.1.2 i (p.1.1.2.1+p.1.1.1*p.2)+0*p.2+p.1.1.2.2.2)
  have hClock : Continuous (fun p : ((ℝ × ℝ × ℝ × ℝ) × (ℕ → C(ℝ,ℝ))) × ℝ ↦
      p.1.1.2.1+p.1.1.1*p.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst) |>.fst.add
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul continuous_snd)
  have hPath : Continuous (fun p : ((ℝ × ℝ × ℝ × ℝ) × (ℕ → C(ℝ,ℝ))) × ℝ ↦ p.1.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have hEval := continuous_eval.comp (hPath.prodMk hClock)
  exact ((((continuous_fst.comp continuous_fst).snd.snd.fst).mul hEval).add
    (continuous_const.mul continuous_snd)).add ((continuous_fst.comp continuous_fst).snd.snd.snd)

end HalfSpaceKPZ.Polymer
