module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankWeightedPathTransport

/-! # Full weighted Brownian transport under finite-start geometric insertion -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)

private def readEndpoint {n : ℕ} (T : ℝ≥0)
    (q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ)) : OYGiventalRows n :=
  (fun i ↦ q.1 i T,q.2)

private theorem measurable_readEndpoint {n : ℕ} (T : ℝ≥0) :
    Measurable (readEndpoint (n := n) T) := by
  have m (i : Fin (n+2)) : Measurable (fun q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ) ↦ q.1 i T) :=
    (ContinuousMap.measurable_eval (T:ℝ)).comp ((measurable_pi_apply i).comp measurable_fst)
  exact (Measurable.of_eval m).prodMk measurable_snd

private theorem oyBrownianStartedPath_scaled_terminal (T : ℝ≥0) (a : ℝ) (p : Driver) :
    oyBrownianStartedPath a p T = brownianScaledTranslated a 1 p T := by
  change a+p (T:ℝ).toNNReal = a+1*p T
  rw [Real.toNNReal_coe,one_mul]

/-- The full initial branching factor and lower path killing weight
become the terminal branching factor and upper path killing weight. -/
theorem lintegral_oyGiventalRank_weighted {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (x : Fin (n+2) → ℝ)
    (f : OYGiventalRows n → ℝ≥0∞) (mf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw)
    let Y (z : Fin (n+1) → ℝ) (p : Fin (n+2) → C(ℝ≥0,ℝ)) (i : Fin (n+1)) :=
      oyBrownianStartedPath (z i) (p i.succ)
    let W (z : Fin (n+1) → ℝ) (p : Fin (n+2) → C(ℝ≥0,ℝ)) (i : Fin (n+1)) :=
      brownianScaledTranslated (z i) 1 (p i.succ)
    let Q (z : Fin (n+1) → ℝ) (p : Fin (n+2) → C(ℝ≥0,ℝ)) :=
      oyGiventalStoppedInsertion T (n+1) x (oyBrownianStartedPath (x 0) (p 0)) (Y z p)
    let U (p : Fin (n+2) → C(ℝ≥0,ℝ)) (i : Fin (n+2)) := brownianScaledTranslated (x i) 1 (p i)
    (∫⁻ z : Fin (n+1) → ℝ, (∫⁻ p, ENNReal.ofReal (oyGiventalRankLink x z) *
      (ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (W z p)) *
        f ((fun i ↦ (Q z p).1 i T),(Q z p).2)) ∂μ)) =
      ∫⁻ p, (∫⁻ z : Fin (n+1) → ℝ, ENNReal.ofReal (brownianTodaRealWeight T oyTodaHamiltonian (U p)) *
        (ENNReal.ofReal (oyGiventalRankLink (fun i ↦ U p i T) z) *
          f ((fun i ↦ U p i T),z))) ∂μ := by
  intro μ Y W Q U
  let F (q : (Fin (n+2) → Path) × (Fin (n+1) → ℝ)) := f (readEndpoint T q)
  have mF : Measurable F := mf.comp (measurable_readEndpoint T)
  have h := lintegral_oyGiventalRank_weighted_paths hT n x F mF
  have hRead (p : Fin (n+2) → Driver) (z : Fin (n+1) → ℝ) :
      F ((fun i ↦ oyPathWindowStop T (oyBrownianStartedPath (x i) (p i))),z) =
      f ((fun i ↦ U p i T),z) := by
    apply congrArg f
    apply Prod.ext
    · funext i
      change oyPathWindowStop T (oyBrownianStartedPath (x i) (p i)) T = U p i T
      rw [oyPathWindowStop_apply_of_mem T _ ⟨T.coe_nonneg,le_rfl⟩]
      exact oyBrownianStartedPath_scaled_terminal T (x i) (p i)
    · rfl
  simp_rw [hRead] at h
  exact h

end HalfSpaceKPZ.Polymer
