module

public import HalfSpaceKPZ.Probability.BrownianCompactTube
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Brownian interpolation residuals are independent of the sampled knots -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace HalfSpaceKPZ

/-- Subtract affine interpolation between two bounding Brownian observations. -/
@[expose] def brownianAffineResidual (a b t : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ :=
  let θ := ((t:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
  p t-(1-θ)*p a-θ*p b

theorem measurable_brownianAffineResidual (a b t : ℝ≥0) : Measurable (brownianAffineResidual a b t) :=
  ((ContinuousMap.measurable_eval t).sub ((ContinuousMap.measurable_eval a).const_mul _)).sub
    ((ContinuousMap.measurable_eval b).const_mul _)

theorem covariance_brownianAffineResidual_zero {a b t v : ℝ≥0}
    (hab : a < b) (ha : a ≤ t) (hb : t ≤ b) (hv : v ≤ a ∨ b ≤ v) :
    cov[brownianAffineResidual a b t, (fun p : C(ℝ≥0,ℝ) ↦ p v);brownianPathLaw] = 0 := by
  let θ := ((t:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
  let P := brownianPathLaw
  let B (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) := p u
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have h₂ (u : ℝ≥0) : MemLp (B u) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have h₃ : MemLp (fun p ↦ B t p-(1-θ)*B a p) 2 P := (h₂ t).sub ((h₂ a).const_mul _)
  change cov[fun p ↦ B t p-(1-θ)*B a p-θ*B b p, B v;P] = 0
  rw [covariance_fun_sub_left h₃ ((h₂ b).const_mul θ) (h₂ v),
    covariance_fun_sub_left (h₂ t) ((h₂ a).const_mul (1-θ)) (h₂ v),covariance_const_mul_left,
    covariance_const_mul_left,hB.covariance_eval,hB.covariance_eval,hB.covariance_eval]
  rcases hv with hv | hv
  · rw [min_eq_right (hv.trans ha),min_eq_right hv,min_eq_right (hv.trans hab.le)]
    ring
  · rw [min_eq_left (hb.trans hv),min_eq_left (hab.le.trans hv),min_eq_left hv]
    have hpos : 0 < (b:ℝ)-(a:ℝ) := sub_pos.mpr hab
    dsimp only [θ]
    field_simp
    ring

/-- For an increasing grid the residual process after piecewise-affine
interpolation is independent of the entire vector of sampled knots. -/
theorem indepFun_brownianAffineResidual_grid {S : Type*} {m : ℕ}
    (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ) (t : S → ℝ≥0) (j : S → Fin m)
    (hLo : ∀ s, τ (j s).castSucc ≤ t s) (hHi : ∀ s, t s ≤ τ (j s).succ) :
    IndepFun (fun p s ↦ brownianAffineResidual (τ (j s).castSucc) (τ (j s).succ) (t s) p)
      (fun (p : C(ℝ≥0,ℝ)) i ↦ p (τ i)) brownianPathLaw := by
  let X (s : S) := brownianAffineResidual (τ (j s).castSucc) (τ (j s).succ) (t s)
  let Y (i : Fin (m+1)) (p : C(ℝ≥0,ℝ)) := p (τ i)
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hG : IsGaussianProcess (Sum.elim X Y) brownianPathLaw := by
    classical
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro q
    cases q with
    | inl s =>
      let a := τ (j s).castSucc
      let b := τ (j s).succ
      let u := t s
      let θ := ((u:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
      refine ⟨{u,a,b},
        { toFun := fun f ↦ f ⟨u,by simp⟩-(1-θ)*f ⟨a,by simp⟩-θ*f ⟨b,by simp⟩
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring }, fun _ ↦ rfl⟩
    | inr i =>
      exact ⟨{τ i},
        { toFun := fun f ↦ f ⟨τ i,by simp⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl },fun _ ↦ rfl⟩
  refine hG.indepFun_of_covariance_eq_zero (fun s ↦ (measurable_brownianAffineResidual _ _ _).aemeasurable)
    (fun i ↦ (ContinuousMap.measurable_eval _).aemeasurable) (fun s i ↦ ?_)
  apply covariance_brownianAffineResidual_zero (hτ Fin.castSucc_lt_succ) (hLo s) (hHi s)
  by_cases hi : i ≤ (j s).castSucc
  · exact Or.inl (hτ.monotone hi)
  · apply Or.inr (hτ.monotone ?_)
    exact (show (j s).succ.val ≤ i.val by exact Nat.succ_le_of_lt (lt_of_not_ge hi))

end HalfSpaceKPZ
