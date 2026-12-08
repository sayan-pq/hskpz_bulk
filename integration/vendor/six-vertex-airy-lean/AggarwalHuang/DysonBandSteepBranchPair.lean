import AggarwalHuang.DysonMorseComplementBranchPair
import AggarwalHuang.DysonBandSteepMorseEndpoint

/-! # Actual disjoint steep branch pairs throughout the half-phase band -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

/-- Actual opposite Morse directions construct two disjoint complete
same-sign steep branches, each with its exact phase and saddle endpoint. -/
theorem exists_dyson_band_disjoint_global_steep_branch_pair_from_morse {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (hσ : σ=1 ∨ σ= -1) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    let Q := ‖dysonSaddleHessian x u v‖*(v/1600)^2/2
    ∃ W Z : C(Ioi (0:ℝ),ℂ),
      (∀ q,0 < (W q).im) ∧ (∀ q,0 < (Z q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧
      (∀ q,P (Z q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧
      Function.Injective W ∧ Function.Injective Z ∧
      (∀ (q : ℝ) (hq : q ∈ Ioo 0 Q),W ⟨q,hq.1⟩=dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q) ∧
      (∀ (q : ℝ) (hq : q ∈ Ioo 0 Q),Z ⟨q,hq.1⟩=dysonPhaseMorseRay G (-d) ‖dysonSaddleHessian x u v‖ q) ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      Tendsto Z (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      ∀ q r,W q ≠ Z r := by
  intro P s Q
  obtain ⟨W,hWU,hWP,hWI,hWLocal,hWLimit⟩ :=
    exists_dyson_band_global_steep_branch_from_morse x ht hv hMass k hBand hσ hG hSrc hTarget d hd hDirection
  have hNegNorm : ‖-d‖=1 := by simpa only [norm_neg] using hd
  have hNegDirection : dysonSaddleHessian x u v*(-d)^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    simpa only [neg_sq] using hDirection
  obtain ⟨Z,hZU,hZP,hZI,hZLocal,hZLimit⟩ :=
    exists_dyson_band_global_steep_branch_from_morse x ht hv hMass k hBand hσ hG hSrc hTarget (-d) hNegNorm hNegDirection
  have hh : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let q₀ : Ioi (0:ℝ) := ⟨Q/2,show 0 < Q/2 by positivity⟩
  have hq₀ : q₀.val ∈ Ioo 0 Q := ⟨q₀.property,by dsimp only [q₀]; linarith only [hQ]⟩
  have hSeed : W q₀ ≠ Z q₀ := by
    rw [hWLocal q₀.val hq₀,hZLocal q₀.val hq₀]
    exact dysonPhaseMorseRay_ne_neg_direction hv hh q₀.property hq₀.2.le G hTarget d hd
  have hσNe : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  refine ⟨W,Z,hWU,hZU,hWP,hZP,hWI,hZI,hWLocal,hZLocal,hWLimit,hZLimit,?_⟩
  exact dyson_same_sign_phase_lifts_disjoint_of_seed_ne x ht hv hMass hσNe W Z hWU hWP hZP q₀ hSeed


end
end AggarwalHuang
