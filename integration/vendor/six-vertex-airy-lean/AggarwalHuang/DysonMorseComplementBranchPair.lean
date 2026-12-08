import AggarwalHuang.DysonGlobalSteepMorseEndpoint

/-!
# Disjoint global branches selected by opposite Morse directions

Equality of phase forces equal real parameters on same-sign rays.
Uniqueness of actual regular phase lifts then excludes every
intersection of branches with distinct seeds. Opposite square-root
Morse rays supply such seeds through the genuine inverse chart.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_same_sign_phase_lifts_disjoint_of_seed_ne {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hW : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    (hZ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : W q₀ ≠ Z q₀) : ∀ q r,W q ≠ Z r := by
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi (0:ℝ)).isPreconnected
  have hOff (q : Ioi (0:ℝ)) : W q ≠ stieltjesSpectralPoint u v := by
    intro he
    have h := hW q
    rw [he] at h
    have hZero : (q.val:ℂ)*(σ:ℂ)=0 := by linear_combination -h
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr q.property.ne')
      (Complex.ofReal_ne_zero.mpr hσ)) hZero
  intro q r hSame
  have hPhase := congrArg P hSame
  change finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
    finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r) at hPhase
  rw [hW q,hZ r] at hPhase
  have hQR : (q.val:ℂ)*(σ:ℂ)=(r.val:ℂ)*(σ:ℂ) := add_left_cancel hPhase
  have hVal : q.val=r.val := Complex.ofReal_injective
    (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hσ) hQR)
  have hqr : q=r := Subtype.ext hVal
  subst r
  have hAll : W=Z := finiteDysonPhase_lift_unique x ht hv hMass W Z hUpper hOff
    (fun a => (hW a).trans (hZ a).symm) q hSame
  exact hSeed (congrArg (fun F : C(Ioi (0:ℝ),ℂ) => F q₀) hAll)

/-- Opposite genuine square-root Morse rays have distinct positive
points, by injectivity of the inverse chart on its actual target. -/
theorem dysonPhaseMorseRay_ne_neg_direction {v h q : ℝ} (hv : 0 < v) (hh : 0 < h)
    (hq : 0 < q) (hSmall : q ≤ h*(v/1600)^2/2)
    (G : OpenPartialHomeomorph ℂ ℂ) (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) :
    dysonPhaseMorseRay G d h q ≠ dysonPhaseMorseRay G (-d) h q := by
  have hPlus := dysonPhaseMorseRay_argument_mem hv hh hq.le hSmall G hTarget d hd
  have hMinus := dysonPhaseMorseRay_argument_mem hv hh hq.le hSmall G hTarget (-d)
    (by simpa only [norm_neg] using hd)
  intro hSame
  have hArgs := G.symm.injOn hPlus hMinus hSame
  have hRoot : 0 < Real.sqrt (2*q/h) := Real.sqrt_pos.mpr (by positivity)
  have hNeg : d= -d := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hRoot.ne') hArgs
  have hZero : d=0 := CharZero.eq_neg_self_iff.mp hNeg
  rw [hZero,norm_zero] at hd
  norm_num at hd

/-- Actual opposite Morse directions construct two disjoint complete
same-sign steep branches, each with its exact phase and saddle endpoint. -/
theorem exists_dyson_disjoint_global_steep_branch_pair_from_morse {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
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
    exists_dyson_global_steep_branch_from_morse x ht hv hMass k hHalf hσ hG hSrc hTarget d hd hDirection
  have hNegNorm : ‖-d‖=1 := by simpa only [norm_neg] using hd
  have hNegDirection : dysonSaddleHessian x u v*(-d)^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    simpa only [neg_sq] using hDirection
  obtain ⟨Z,hZU,hZP,hZI,hZLocal,hZLimit⟩ :=
    exists_dyson_global_steep_branch_from_morse x ht hv hMass k hHalf hσ hG hSrc hTarget (-d) hNegNorm hNegDirection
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
