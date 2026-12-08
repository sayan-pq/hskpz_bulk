import AggarwalHuang.DysonMorseNativeCoordinate

/-!
# Constant signed physical Morse coordinates for actual global phase branches

On the complete positive phase interval the real forward coordinate
has square `2q/K` and never vanishes. Connectedness therefore fixes one
sign, including the outer endpoint of the small-phase interval.
-/
namespace AggarwalHuang
open Set Complex Filter
open scoped Topology
noncomputable section

theorem exists_dyson_band_phase_branch_morse_coordinate {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ K ρ Q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400)
    (hQ : 0 < Q) (hQMax : Q ≤ K*ρ^2/2)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ)) :
    ∃ ε : ℝ,(ε=1 ∨ ε= -1) ∧ ∀ q : Ioi (0:ℝ),q.val ≤ Q →
      W q=G.symm (((ε*Real.sqrt (2*q.val/K):ℝ):ℂ)*d) := by
  let s := stieltjesSpectralPoint u v
  let Z := positiveCurveExtension W s
  let S := Ioc 0 Q
  let P := dysonMorseNativeCoordinate x t u v d Z
  let R := fun q : ℝ => Real.sqrt (2*q/K)
  have hZCont : ContinuousOn Z S := (continuousOn_positiveCurveExtension_Ioi W s).mono (fun _ h => h.1)
  have hZU (q : ℝ) (hq : q ∈ S) : 0 < (Z q).im := by
    rw [show Z q=W ⟨q,hq.1⟩ from positiveCurveExtension_of_pos W s hq.1]
    exact hUpper _
  have hZPhase (q : ℝ) (hq : q ∈ S) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x s+(q:ℂ)*(σ:ℂ) := by
    rw [show Z q=W ⟨q,hq.1⟩ from positiveCurveExtension_of_pos W s hq.1]
    exact hPhase _
  obtain ⟨hPCont,-,hRay,-,-⟩ := dyson_band_native_real_coordinate_basic x ht hv hMass k hBand hσ
    hG hSrc hTarget hK hDirection hd hρ hρMax Z hZCont id hZU
      (fun q hq => hq.1.le) (fun q hq => hq.2.trans hQMax) hZPhase
  have hRCont : Continuous R := by dsimp only [R]; fun_prop
  have hSq : EqOn (P^2) (R^2) S := by
    intro q hq
    have hData := dyson_band_small_phase_real_coordinate_data_of_radius x ht hv hMass k hBand hσ
      hG hSrc hTarget hK hDirection hd hρ hρMax hq.1.le (hq.2.trans hQMax) (hZU q hq) (hZPhase q hq)
    have hRel : K*(P q)^2=2*q := hData.2.2.2.2.1
    change (P q)^2=(Real.sqrt (2*q/K))^2
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hq.1.le) hK.le)]
    apply (eq_div_iff hK.ne').mpr
    nlinarith only [hRel]
  have hRNe : ∀ {q : ℝ},q ∈ S → R q ≠ 0 := by
    intro q hq
    exact (Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hq.1) hK)).ne'
  have hConnected : IsConnected S := ⟨⟨Q,hQ,le_rfl⟩,(convex_Ioc (0:ℝ) Q).isPreconnected⟩
  rcases hConnected.isPreconnected.eq_or_eq_neg_of_sq_eq
      hPCont hRCont.continuousOn hSq hRNe with hPlus|hMinus
  · refine ⟨1,Or.inl rfl,?_⟩
    intro q hq
    have h := hRay q.val ⟨q.prop,hq⟩
    change Z q.val=dysonMorseRay G d (P q.val) at h
    have hP : P q.val=R q.val := hPlus ⟨q.prop,hq⟩
    rw [hP,show Z q.val=W q from positiveCurveExtension_of_pos W s q.prop] at h
    simpa only [dysonMorseRay,one_mul,R] using h
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro q hq
    have h := hRay q.val ⟨q.prop,hq⟩
    change Z q.val=dysonMorseRay G d (P q.val) at h
    have hP : P q.val= -(R q.val) := hMinus ⟨q.prop,hq⟩
    rw [hP,show Z q.val=W q from positiveCurveExtension_of_pos W s q.prop] at h
    simpa only [dysonMorseRay,neg_one_mul,R] using h

/-- The quadratic substitution uses a positive real radius; its single
constant sign is absorbed into the physical inverse Morse ray. -/
theorem exists_dyson_band_phase_branch_quadratic_parameter {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ K ρ Q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400)
    (hQ : 0 < Q) (hQMax : Q ≤ K*ρ^2/2)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ)) :
    ∃ ε : ℝ,(ε=1 ∨ ε= -1) ∧ ∀ p : ℝ,(hp : 0 < p) → (hSmall : K*p^2/2 ≤ Q) →
      W ⟨K*p^2/2,show 0 < K*p^2/2 by positivity⟩=dysonMorseRay G d (ε*p) := by
  obtain ⟨ε,hε,hRay⟩ := exists_dyson_band_phase_branch_morse_coordinate x ht hv hMass k hBand hσ
    hG hSrc hTarget hK hDirection hd hρ hρMax hQ hQMax W hUpper hPhase
  refine ⟨ε,hε,?_⟩
  intro p hp hSmall
  have h := hRay ⟨K*p^2/2,show 0 < K*p^2/2 by positivity⟩ hSmall
  have hArg : 2*(K*p^2/2)/K=p^2 := by field_simp [hK.ne']
  rw [hArg,Real.sqrt_sq_eq_abs,abs_of_pos hp] at h
  exact h

end
end AggarwalHuang
