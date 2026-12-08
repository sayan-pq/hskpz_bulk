import AggarwalHuang.DysonPhaseMorseRay
import AggarwalHuang.PositiveCurveExtension
import Mathlib.Topology.Algebra.Field

/-!
# Every descending branch near a saddle is one of its two Morse rays

The genuine endpoint limit puts the curve in its actual Morse chart.
The exact quadratic normal form gives two possible coordinates; on the
connected positive parameter interval their sign is constant.
-/
namespace AggarwalHuang
open Set Filter Complex
open scoped Topology
noncomputable section

theorem exists_dyson_descent_local_morse_agreement {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2= -(‖dysonSaddleHessian x u v‖:ℂ))
    (W : C(Ioi (0:ℝ),ℂ))
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)-(q.val:ℂ))
    (hEnd : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 ((u:ℂ)+(v:ℂ)*I))) :
    ∃ Q : ℝ,0 < Q ∧
      ((∀ q : Ioi (0:ℝ),q.val < Q →
        W q=dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q.val) ∨
       (∀ q : Ioi (0:ℝ),q.val < Q →
        W q=dysonPhaseMorseRay G (-d) ‖dysonSaddleHessian x u v‖ q.val)) := by
  let s : ℂ := (u:ℂ)+(v:ℂ)*I
  let H := dysonSaddleHessian x u v
  let P := positiveCurveExtension W s
  let R (q : ℝ) : ℂ := (Real.sqrt (2*q/‖H‖):ℂ)*d
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hs : s ∈ G.source := by rw [hSrc,Metric.mem_ball,dist_self];positivity
  have hExt : Tendsto P (𝓝[>] (0:ℝ)) (𝓝 s) :=
    tendsto_positiveCurveExtension_nhdsGT W s hEnd
  obtain ⟨ε,hε,hLocal⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hExt.eventually (G.open_source.mem_nhds hs))
  let Q : ℝ := min ε (‖H‖*(v/1600)^2/2)
  have hQ : 0 < Q := lt_min hε (by positivity)
  have hPmem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) Q) : P q ∈ G.source :=
    hLocal ⟨hq.1,(hq.2.trans_le (min_le_left _ _)).le⟩
  have hSmall {q : ℝ} (hq : q ∈ Ioo (0:ℝ) Q) : q ≤ ‖H‖*(v/1600)^2/2 :=
    (hq.2.trans_le (min_le_right _ _)).le
  have hRmem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) Q) : R q ∈ G.target :=
    dysonPhaseMorseRay_argument_mem hv hH hq.1.le (hSmall hq) G hTarget d hd
  have hZcont : ContinuousOn (fun q => G (P q)) (Ioo (0:ℝ) Q) :=
    G.continuousOn.comp ((continuousOn_positiveCurveExtension_Ioi W s).mono
      (fun _ hq => hq.1)) (fun _ hq => hPmem hq)
  have hRcont : Continuous R := by dsimp [R];fun_prop
  have hSq : EqOn ((fun q => G (P q))^2) (R^2) (Ioo (0:ℝ) Q) := by
    intro q hq
    have hInv := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc (G.map_source (hPmem hq))
    rw [G.left_inv (hPmem hq)] at hInv
    have hRInv := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc (hRmem hq)
    have hRay := dysonPhaseMorseRay_phase x ht hv hMass hG hSrc hTarget d hd
      (σ := -1) (by simpa using hDirection) hq.1.le (hSmall hq)
    have hPPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x (P q)-
        finiteDysonPhase t (dysonGraphEdge t x u v) x s = -(q:ℂ) := by
      have h := hPhase ⟨q,hq.1⟩
      change finiteDysonPhase t (dysonGraphEdge t x u v) x
        (positiveCurveExtension W s q)-finiteDysonPhase t (dysonGraphEdge t x u v) x s = _
      rw [positiveCurveExtension_of_pos W s hq.1,h]
      ring
    change G (P q)^2=R q^2
    have hH0 : H ≠ 0 := norm_ne_zero_iff.mp hH.ne'
    apply (mul_left_cancel₀ hH0)
    dsimp only [H,s,R,P] at *
    change dysonSaddleHessian x u v*G (positiveCurveExtension W ((u:ℂ)+(v:ℂ)*I) q)^2 = _
    unfold dysonPhaseMorseRay at hRay
    rw [hRInv] at hRay
    rw [hPPhase] at hInv
    push_cast at hRay
    linear_combination -2*hInv-2*hRay
  have hRne : ∀ {q : ℝ},q ∈ Ioo (0:ℝ) Q → R q ≠ 0 := by
    intro q hq
    have hq0 : 0 < q := hq.1
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
      (div_pos (mul_pos (by norm_num) hq0) hH)).ne')
      (norm_ne_zero_iff.mp (by rw [hd];norm_num))
  rcases (convex_Ioo (0:ℝ) Q).isPreconnected.eq_or_eq_neg_of_sq_eq
      hZcont hRcont.continuousOn hSq hRne with hPlus | hMinus
  · refine ⟨Q,hQ,Or.inl ?_⟩
    intro q hq
    have hMem := hPmem ⟨q.property,hq⟩
    have hEq : G (P q.val)=R q.val := hPlus ⟨q.property,hq⟩
    have hInv := G.left_inv hMem
    rw [hEq] at hInv
    simpa only [P,positiveCurveExtension_of_pos W s q.property,dysonPhaseMorseRay,R,H] using hInv.symm
  · refine ⟨Q,hQ,Or.inr ?_⟩
    intro q hq
    have hMem := hPmem ⟨q.property,hq⟩
    have hEq : G (P q.val)= -(R q.val) := hMinus ⟨q.property,hq⟩
    have hInv := G.left_inv hMem
    rw [hEq] at hInv
    simpa only [P,positiveCurveExtension_of_pos W s q.property,dysonPhaseMorseRay,R,H,
      Pi.neg_apply,mul_neg] using hInv.symm

end
end AggarwalHuang
