import AggarwalHuang.DysonGeneralHeightContour
import AggarwalHuang.DysonHalfPhaseGradientDefect
import Mathlib.Topology.Connected.Clopen

/-!
# Strict mass defect along actual descent branches

A point on the positive-height mass graph cannot have phase below
the saddle minimum. Thus every positive descent point avoids the
critical mass value. Continuity and connectedness propagate the
strict lower-mass sign from one actual seed along the full branch,
and the true reciprocal phase derivative then points upward.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_point_eq_boundaryPoint_of_positive_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) (t : ℝ) {w : ℂ} (hw : 0 < w.im)
    (hMass : dysonHeightMass x w.re w.im=t⁻¹) :
    w=stieltjesBoundaryPoint (dysonEmpiricalLaw x : Measure ℝ) (t*criticalCount m) w.re := by
  have hV : stieltjesVerticalRoot (dysonEmpiricalLaw x : Measure ℝ)
      (t*criticalCount m)⁻¹ w.re=w.im := by
    apply stieltjesVerticalRoot_eq_of_witness (dysonEmpiricalLaw_ne_zero x) hw
    rw [stieltjesHeightIntegral_dysonEmpiricalLaw,hMass]
    rw [mul_inv_rev,div_eq_mul_inv,mul_comm]
  apply Complex.ext
  · simp only [stieltjesBoundaryPoint,stieltjesSpectralPoint_re]
  · simp only [stieltjesBoundaryPoint,stieltjesSpectralPoint_im,hV]

theorem dysonHeightMass_ne_inv_time_of_descent_phase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {w : ℂ} (hw : 0 < w.im) (hq : 0 < q)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q:ℂ)) :
    dysonHeightMass x w.re w.im ≠ t⁻¹ := by
  intro hEq
  have hMin := re_finiteDysonPhase_on_heightGraph_le x ht hv hMass w.re
  have hW := dyson_point_eq_boundaryPoint_of_positive_mass x t hw hEq
  dsimp only at hMin
  rw [←hW] at hMin
  have hReal := congrArg Complex.re hPhase
  simp only [Complex.sub_re,Complex.ofReal_re] at hReal
  linarith only [hMin,hReal,hq]

theorem continuousOn_dysonHeightMass_upper (n : ℕ) (x : Fin n → ℝ) :
    ContinuousOn (fun w : ℂ => dysonHeightMass x w.re w.im) {w | 0 < w.im} := by
  unfold dysonHeightMass dysonDistanceSq
  apply continuousOn_finsetSum
  intro i _
  apply (((Complex.continuous_re.continuousOn.sub continuousOn_const).pow 2).add
    (Complex.continuous_im.continuousOn.pow 2)).inv₀
  intro w hw
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)).ne'

theorem continuous_lt_of_ne_of_lt_seed {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → ℝ} {c : ℝ} (hf : Continuous f) (hNe : ∀ a,f a ≠ c)
    (a₀ : A) (hSeed : f a₀ < c) : ∀ a,f a < c := by
  have hSets : {a | f a < c}={a | f a ≤ c} := by
    ext a
    change (f a < c ↔ f a ≤ c)
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hNe a)⟩
  have hClosed : IsClosed {a | f a < c} := by rw [hSets]; exact isClosed_le hf continuous_const
  have hOpen : IsOpen {a | f a < c} := isOpen_lt hf continuous_const
  have hAll := (show IsClopen {a | f a < c} from ⟨hClosed,hOpen⟩).eq_univ ⟨a₀,hSeed⟩
  intro a
  exact (show a ∈ {a | f a < c} from hAll.symm ▸ mem_univ a)

theorem dyson_descent_mass_lt_of_seed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : dysonHeightMass x (W q₀).re (W q₀).im < t⁻¹) :
    ∀ q,dysonHeightMass x (W q).re (W q).im < t⁻¹ := by
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi (0:ℝ)).isPreconnected
  have hCont : Continuous (fun q => dysonHeightMass x (W q).re (W q).im) := by
    apply continuousOn_univ.mp
    exact (continuousOn_dysonHeightMass_upper (m+1) x).comp W.continuous.continuousOn
      (fun q _ => hUpper q)
  exact continuous_lt_of_ne_of_lt_seed hCont
    (fun q => dysonHeightMass_ne_inv_time_of_descent_phase x ht hv hMass (hUpper q) q.property (hPhase q))
    q₀ hSeed

theorem im_negative_inv_deriv_finiteDysonPhase_pos_of_mass_lt {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : 0 < w.im)
    (hMass : dysonHeightMass x w.re w.im < t⁻¹) :
    (-(deriv (finiteDysonPhase t E x) w)⁻¹).im > 0 := by
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  have hDer := (hasDerivAt_finiteDysonPhase x ht E w hSlit).deriv
  have hIm : 0 < (deriv (finiteDysonPhase t E x) w).im := by
    rw [hDer,im_finiteDysonPhase_gradient_eq_mass_defect]
    exact mul_pos hw (sub_pos.mpr hMass)
  have hNonzero : deriv (finiteDysonPhase t E x) w ≠ 0 := by
    intro h
    rw [h,Complex.zero_im] at hIm
    exact (lt_irrefl 0) hIm
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hIm (Complex.normSq_pos.mpr hNonzero)

theorem dyson_descent_velocity_im_pos_of_mass_seed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : dysonHeightMass x (W q₀).re (W q₀).im < t⁻¹) :
    ∀ q,(-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W q))⁻¹).im > 0 := by
  intro q
  exact im_negative_inv_deriv_finiteDysonPhase_pos_of_mass_lt x ht (dysonGraphEdge t x u v)
    (hUpper q) (dyson_descent_mass_lt_of_seed x ht hv hMass W hUpper hPhase q₀ hSeed q)

end
end AggarwalHuang
