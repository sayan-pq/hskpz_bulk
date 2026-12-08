import AggarwalHuang.DysonCountSourcePoleDecomposition
import AggarwalHuang.DeformedDysonCountContour

/-! # The exact aggregate source-pole integral is the actual Dyson count mean -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem circleIntegral_dysonCountSourceNewtonPolePart_eq_countMean {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c)
    (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (E : ℝ) :
    let PP := finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c)
    (∮ z in C((0:ℂ),r),PP z)= -((4*Real.pi^2:ℝ):ℂ)*(deformedDysonCountMean t x E:ℂ) := by
  intro PP
  let R := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c)
  have hSource : ∀ i,x i < c := fun i => (le_abs_self _).trans_lt ((hInside i).trans hc)
  have hBall : closedBall (0:ℂ) r ⊆ {z : ℂ | z.re < c} := by
    intro z hz
    have h := mem_closedBall.mp hz
    rw [dist_zero_right] at h
    exact (Complex.re_le_norm z).trans_lt (h.trans_lt hc)
  have hRD := (differentiableOn_dysonCountSourceNewtonRemainder x ht E c hSource).mono hBall
  have hR0 : (∮ z in C((0:ℂ),r),R z)=0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      hRD.continuousOn (fun z hz =>
        (hRD.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz.1))
  have hNo (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ∀ a ∈ dysonCountSourceNodes x,z ≠ a := by
    intro a ha he
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    have hNorm : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
    rw [he,←hi,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hInside i).ne hNorm
  have hPC : ContinuousOn PP (sphere (0:ℂ) r) := fun z hz =>
    (differentiableAt_finiteNodeNewtonPolePart _ _ (hNo z hz)).continuousAt.continuousWithinAt
  have hEq : (∮ z in C((0:ℂ),r),I*dysonVerticalCountKernel x t E c z)=∮ z in C((0:ℂ),r),PP z := by
    have hPoint (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) :
        I*dysonVerticalCountKernel x t E c z=R z+PP z := by
      rw [dysonVerticalCountKernel_eq_holomorphicNumerator_div_sourcePolynomial,
        ←finiteNodeDenominator_dysonCountSourceNodes]
      exact finiteNode_newton_pole_decomposition _ _ (hNo z hz)
    rw [circleIntegral.integral_congr hr.le hPoint,
      circleIntegral.integral_add ((hRD.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le)
        (hPC.circleIntegrable hr.le),hR0,zero_add]
  have hMean := deformedDysonCountMean_eq_separatedContour_verticalFirst ht hr hc hx hInside E
  change (deformedDysonCountMean t x E:ℂ)=((2*Real.pi:ℝ):ℂ)⁻¹*
    ((2*Real.pi*I:ℂ)⁻¹*(∮ z in C((0:ℂ),r),dysonVerticalCountKernel x t E c z)) at hMean
  rw [←hEq,circleIntegral.integral_const_mul,hMean]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
  simp only [Complex.I_sq]
  ring

end
end AggarwalHuang
