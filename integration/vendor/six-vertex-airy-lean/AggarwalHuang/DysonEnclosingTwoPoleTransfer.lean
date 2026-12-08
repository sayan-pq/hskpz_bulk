import AggarwalHuang.DysonLeftEnclosingLagrange
import AggarwalHuang.DysonVarianceTwoPoleDeformation

/-! # Exact outer transfer for the original two exterior poles -/
namespace AggarwalHuang
open Complex Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 1000000

theorem enclosingContour_simplePole_eq_circle_left {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,x i ∈ Ioo a b)
    {w : ℂ} (hLeftL : ∀ u ∈ Icc a b,w.re < (Γ.lower.path u).re)
    (hLeftU : ∀ u ∈ Icc a b,w.re < (Γ.upper.path u).re)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hCircle : ∀ i,(x i:ℂ) ∈ ball c r)
    (hOutside : w ∉ closedBall c r) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Γ.integral (fun z => f z*(dysonStartingPolynomial x).eval w/((w-z)*(dysonStartingPolynomial x).eval z))=
      ∮ z in C(c,r),f z*(dysonStartingPolynomial x).eval w/((w-z)*(dysonStartingPolynomial x).eval z) := by
  rw [enclosingContour_lagrangeInterpolation_left hab Γ hx hInside hLeftL hLeftU hf]
  exact (circleIntegral_lagrangeInterpolation (Complex.ofReal_injective.comp hx.injective)
    hr hCircle hOutside hf).symm

theorem enclosingContour_simplePole_eq_circle_right {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,x i ∈ Ioo a b)
    {w : ℂ} (hRight : b < w.re)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hCircle : ∀ i,(x i:ℂ) ∈ ball c r)
    (hOutside : w ∉ closedBall c r) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Γ.integral (fun z => f z*(dysonStartingPolynomial x).eval w/((w-z)*(dysonStartingPolynomial x).eval z))=
      ∮ z in C(c,r),f z*(dysonStartingPolynomial x).eval w/((w-z)*(dysonStartingPolynomial x).eval z) := by
  rw [enclosingContour_lagrangeInterpolation hab Γ hx hInside hRight hf]
  exact (circleIntegral_lagrangeInterpolation (Complex.ofReal_injective.comp hx.injective)
    hr hCircle hOutside hf).symm

theorem enclosingContour_twoExteriorPoles_eq_circle {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,x i ∈ Ioo a b)
    {w₁ w₂ c : ℂ} (hRight : b < w₁.re)
    (hLeftL : ∀ u ∈ Icc a b,w₂.re < (Γ.lower.path u).re)
    (hLeftU : ∀ u ∈ Icc a b,w₂.re < (Γ.upper.path u).re)
    {r : ℝ} (hr : 0 < r) (hCircle : ∀ i,(x i:ℂ) ∈ ball c r)
    (hOutside₁ : w₁ ∉ closedBall c r) (hOutside₂ : w₂ ∉ closedBall c r)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    let P := dysonStartingPolynomial x
    Γ.integral (fun z => f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z))=
      ∮ z in C(c,r),f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z) := by
  intro P
  let g (w z : ℂ) := f z*P.eval w/((w-z)*P.eval z)
  let A := P.eval w₁/(w₁-w₂)
  let B := -P.eval w₂/(w₁-w₂)
  have hWA : w₂.re < a := by
    have h := hLeftL a ⟨le_rfl,hab.le⟩
    rwa [Γ.lower_start,Complex.ofReal_re] at h
  have h₁₂ : w₁ ≠ w₂ := by
    intro he
    have h := congrArg Complex.re he
    linarith only [hRight,hWA,hab,h]
  have hW₁L : w₁ ∉ Γ.lower.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hRight.not_ge ((congrArg Complex.re he) ▸ Γ.lower_re_le u hu)
  have hW₁U : w₁ ∉ Γ.upper.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hRight.not_ge ((congrArg Complex.re he) ▸ Γ.upper_re_le u hu)
  have hW₂L : w₂ ∉ Γ.lower.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact (hLeftL u hu).ne (congrArg Complex.re he).symm
  have hW₂U : w₂ ∉ Γ.upper.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact (hLeftU u hu).ne (congrArg Complex.re he).symm
  have hNodeL (i : Fin n) : (x i:ℂ) ∉ Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end (fun u hu => (Γ.lower_im_neg u hu).ne)
  have hNodeU (i : Fin n) : (x i:ℂ) ∉ Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end (fun u hu => (Γ.upper_im_pos u hu).ne')
  have hNodeC (i : Fin n) : (x i:ℂ) ∉ sphere c r := by
    intro hi
    exact (mem_ball.mp (hCircle i)).ne (mem_sphere.mp hi)
  have hPNZ {S : Set ℂ} (hNodes : ∀ i,(x i:ℂ) ∉ S) {z : ℂ} (hz : z ∈ S) : P.eval z ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (s := Finset.univ) (fun i _ he => hNodes i (he ▸ hz))
  have hCont {S : Set ℂ} (hNodes : ∀ i,(x i:ℂ) ∉ S) {w : ℂ} (hW : w ∉ S) : ContinuousOn (g w) S := by
    apply (hf.continuous.continuousOn.mul continuousOn_const).div
      ((continuousOn_const.sub continuousOn_id).mul P.continuous.continuousOn)
    intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr (fun he => hW (he.symm ▸ hz))) (hPNZ hNodes hz)
  have hEq {z : ℂ} (hW₁ : z ≠ w₁) (hW₂ : z ≠ w₂) :
      f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z)=A*g w₂ z+B*g w₁ z := by
    dsimp only [A,B,g]
    by_cases hP : P.eval z=0
    · simp only [hP,mul_zero,div_zero,mul_zero,add_zero]
    · field_simp [hP,sub_ne_zero.mpr h₁₂,sub_ne_zero.mpr hW₁.symm,sub_ne_zero.mpr hW₂.symm]
      ring
  have hEqL : EqOn (fun z => f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z))
      (fun z => A*g w₂ z+B*g w₁ z) (Γ.lower.path '' Icc a b) :=
    fun z hz => hEq (fun he => hW₁L (he ▸ hz)) (fun he => hW₂L (he ▸ hz))
  have hEqU : EqOn (fun z => f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z))
      (fun z => A*g w₂ z+B*g w₁ z) (Γ.upper.path '' Icc a b) :=
    fun z hz => hEq (fun he => hW₁U (he ▸ hz)) (fun he => hW₂U (he ▸ hz))
  have hEqC : EqOn (fun z => f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z))
      (fun z => A*g w₂ z+B*g w₁ z) (sphere c r) := fun z hz =>
    hEq (fun he => hOutside₁ (he ▸ sphere_subset_closedBall hz))
      (fun he => hOutside₂ (he ▸ sphere_subset_closedBall hz))
  rw [Γ.integral_congr hab.le hEqL hEqU,circleIntegral.integral_congr hr.le hEqC,
    Γ.integral_add hab.le (f := fun z => A*g w₂ z) (g := fun z => B*g w₁ z) (continuousOn_const.mul (hCont hNodeL hW₂L))
      (continuousOn_const.mul (hCont hNodeL hW₁L)) (continuousOn_const.mul (hCont hNodeU hW₂U))
      (continuousOn_const.mul (hCont hNodeU hW₁U)),
    Γ.integral_const_mul,Γ.integral_const_mul,
    circleIntegral.integral_add (f := fun z => A*g w₂ z) (g := fun z => B*g w₁ z) ((continuousOn_const.mul (hCont hNodeC (fun hz => hOutside₂ (sphere_subset_closedBall hz)))).circleIntegrable hr.le)
      ((continuousOn_const.mul (hCont hNodeC (fun hz => hOutside₁ (sphere_subset_closedBall hz)))).circleIntegrable hr.le),
    circleIntegral.integral_const_mul,circleIntegral.integral_const_mul]
  congr 1
  · exact congrArg (fun z : ℂ => A*z)
      (enclosingContour_simplePole_eq_circle_left hab Γ hx hInside hLeftL hLeftU hr hCircle hOutside₂ hf)
  · exact congrArg (fun z : ℂ => B*z)
      (enclosingContour_simplePole_eq_circle_right hab Γ hx hInside hRight hr hCircle hOutside₁ hf)

end
end AggarwalHuang
