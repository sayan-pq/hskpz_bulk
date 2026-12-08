import AggarwalHuang.HermiteTransitionTail

/-!
# Uniform spectral tail for the Hermite edge sums
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

def spectralEdgeOffset (n j : ℕ) : ℝ :=
  ((n:ℝ)-(j:ℝ))*hermiteEdgeStep n

def hermiteSpectralTerm (n j : ℕ) (d x y : ℝ) : ℝ :=
  Real.exp (d*spectralEdgeOffset n j)*hermiteEdgeTransplanted n j x *
    hermiteEdgeTransplanted n j y

private theorem hermiteSpectralTerm_abs_le (n j : ℕ) (d x y : ℝ) :
    |hermiteSpectralTerm n j d x y| ≤
      Real.exp (d*spectralEdgeOffset n j) *
        (hermiteEdgeTransplanted n j x^2 + hermiteEdgeTransplanted n j y^2)/2 := by
  have h := sq_nonneg (|hermiteEdgeTransplanted n j x|-|hermiteEdgeTransplanted n j y|)
  rw [show (|hermiteEdgeTransplanted n j x|-|hermiteEdgeTransplanted n j y|)^2 =
    |hermiteEdgeTransplanted n j x|^2+|hermiteEdgeTransplanted n j y|^2 -
      2*|hermiteEdgeTransplanted n j x| *|hermiteEdgeTransplanted n j y| by ring,
    sq_abs,sq_abs] at h
  have h' := mul_le_mul_of_nonneg_left
    (show |hermiteEdgeTransplanted n j x| *|hermiteEdgeTransplanted n j y| ≤
      (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2 by linarith only [h])
    (Real.exp_nonneg (d*spectralEdgeOffset n j))
  simp only [hermiteSpectralTerm,abs_mul,Real.abs_exp,mul_assoc]
  exact h'.trans_eq (by ring)

theorem summable_hermiteSpectralDiagonal {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Summable (fun j : ℕ => Real.exp (d*spectralEdgeOffset n j)*hermiteEdgeTransplanted n j x^2) := by
  let ρ := Real.exp (-d*hermiteEdgeStep n)
  let z := hermiteEdgeSpace n x
  have hρ : |ρ| < 1 := by
    dsimp only [ρ]
    rw [Real.abs_exp,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (hermiteEdgeStep_pos hn)
  have h := ((hasSum_gaussianHermite_eq_mehlerKernel hρ z z).summable).mul_left
    (Real.exp (d*(n:ℝ)*hermiteEdgeStep n)*((n:ℝ)^(1/12:ℝ))^2*SixVertexJams.Dyson.heatDensity 1 z)
  apply h.congr
  intro j
  dsimp only [hermiteEdgeTransplanted,hermiteLebesgue,z,ρ,spectralEdgeOffset]
  rw [← Real.exp_nat_mul,mul_pow,mul_pow,Real.sq_sqrt (by
    unfold SixVertexJams.Dyson.heatDensity; positivity)]
  rw [show Real.exp (d*(n:ℝ)*hermiteEdgeStep n) * ((n:ℝ)^(1/12:ℝ))^2 *
    SixVertexJams.Dyson.heatDensity 1 (hermiteEdgeSpace n x) *
    (Real.exp ((j:ℝ)*(-d*hermiteEdgeStep n)) * gaussianHermite j (hermiteEdgeSpace n x) *
      gaussianHermite j (hermiteEdgeSpace n x)) =
    (Real.exp (d*(n:ℝ)*hermiteEdgeStep n)*Real.exp ((j:ℝ)*(-d*hermiteEdgeStep n)))*
      (((n:ℝ)^(1/12:ℝ))^2 * (SixVertexJams.Dyson.heatDensity 1 (hermiteEdgeSpace n x) *
        gaussianHermite j (hermiteEdgeSpace n x)^2)) by ring,← Real.exp_add]
  congr 2
  ring

theorem summable_abs_hermiteSpectralTerm {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    Summable (fun j : ℕ => |hermiteSpectralTerm n j d x y|) := by
  have h := ((summable_hermiteSpectralDiagonal hn hd x).add
    (summable_hermiteSpectralDiagonal hn hd y)).div_const 2
  apply h.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro j
  exact (hermiteSpectralTerm_abs_le n j d x y).trans_eq (by ring)

/-- Modes below or above a fixed edge window have exponentially small
weighted total mass. The positive comparison weight is chosen larger
for positive offsets and smaller for negative offsets. -/
theorem hermiteSpectralTerm_tail (d D x y : ℝ) (n j : ℕ) (z : ℝ)
    (hZ : (d ≤ D ∧ z ≤ spectralEdgeOffset n j) ∨
      (D ≤ d ∧ spectralEdgeOffset n j ≤ -z)) :
      |hermiteSpectralTerm n j d x y| ≤
        Real.exp (-|D-d| *z) *
          (Real.exp (D*spectralEdgeOffset n j) *
            (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2) := by
  have hExp : d*spectralEdgeOffset n j ≤ -|D-d| *z + D*spectralEdgeOffset n j := by
    rcases hZ with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      nlinarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      nlinarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1)]
  refine (hermiteSpectralTerm_abs_le n j d x y).trans ?_
  rw [← mul_div_assoc,← mul_assoc,← Real.exp_add]
  have hS : 0 ≤ hermiteEdgeTransplanted n j x^2 + hermiteEdgeTransplanted n j y^2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) hS)
    (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))

/-- A single positive reference weight controls the full spectral
sum of products uniformly in the edge scaling. -/
theorem exists_hermiteSpectralTerm_abs_sum_bound {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      hermiteEdgeStep n*(∑' j : ℕ, Real.exp (D*spectralEdgeOffset n j) *
        (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2) ≤ C := by
  obtain ⟨Cx,hCx,hx⟩ := exists_hermiteEdge_mehler_weight_bound D x hD
  obtain ⟨Cy,hCy,hy⟩ := exists_hermiteEdge_mehler_weight_bound D y hD
  refine ⟨(Cx+Cy)/2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hx,hy] with n hn hx hy
  let X (j : ℕ) := Real.exp (D*spectralEdgeOffset n j)*hermiteEdgeTransplanted n j x^2
  let Y (j : ℕ) := Real.exp (D*spectralEdgeOffset n j)*hermiteEdgeTransplanted n j y^2
  have hEq : (fun j : ℕ => Real.exp (D*spectralEdgeOffset n j) *
      (hermiteEdgeTransplanted n j x^2+hermiteEdgeTransplanted n j y^2)/2) =
      fun j => (X j+Y j)/2 := by funext j; dsimp only [X,Y]; ring
  rw [hEq,tsum_div_const,(summable_hermiteSpectralDiagonal hn hD x).tsum_add
    (summable_hermiteSpectralDiagonal hn hD y),← mul_div_assoc,mul_add]
  have he (j : ℕ) : D*spectralEdgeOffset n j = ((n:ℝ)-(j:ℝ))*D*hermiteEdgeStep n := by
    unfold spectralEdgeOffset
    ring
  have hX : hermiteEdgeStep n*(∑' j, X j) ≤ Cx := by
    simpa only [X,he] using hx
  have hY : hermiteEdgeStep n*(∑' j, Y j) ≤ Cy := by
    simpa only [Y,he] using hy
  exact div_le_div_of_nonneg_right (add_le_add hX hY) (by norm_num)

end

end AggarwalHuang
