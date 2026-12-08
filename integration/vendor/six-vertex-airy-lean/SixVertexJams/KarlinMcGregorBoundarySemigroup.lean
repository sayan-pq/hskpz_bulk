import SixVertexJams.KarlinMcGregorSemigroup
import SixVertexJams.KarlinMcGregorDomination

/-!
# The normalized heat semigroup at colliding endpoints
-/

namespace SixVertexJams.Dyson

open Matrix Set Filter MeasureTheory Finset
open scoped Topology BigOperators

noncomputable section

def perturbEndpoint {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  x i + ((k : ℝ) + 1)⁻¹ * (i.val : ℝ)

theorem strictMono_perturbEndpoint {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (k : ℕ) :
    StrictMono (perturbEndpoint x k) := by
  intro i j hij
  apply add_lt_add_of_le_of_lt (hx hij.le)
  have hI : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_left hI (inv_pos.mpr (by positivity))

theorem tendsto_perturbEndpoint {n : ℕ} (x : Fin n → ℝ) :
    Tendsto (perturbEndpoint x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hN : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hI := ((tendsto_inv_atTop_zero.comp hN).mul_const (i.val : ℝ)).const_add (x i)
  simpa only [perturbEndpoint, Function.comp_apply, zero_mul, add_zero] using hI

private theorem heatDominationConstant_pos (n : ℕ) {t R : ℝ} (ht : 0 < t) :
    0 < heatDominationConstant n t R := by
  unfold heatDominationConstant heatCommon
  positivity

theorem kernelProduct_integrable_bound {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (R : ℝ) :
    ∃ D : (Fin n → ℝ) → ℝ, Integrable D volume ∧
      ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ z : Fin n → ℝ,
        ‖normalizedHeatKernel s x z * normalizedHeatKernel t z y * (Matrix.vandermonde z).det ^ 2‖ ≤ D z := by
  let a := 1 / (2 * s) + 1 / (2 * t)
  let b := heatDominationRate n s R + heatDominationRate n t R + 2 * (n : ℝ) ^ 2
  let C := heatDominationConstant n s R * heatDominationConstant n t R * (n.factorial : ℝ) ^ 2
  have ha : 0 < a := by unfold a; positivity
  have hC : 0 < C := mul_pos (mul_pos (heatDominationConstant_pos n hs)
    (heatDominationConstant_pos n ht)) (by positivity)
  let D (z : Fin n → ℝ) := C * Real.exp ((n : ℝ) * (b ^ 2 / (2 * a))) *
    ∏ i, Real.exp (-(a / 2) * (z i) ^ 2)
  refine ⟨D, ?_, ?_⟩
  · exact (Integrable.fintype_prod (fun _ : Fin n => integrable_exp_neg_mul_sq (half_pos ha))).const_mul _
  intro x y hx hy z
  have hX := abs_normalizedHeatKernel_le hs x z hx
  have hY := abs_normalizedHeatKernel_le ht y z hy
  rw [normalizedHeatKernel_swap] at hY
  have hZ := (pow_le_pow_left₀ (abs_nonneg _) (abs_vandermonde_det_le z) 2)
  let Z₁ := ∑ i, |z i|
  let Z₂ := ∑ i, (z i) ^ 2
  let A₁ := heatDominationConstant n s R * Real.exp (-(1 / (2 * s)) * Z₂ + heatDominationRate n s R * Z₁)
  let A₂ := heatDominationConstant n t R * Real.exp (-(1 / (2 * t)) * Z₂ + heatDominationRate n t R * Z₁)
  let A₃ := (n.factorial : ℝ) * Real.exp ((n : ℝ) ^ 2 * Z₁)
  have hNA₁ : 0 ≤ A₁ := mul_nonneg (heatDominationConstant_pos n hs).le (Real.exp_nonneg _)
  have hNA₂ : 0 ≤ A₂ := mul_nonneg (heatDominationConstant_pos n ht).le (Real.exp_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
  calc
    _ ≤ (A₁ * A₂) * A₃ ^ 2 := mul_le_mul
      (mul_le_mul hX hY (abs_nonneg _) hNA₁) hZ (sq_nonneg _) (mul_nonneg hNA₁ hNA₂)
    _ = C * Real.exp (-a * Z₂ + b * Z₁) := by
      unfold A₁ A₂ A₃ C a b
      rw [mul_pow, ← Real.exp_nat_mul]
      let x := -(1 / (2 * s)) * Z₂ + heatDominationRate n s R * Z₁
      let y := -(1 / (2 * t)) * Z₂ + heatDominationRate n t R * Z₁
      let w := 2 * ((n : ℝ) ^ 2 * Z₁)
      change _ = _
      have he : Real.exp x * Real.exp y * Real.exp w =
          Real.exp (-(1 / (2 * s) + 1 / (2 * t)) * Z₂ +
            (heatDominationRate n s R + heatDominationRate n t R + 2 * (n : ℝ) ^ 2) * Z₁) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold x y w
        ring
      rw [← he]
      dsimp only [x, y, w]
      push_cast
      ring
    _ ≤ D z := by
      have hYoung (w : ℝ) : b * |w| ≤ (a / 2) * w ^ 2 + b ^ 2 / (2 * a) := by
        have h := sq_nonneg (a * |w| - b)
        have hSq : |w| ^ 2 = w ^ 2 := sq_abs _
        apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
        have he : 2 * a * (((a / 2) * w ^ 2) + b ^ 2 / (2 * a)) = a ^ 2 * w ^ 2 + b ^ 2 := by
          field_simp [ha.ne']
        rw [he]
        nlinarith only [h, congrArg (fun u => a ^ 2 * u) hSq]
      have he : -a * Z₂ + b * Z₁ ≤ ((n : ℝ) * (b ^ 2 / (2 * a))) + (-(a / 2)) * Z₂ := by
        have hg := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hYoung (z i))
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hg
        change b * Z₁ ≤ (a / 2) * Z₂ + (n : ℝ) * (b ^ 2 / (2 * a)) at hg
        linarith only [hg]
      calc
        _ ≤ C * Real.exp (((n : ℝ) * (b ^ 2 / (2 * a))) + (-(a / 2)) * Z₂) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
        _ = D z := by
          unfold D
          rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_add]
          ring

attribute [local irreducible] perturbEndpoint normalizedHeatKernel

/-- The normalized heat determinant composes against the squared
Vandermonde density even when either endpoint vector has repeated entries. -/
theorem normalizedHeatKernel_semigroup {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    (∫ z in strictChamber n, normalizedHeatKernel s x z * normalizedHeatKernel t z y *
      (Matrix.vandermonde z).det ^ 2) = normalizedHeatKernel (s + t) x y := by
  let x' := perturbEndpoint x
  let y' := perturbEndpoint y
  let R := max ‖x‖ ‖y‖ + (n : ℝ)
  have hR : 0 ≤ R := add_nonneg ((norm_nonneg x).trans (le_max_left _ _)) (Nat.cast_nonneg _)
  have hB (w : Fin n → ℝ) (h : ‖w‖ ≤ max ‖x‖ ‖y‖) (k : ℕ) : ‖perturbEndpoint w k‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hω : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
    have hV : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    have hV' : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hk])
    unfold perturbEndpoint
    change |w i + ((k : ℝ) + 1)⁻¹ * (i.val : ℝ)| ≤ R
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hV (Nat.cast_nonneg _))]
    exact add_le_add ((norm_le_pi_norm w i).trans h)
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) hV').trans hω)
  obtain ⟨D, hD, hBound⟩ := kernelProduct_integrable_bound (n := n) hs ht R
  let μ := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  let F (u v z : Fin n → ℝ) := normalizedHeatKernel s u z * normalizedHeatKernel t z v *
    (Matrix.vandermonde z).det ^ 2
  have hC (u v : Fin n → ℝ) : Continuous (F u v) := by
    unfold F
    exact (((continuous_normalizedHeatKernel_endpoints hs).comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_normalizedHeatKernel_endpoints ht).comp (continuous_id.prodMk continuous_const))).mul
      (continuous_vandermonde_det.pow _)
  have h' : Tendsto (fun k => ∫ z, F (x' k) (y' k) z ∂μ) atTop (𝓝 (∫ z, F x y z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence D
    · exact fun k => (hC _ _).measurable.aestronglyMeasurable
    · exact hD.restrict
    · exact fun k => ae_of_all μ (hBound _ _ (hB x (le_max_left _ _) k) (hB y (le_max_right _ _) k))
    · apply ae_of_all
      intro z
      have hX := tendsto_normalizedHeatKernel_endpoints hs (tendsto_perturbEndpoint x)
        (tendsto_const_nhds (x := z))
      have hY := tendsto_normalizedHeatKernel_endpoints ht (tendsto_const_nhds (x := z))
        (tendsto_perturbEndpoint y)
      exact (hX.mul hY).mul_const _
  have hI (k : ℕ) : (∫ z, F (x' k) (y' k) z ∂μ) = normalizedHeatKernel (s + t) (x' k) (y' k) :=
    integral_strictChamber_normalizedHeatKernel hs ht (strictMono_perturbEndpoint hx k) (strictMono_perturbEndpoint hy k)
  have h'K : Tendsto (fun k => normalizedHeatKernel (s + t) (x' k) (y' k)) atTop
      (𝓝 (∫ z, F x y z ∂μ)) := h'.congr hI
  have hK : Tendsto (fun k => normalizedHeatKernel (s + t) (x' k) (y' k)) atTop
      (𝓝 (normalizedHeatKernel (s + t) x y)) :=
    tendsto_normalizedHeatKernel_endpoints (add_pos hs ht)
      (tendsto_perturbEndpoint x) (tendsto_perturbEndpoint y)
  exact tendsto_nhds_unique h'K hK

end

end SixVertexJams.Dyson
