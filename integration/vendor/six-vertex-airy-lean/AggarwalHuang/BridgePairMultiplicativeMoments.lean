import AggarwalHuang.BridgePairDensity
import AggarwalHuang.DeformedDysonWeightedCount

/-!
# Exact bounded multiplicative moments for the actual bridge marginal
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

private def bridgeWeightedPairDet {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ)
    (w : ℝ → ℝ) (z : Fin n → ℝ) : ℝ :=
  (heatMatrix t x z).det*(Matrix.of fun i j => heatDensity u (y i-z j)*w (z j)).det

private theorem bridgeWeightedPairDet_eq {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ)
    (w : ℝ → ℝ) (z : Fin n → ℝ) :
    bridgeWeightedPairDet t u x y w z =
      (heatMatrix t x z).det*(heatMatrix u z y).det*(∏ j,w (z j)) := by
  let B := (heatMatrix u z y).transpose
  let W := Matrix.diagonal (fun j : Fin n => w (z j))
  have hB : (Matrix.of fun i j => heatDensity u (y i-z j)*w (z j))=B*W := by
    ext i j
    simp [B,W,heatMatrix,Matrix.mul_diagonal]
  rw [bridgeWeightedPairDet,hB,Matrix.det_mul]
  simp only [B,W,Matrix.det_transpose,Matrix.det_diagonal]
  ring

private theorem bridgeWeightedPairDet_perm {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ)
    (w : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    bridgeWeightedPairDet t u x y w (z ∘ σ)=bridgeWeightedPairDet t u x y w z := by
  let A := heatMatrix t x z
  let B := Matrix.of fun i j => heatDensity u (y i-z j)*w (z j)
  change (A.submatrix id σ).det*(B.submatrix id σ).det=A.det*B.det
  rw [Matrix.det_permute',Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Andreief's identity gives the exact generating determinant for any
bounded measurable particle weight under the actual bridge marginal. -/
theorem integral_prod_dysonBridgeMarginalMeasure
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y)
    {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hW : ∀ z, ‖w z‖ ≤ B) :
    (∫ z,(∏ j,w (z j)) ∂dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩) =
      (Matrix.of fun i j : Fin n => ∫ z,heatDensity t (z-x i)*(heatDensity u (y j-z)*w z)).det/
        (heatMatrix (t+u) x y).det := by
  let P := bridgeWeightedPairDet t u x y w
  let A (i : Fin n) (z : ℝ) := heatDensity t (z-x i)
  let C (j : Fin n) (z : ℝ) := heatDensity u (y j-z)*w z
  have hAB (i j : Fin n) : Integrable (fun z => A i z*C j z) volume := by
    let f := fun z => heatDensity t (z-x i)*heatDensity u (y j-z)
    have hf : Integrable f volume := integrable_heatDensity_mul t u _ _ ht hu
    have hBp : 0 ≤ B := (norm_nonneg (w 0)).trans (hW 0)
    have hMeas : AEStronglyMeasurable (fun z => f z*w z) volume :=
      hf.aestronglyMeasurable.mul hw.aestronglyMeasurable
    have hI := (hf.mul_const B).mono hMeas (ae_of_all _ fun z => by
      simp only [norm_mul,Real.norm_of_nonneg hBp]
      exact mul_le_mul_of_nonneg_left (hW z) (norm_nonneg _))
    simpa only [f,mul_assoc] using hI
  have hPV : Integrable P volume := by
    rw [volume_pi]
    exact integrable_evalDet_mul_evalDet A C volume hAB
  have hI : (∫ z,P z)=(n.factorial:ℝ)*(Matrix.of fun i j => ∫ z,A i z*C j z).det := by
    rw [volume_pi]
    change (∫ z,(Matrix.of fun i j => A i (z j)).det*(Matrix.of fun i j => C i (z j)).det
      ∂Measure.pi fun _ : Fin n => volume)=_
    rw [integral_evalDet_mul_evalDet A C volume hAB,Fintype.card_fin]
  have hChamber : (∫ z in strictChamber n,P z)=(Matrix.of fun i j => ∫ z,A i z*C j z).det := by
    have h := (integral_eq_factorial_mul_integral_strictChamber P hPV
      (bridgeWeightedPairDet_perm t u x y w) (fun z hz => by
        simp only [Function.Injective] at hz
        push_neg at hz
        obtain ⟨i,j,hEq,hNe⟩ := hz
        unfold P bridgeWeightedPairDet
        rw [Matrix.det_zero_of_column_eq hNe (fun _ => by simp only [heatMatrix,hEq]),zero_mul])).symm.trans hI
    exact mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n) h
  rw [dysonBridgeMarginalMeasure_eq_heatPairDensity ht hu hx hy]
  have hD : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal
      ((heatMatrix t x z).det*(heatMatrix u z y).det/(heatMatrix (t+u) x y).det)) := by
    apply Measurable.ennreal_ofReal
    unfold heatMatrix heatDensity
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = (∫ z in strictChamber n,P z)/(heatMatrix (t+u) x y).det := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
      have hPos : 0 ≤ (heatMatrix t x z).det*(heatMatrix u z y).det/(heatMatrix (t+u) x y).det :=
        div_nonneg (mul_nonneg (det_heatMatrix_pos ht hx hz).le (det_heatMatrix_pos hu hz hy).le)
          (det_heatMatrix_pos (add_pos ht hu) hx hy).le
      rw [ENNReal.toReal_ofReal hPos,smul_eq_mul]
      dsimp only [P]
      rw [bridgeWeightedPairDet_eq]
      ring
    _ = _ := by rw [hChamber]

end
end AggarwalHuang
