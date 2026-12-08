import SixVertexJams.WeylChamberIntegral
import SixVertexJams.KarlinMcGregorKernel

namespace SixVertexJams.Dyson

open Set Finset MeasureTheory Equiv Matrix
open scoped BigOperators

noncomputable section

private theorem heatMatrix_permute_columns {n : ℕ} (t : ℝ) (x z : Fin n → ℝ) (σ : Perm (Fin n)) :
    (heatMatrix t x (z ∘ σ)).det = (((Perm.sign σ : ℤ) : ℝ)) * (heatMatrix t x z).det :=
  Matrix.det_permute' σ (heatMatrix t x z)

private theorem vandermonde_permute_rows {n : ℕ} (z : Fin n → ℝ) (σ : Perm (Fin n)) :
    (Matrix.vandermonde (z ∘ σ)).det = (((Perm.sign σ : ℤ) : ℝ)) * (Matrix.vandermonde z).det :=
  Matrix.det_permute σ (Matrix.vandermonde z)

theorem integrable_heatDet_mul_vandermonde {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hInt : ∀ σ : Perm (Fin n), Integrable (fun z : Fin n → ℝ =>
      (∏ i, heatDensity t (z i - x (σ i))) * (Matrix.vandermonde z).det * f z) volume) :
    Integrable (fun z : Fin n → ℝ => (heatMatrix t x z).det * (Matrix.vandermonde z).det * f z) volume := by
  simp_rw [Matrix.det_apply', Finset.sum_mul]
  apply integrable_finsetSum
  intro σ _
  simp only [heatMatrix, mul_assoc]
  exact (hInt σ).const_mul (((Perm.sign σ : ℤ) : ℝ)) |>.congr (ae_of_all _ fun z => by
    dsimp only
    rw [Matrix.det_apply' (Matrix.vandermonde z)]
    ring)

set_option maxHeartbeats 1000000 in
/-- The heat determinant on one ordering chamber is the independent heat
kernel on full space when tested against a Vandermonde times a symmetric
function. The stated full-space integrability suffices for both sides. -/
theorem integral_strictChamber_heatDet_mul_vandermonde {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hSym : ∀ (σ : Perm (Fin n)) z, f (z ∘ σ) = f z)
    (hInt : Integrable (fun z : Fin n → ℝ =>
      (∏ i, heatDensity t (z i - x i)) * (Matrix.vandermonde z).det * f z) volume) :
    (∫ z in strictChamber n, (heatMatrix t x z).det * (Matrix.vandermonde z).det * f z) =
      ∫ z : Fin n → ℝ, (∏ i, heatDensity t (z i - x i)) * (Matrix.vandermonde z).det * f z := by
  classical
  let P (z : Fin n → ℝ) := (∏ i, heatDensity t (z i - x i)) * (Matrix.vandermonde z).det * f z
  let F (z : Fin n → ℝ) := (heatMatrix t x z).det * (Matrix.vandermonde z).det * f z
  let J (σ : Perm (Fin n)) := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm).symm
  have hJ (σ : Perm (Fin n)) (z : Fin n → ℝ) : J σ z = z ∘ σ.symm := rfl
  have hJP (σ : Perm (Fin n)) : MeasurePreserving (J σ) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm).symm
  have hF (z : Fin n → ℝ) : F z = ∑ σ : Perm (Fin n), P (J σ z) := by
    unfold F
    rw [Matrix.det_apply', Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hJ]
    have hProd : (∏ i, heatDensity t ((z ∘ σ.symm) i - x i)) =
        ∏ i, heatDensity t (z i - x (σ i)) := by
      rw [← Equiv.prod_comp σ (fun i => heatDensity t ((z ∘ σ.symm) i - x i))]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    unfold P
    rw [hProd, vandermonde_permute_rows, hSym, show Perm.sign σ.symm = Perm.sign σ by simp]
    simp only [heatMatrix]
    ring
  have hTerms (σ : Perm (Fin n)) : Integrable (fun z => P (J σ z)) volume :=
    ((hJP σ).integrable_comp_emb (J σ).measurableEmbedding).2 hInt
  have hFI : Integrable F volume := by
    rw [show F = fun z => ∑ σ : Perm (Fin n), P (J σ z) from funext hF]
    exact integrable_finsetSum _ (fun σ _ => hTerms σ)
  have hFull : (∫ z, F z) = (n.factorial : ℝ) * (∫ z, P z) := by
    simp_rw [hF]
    rw [integral_finsetSum _ (fun σ _ => hTerms σ)]
    have hEach (σ : Perm (Fin n)) : (∫ z, P (J σ z)) = ∫ z, P z := (hJP σ).integral_comp' _
    simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hFS (σ : Perm (Fin n)) (z : Fin n → ℝ) : F (z ∘ σ) = F z := by
    unfold F
    rw [heatMatrix_permute_columns, vandermonde_permute_rows, hSym]
    rcases Int.units_eq_one_or (Perm.sign σ) with he | he <;> simp [he]
  have hFC (z : Fin n → ℝ) (hz : ¬ Function.Injective z) : F z = 0 := by
    have hv : (Matrix.vandermonde z).det = 0 := by
      by_contra he
      exact hz (Matrix.det_vandermonde_ne_zero_iff.mp he)
    simp [F, hv]
  have hCh := integral_eq_factorial_mul_integral_strictChamber F hFI hFS hFC
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  exact hCh.symm.trans hFull

end

end SixVertexJams.Dyson
