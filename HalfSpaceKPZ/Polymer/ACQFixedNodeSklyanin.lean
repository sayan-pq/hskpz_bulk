module

public import HalfSpaceKPZ.Polymer.ACQCauchyGammaProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The exact Sklyanin integral of the finite row-node determinant -/

public section

open Finset Matrix Real MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The normalization common to the row-node and Sklyanin expressions. -/
@[expose] noncomputable def logGammaNodeNormalization {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) : ℂ :=
    Complex.exp ((log r:ℂ)*(∑ i, (α i:ℂ)))*
      ∏ i, ∏ j, Complex.Gamma ((ν j:ℂ)-(α i:ℂ))

/-- The Sklyanin expression with the spectral variable on the left of
every row node. -/
@[expose] noncomputable def logGammaNodeSklyaninIntegral (n : ℕ) (α ν : Fin (n+1) → ℝ) (r a : ℝ) : ℂ :=
  (logGammaNodeNormalization α ν r)⁻¹ *
    ∫ ξ : Fin (n+1) → ℝ,
      logGammaLeftProduct α ν r (fun i ↦ (a:ℂ)+(ξ i:ℂ)*Complex.I) ∂whittakerSklyaninMeasure n

private theorem prod_logGammaResidueProfile_nodes {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) :
    (∏ i, logGammaResidueProfile α ν r i (α i:ℂ)) =
      logGammaNodeNormalization α ν r * ∏ i, ∏ j ∈ univ.erase i,
        (Complex.Gamma ((α i:ℂ)-(α j:ℂ)))⁻¹ := by
  unfold logGammaResidueProfile logGammaNodeNormalization
  simp only [add_sub_cancel_right,Complex.Gamma_one,one_mul]
  rw [prod_mul_distrib,prod_mul_distrib,← Complex.exp_sum,← mul_sum]

/-- The finite row-node determinant is the Sklyanin integral on the
left contour. -/
theorem logGammaFixedNodeMatrix_det_eq_sklyanin {n : ℕ} (α ν : Fin (n+1) → ℝ)
    (r : ℝ) {a b l u : ℝ} (hαinj : Function.Injective α) (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u) :
    (logGammaFixedNodeMatrix α ν r a).det = logGammaNodeSklyaninIntegral n α ν r a := by
  let D := Fin (n+1)
  let P (ξ : D → ℝ) : ℝ := ∏ p : D × D, if p.1 = p.2 then 1 else
    ‖Complex.Gamma (((ξ p.1-ξ p.2:ℝ):ℂ)*Complex.I)‖⁻¹
  let L (ξ : D → ℝ) := logGammaLeftProduct α ν r (fun i ↦ (a:ℂ)+(ξ i:ℂ)*Complex.I)
  let R := ∏ i, ∏ j ∈ univ.erase i, (Complex.Gamma ((α i:ℂ)-(α j:ℂ)))⁻¹
  let N := logGammaNodeNormalization α ν r
  let B : ℝ := (2*π)^(n+1)*(((n+1).factorial:ℕ):ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hP (ξ : D → ℝ) : 0 ≤ P ξ := by
    apply prod_nonneg
    intro p _
    split <;> positivity
  have hRad : R ≠ 0 := by
    have hh : (∏ i, logGammaResidueProfile α ν r i (α i:ℂ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ ↦ logGammaResidueProfile_node_ne_zero α ν r i hαinj
        (fun k ↦ by linarith [(hν k).1,hright i]) (fun k ↦ (ha k).trans (hleft i))
    rw [prod_logGammaResidueProfile_nodes] at hh
    exact right_ne_zero_of_mul hh
  have hPoint (ξ : D → ℝ) : logGammaCauchyIntegrand α ν r a ξ = R*((P ξ:ℂ)*L ξ) := by
    rw [logGammaCauchyIntegrand_eq_leftProduct α ν r a hαinj (fun j ↦ ⟨ha j,hleft j⟩)]
    rw [gammaSinePairProduct_real_nodes α hαinj (fun i j ↦ by linarith [ha i,hleft j]),
      gammaSinePairProduct_vertical]
    change _ * ((-(π:ℂ))^(spectrumPairs (n+1)).card*R) *
      ((-(π:ℂ))^(spectrumPairs (n+1)).card*(P ξ:ℂ)) *
      (L ξ/(-(π:ℂ))^((n+1)*(n+1))) = _
    let k := (spectrumPairs (n+1)).card
    have hK : n+1+k+k = (n+1)*(n+1) := by
      have h := two_mul_card_spectrumPairs (n+1)
      change 2*k = (n+1)*(n+1-1) at h
      rw [Nat.add_sub_cancel] at h
      rw [Nat.mul_succ]
      omega
    calc
      _ = ((-(π:ℂ))^(n+1+k+k)/(-(π:ℂ))^((n+1)*(n+1))) *
          (R*((P ξ:ℂ)*L ξ)) := by rw [pow_add,pow_add]; ring
      _ = _ := by rw [hK,div_self (pow_ne_zero _ (neg_ne_zero.mpr
          (Complex.ofReal_ne_zero.mpr pi_ne_zero))),one_mul]
  have mP : Measurable (fun ξ : D → ℝ ↦ ENNReal.ofReal (P ξ/B)) := by
    have he (ξ : D → ℝ) := whittakerSklyanin_weight_vandermonde ξ
    simp_rw [show ∀ ξ : D → ℝ, P ξ = (Matrix.vandermonde ξ).det *
        (Matrix.vandermonde (fun i ↦ exp (2*π*ξ i))).det * exp (-π*(n:ℝ)*∑ i, ξ i) /
        (2*π)^(spectrumPairs (n+1)).card from he,Matrix.det_vandermonde]
    fun_prop
  have hμ : (∫ ξ : D → ℝ, L ξ ∂whittakerSklyaninMeasure n) =
      (B:ℂ)⁻¹*(∫ ξ : D → ℝ, (P ξ:ℂ)*L ξ) := by
    change (∫ ξ, L ξ ∂volume.withDensity fun ξ ↦ ENNReal.ofReal (P ξ/B)) = _
    rw [integral_withDensity_eq_integral_toReal_smul mP (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro ξ
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (hP ξ) hB.le),Complex.real_smul,Complex.ofReal_div]
    ring
  have hNorm :
      ((((n+1).factorial:ℕ):ℂ)*∏ i, ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r i (α i:ℂ)) =
        (B:ℂ)*N*R := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_logGammaResidueProfile_nodes]
    unfold B N
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
    ring
  rw [logGammaFixedNodeMatrix_det_eq_integral_cauchy α ν r hleft hright hl ha hν hα,hNorm]
  change ((B:ℂ)*N*R)⁻¹*(∫ ξ, logGammaCauchyIntegrand α ν r a ξ) = N⁻¹*(∫ ξ, L ξ ∂whittakerSklyaninMeasure n)
  simp_rw [hPoint]
  rw [integral_const_mul,hμ,mul_inv,mul_inv]
  calc
    _ = (R⁻¹*R)*(N⁻¹*((B:ℂ)⁻¹*(∫ ξ : D → ℝ, (P ξ:ℂ)*L ξ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hRad,one_mul]

/-- The exact finite identity-plus-contour matrix determinant. -/
theorem logGammaFixedNodeMatrix_det_one_add_eq_sklyanin {n : ℕ} (α ν : Fin (n+1) → ℝ)
    (r : ℝ) {a b l u : ℝ} (hαinj : Function.Injective α) (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u) :
    (1+logGammaFixedNodeMatrix α ν r b).det = logGammaNodeSklyaninIntegral n α ν r a := by
  rw [← logGammaFixedNodeMatrix_left_eq_one_add_right α ν r hαinj hleft hright hl ha hν hα]
  exact logGammaFixedNodeMatrix_det_eq_sklyanin α ν r hαinj hleft hright hl ha hν hα

end HalfSpaceKPZ.Polymer
