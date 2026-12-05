module

public import HalfSpaceKPZ.Polymer.ACQGammaContourBounds
import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief

/-! # Andréief’s identity for the finite row-node Mellin matrix -/

public section

open Finset Real MeasureTheory Matrix

namespace HalfSpaceKPZ.Polymer

/-- The two Cauchy determinants and the product of Mellin factors in the
finite row-node Andréief expansion. -/
@[expose] noncomputable def logGammaCauchyIntegrand {d : ℕ} (α ν : Fin d → ℝ) (r s : ℝ)
    (y : Fin d → ℝ) : ℂ :=
  let w (j : Fin d) := (s:ℂ)+(y j:ℂ)*Complex.I
  (Matrix.of fun i j ↦ (w j-(α i:ℂ))⁻¹).det *
    (Matrix.of fun i j ↦ (π:ℂ)/Complex.sin ((π:ℂ)*((α i:ℂ)-w j))).det *
    ∏ j, logGammaMellinFactor α ν r (w j)

/-- The normalized matrix on the left contour equals its Andréief
integral. The entries are absolutely integrable on the specified strip. -/
theorem logGammaFixedNodeMatrix_det_eq_integral_cauchy {n : ℕ} (α ν : Fin (n+1) → ℝ)
    (r : ℝ) {a b l u : ℝ} (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u) :
    (logGammaFixedNodeMatrix α ν r a).det =
      ((((n+1).factorial:ℕ):ℂ)*∏ i, ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r i (α i:ℂ))⁻¹ *
        ∫ y, logGammaCauchyIntegrand α ν r a y := by
  let D := Fin (n+1)
  let w (y : ℝ) := (a:ℂ)+(y:ℂ)*Complex.I
  let f (i : D) (y : ℝ) := logGammaMellinFactor α ν r (w y)*(w y-(α i:ℂ))⁻¹
  let g (i : D) (y : ℝ) := (π:ℂ)/Complex.sin ((π:ℂ)*((α i:ℂ)-w y))
  let c (i : D) := ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r i (α i:ℂ)
  let M : Matrix D D ℂ := Matrix.of fun i j ↦ ∫ y, g i y*f j y
  have hEq (i j : D) (y : ℝ) : g i y*f j y = logGammaFixedNodeEntry α ν r i j (w y) := by
    have hW : (w y).re = a := by simp [w,Complex.add_re,Complex.mul_re]
    have hn : w y ≠ (α i:ℂ) := by
      intro h
      have he := congrArg Complex.re h
      rw [hW,Complex.ofReal_re] at he
      exact (hleft i).ne he
    unfold f g logGammaFixedNodeEntry
    rw [← mul_assoc,logGammaMellinFactor_mul_sine_eq α ν r i (by simpa only [hW] using ha i) hn,
      div_eq_mul_inv]
  have hfg (i j : D) : Integrable (fun y ↦ f i y*g j y) := by
    simp_rw [mul_comm (f i _),hEq]
    exact (logGammaFixedNodeEntry_integrable_and_shift_of_strip α ν r j i
      (hleft i) (hright i) hl ha hν hα).1
  have hM : logGammaFixedNodeMatrix α ν r a = Matrix.of fun i j ↦ (c i)⁻¹*M i j := by
    ext i j
    simp only [logGammaFixedNodeMatrix,Matrix.of_apply,M,hEq,w,c,div_eq_mul_inv,mul_comm]
  have hMdet := Matrix.det_mul_column (fun i ↦ (c i)⁻¹) M
  rw [hM,hMdet,prod_inv_distrib]
  have hA := integral_det_mul_det_pi (volume : Measure ℝ) f g hfg
  change (∫ y : D → ℝ, (Matrix.of fun i j ↦ f i (y j)).det * (Matrix.of fun i j ↦ g i (y j)).det
      ∂(Measure.pi fun _ ↦ volume)) = ((Nat.factorial (Fintype.card D):ℕ):ℂ)*M.det at hA
  rw [← volume_pi,show Fintype.card D = n+1 by simp [D]] at hA
  have hPoint (y : D → ℝ) : (Matrix.of fun i j ↦ f i (y j)).det *
      (Matrix.of fun i j ↦ g i (y j)).det = logGammaCauchyIntegrand α ν r a y := by
    unfold logGammaCauchyIntegrand f g w
    have hdet := Matrix.det_mul_row (fun j : D ↦ logGammaMellinFactor α ν r ((a:ℂ)+(y j:ℂ)*Complex.I))
      (Matrix.of fun i j : D ↦ (((a:ℂ)+(y j:ℂ)*Complex.I)-(α i:ℂ))⁻¹)
    simp only [Matrix.of_apply] at hdet
    rw [hdet]
    ring
  simp_rw [hPoint] at hA
  rw [hA]
  have hFact : (((n+1).factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  change (∏ i, c i)⁻¹*M.det = _ 
  rw [show (∏ i, ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r i (α i:ℂ)) = ∏ i, c i from rfl,
    mul_inv]
  calc
    _ = (((((n+1).factorial:ℕ):ℂ)⁻¹)*(((n+1).factorial:ℕ):ℂ)) *
        ((∏ i, c i)⁻¹*M.det) := by rw [inv_mul_cancel₀ hFact,one_mul]
    _ = _ := by ring

end HalfSpaceKPZ.Polymer
