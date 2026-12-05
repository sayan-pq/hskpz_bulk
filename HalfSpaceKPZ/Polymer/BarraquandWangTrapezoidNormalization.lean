module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidDensity
public import HalfSpaceKPZ.Polymer.BarraquandWangFiniteSpectral

/-! # Exact finite trapezoid normalization -/

noncomputable section

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The input Gamma product and diagonal rescaling in the actual trapezoid
combine with its alternating-type correction to give the physical
normalization relative to the original rectangular Gamma product. -/
theorem bwTrapezoid_input_normalization {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (θ α : ℝ) :
    let n := (T-m).toNat
    let r := (T+m).toNat
    ((∏ p : GRSKTrapezoidLowerIndex T m,
      grskSymmetricScale p.val ^ grskSymmetricShape θ α p.val / Real.Gamma (grskSymmetricShape θ α p.val):ℝ):ℂ) *
      Complex.exp ((2*α*(((n+1)/2:ℕ):ℝ)*log 2:ℝ):ℂ) =
        bwGammaNormalization r n θ α * bwTrapezoidProfileNormalization n θ α := by
  intro n r
  let E₁ := grskTrapezoidLowerEquivSites T m
  let E₂ := wallTailTrapezoidEquivRectangle hm hT
  let E₃ := wallTailRectangleCoordinates (T := T) (m := m)
    (sub_nonneg.mpr hT) (by omega)
  let E : GRSKTrapezoidLowerIndex T m ≃ (Fin (r+1) × Fin (n+1)) := (E₁.trans E₂).trans E₃.symm
  have hd (p : GRSKTrapezoidLowerIndex T m) : (E p).1.val = 0 ↔ p.val.val.1 = p.val.val.2 := by
    have h := wallTailTrapezoidEquivRectangle_bottom_iff hm hT (E₁ p)
    have hC : (E₃ (E p)).val.2 = ((E p).1.val:ℤ) := rfl
    have hE : E₃ (E p) = E₂ (E₁ p) := E₃.apply_symm_apply _
    rw [hE] at hC
    rw [hC,Int.natCast_eq_zero] at h
    have hp : (p.val.val.2.val:ℤ) ≤ p.val.val.1.val := by exact_mod_cast p.val.property
    rw [h]
    change (max (p.val.val.1.val:ℤ) p.val.val.2.val =
      min (p.val.val.1.val:ℤ) p.val.val.2.val) ↔ p.val.val.1 = p.val.val.2
    simp only [max_eq_left hp,min_eq_right hp,Int.ofNat_inj,Fin.ext_iff]
  let q (i : Fin (r+1)) : ℝ :=
    if i.val = 0 then (1/2:ℝ)^(θ+α)/Real.Gamma (θ+α) else (Real.Gamma (2*θ))⁻¹
  have he :
      (∏ p : GRSKTrapezoidLowerIndex T m,
        grskSymmetricScale p.val ^ grskSymmetricShape θ α p.val / Real.Gamma (grskSymmetricShape θ α p.val)) =
        ∏ i : Fin (r+1) × Fin (n+1), q i.1 := by
    apply Fintype.prod_equiv E
    intro p
    unfold q grskSymmetricScale grskSymmetricShape
    simp only [hd p]
    split_ifs <;> simp [one_div]
  rw [he,Fintype.prod_prod_type,Fin.prod_univ_succ]
  simp only [q,Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,prod_const,card_univ,
    Fintype.card_fin,← pow_mul,div_pow,inv_pow]
  rw [Nat.mul_comm (n+1) r]
  have hPow :
      (((1/2:ℝ)^(θ+α):ℝ)^(n+1):ℝ) = exp (-(n+1:ℝ)*(θ+α)*log 2) := by
    rw [← rpow_mul_natCast (by norm_num : 0 ≤ (1/2:ℝ)),rpow_def_of_pos (by norm_num : 0 < (1/2:ℝ)),
      one_div,log_inv]
    congr 1
    push_cast
    ring
  rw [hPow]
  unfold bwGammaNormalization bwTrapezoidProfileNormalization
  push_cast
  have hGa := Complex.Gamma_ofReal (θ+α)
  have hGb := Complex.Gamma_ofReal (2*θ)
  push_cast at hGa hGb
  rw [hGa,hGb]
  rw [div_eq_mul_inv, mul_inv]
  calc
    _ = ((↑(Gamma (θ + α)) ^ (n+1))⁻¹ * (↑(Gamma (2*θ)) ^ (r*(n+1)))⁻¹) *
      (Complex.exp ((-(n+1:ℝ)*(θ+α)*log 2:ℝ):ℂ) *
        Complex.exp ((2*α*(((n+1)/2:ℕ):ℝ)*log 2:ℝ):ℂ)) := by
          push_cast
          ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

end HalfSpaceKPZ.Polymer
