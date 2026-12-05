module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonEntrance
import Mathlib.Data.Fin.Rev

/-! # Reflection and the diffusive exit determinant for coalescing ranks -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Time reversal of a Poisson gap determinant exchanges the consecutive
terminal block and the consecutive initial block, after reflecting the
spatial configuration. -/
theorem det_oyPoissonAtom_consecutiveEnd_reflect {m : ℕ} (r : ℝ≥0)
    (k : ℕ) (b : Fin m → ℕ) (hb : ∀ i, b i ≤ k+(m-1)) :
    (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((k+j.val:ℕ)-(b i:ℤ))).det =
      (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((k+(m-1)-b j.rev:ℕ)-(i.val:ℤ))).det := by
  let M := Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((k+j.val:ℕ)-(b i:ℤ))
  change M.det = _
  rw [← Matrix.det_transpose M,← Matrix.det_submatrix_equiv_self Fin.revPerm M.transpose]
  congr 1
  ext i j
  simp only [M,Matrix.submatrix_apply,Matrix.transpose_apply,Matrix.of_apply,Fin.revPerm_apply]
  congr 1
  have hi := i.isLt
  have hbj := hb j.rev
  have hRev : i.rev.val = m-(i.val+1) := rfl
  rw [hRev]
  omega

/-- A consecutive final block has the reflected Gaussian--Vandermonde
limit, with the same normalization as the consecutive initial block. -/
theorem tendsto_det_oyPoissonAtom_consecutiveEnd {m : ℕ} {u t x : ℝ}
    {k : ℕ → ℕ} {b : ℕ → Fin m → ℕ}
    (hut : u < t) (z : Fin m → ℝ)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hb : ∀ j, Tendsto (fun N : ℕ ↦ (b N j:ℝ)/N) atTop (𝓝 u))
    (hz : ∀ j, Tendsto (fun N : ℕ ↦ ((b N j:ℝ)-(N:ℝ)*u)/√(N:ℝ)) atTop (𝓝 (z j))) :
    Tendsto (fun N : ℕ ↦
      (∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val) *
        (Matrix.of fun i j : Fin m ↦ oyPoissonAtom (((N:ℝ)*(t-u)).toNNReal)
          ((k N+j.val:ℕ)-(b N i:ℤ))).det) atTop
      (𝓝 ((∏ i : Fin m, ((t-u)^i.val)⁻¹) * (Matrix.vandermonde fun i : Fin m ↦ x-z i.rev).det *
        (∏ j : Fin m, heatKernel (t-u).toNNReal (x-z j.rev)))) := by
  let c (N : ℕ) (j : Fin m) := k N+(m-1)-b N j.rev
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSqrt : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hInv := tendsto_inv_atTop_zero.comp hN
  have hInvS := tendsto_inv_atTop_zero.comp hSqrt
  have hOk : ∀ᶠ N : ℕ in atTop, ∀ j, b N j ≤ k N := by
    rw [eventually_all]
    intro j
    have hM : u < (t+u)/2 ∧ (t+u)/2 < t := by constructor <;> linarith
    filter_upwards [(hb j).eventually_lt_const hM.1,hk.eventually_const_lt hM.2,eventually_gt_atTop (0:ℕ)]
      with N hB hK hP
    exact_mod_cast ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hP)).mp (hB.trans hK)).le
  have hce (j : Fin m) : (fun N ↦ (c N j:ℝ)) =ᶠ[atTop] (fun N ↦ (k N:ℝ)+((m-1:ℕ):ℝ)-(b N j.rev:ℝ)) := by
    filter_upwards [hOk] with N hOk
    have hj : b N j.rev ≤ k N+(m-1) := (hOk _).trans (Nat.le_add_right _ _)
    simp only [c,Nat.cast_sub hj,Nat.cast_add]
  have hc₁ (j : Fin m) : Tendsto (fun N : ℕ ↦ (c N j:ℝ)/N) atTop (𝓝 (t-u)) := by
    have h := (hk.add (hInv.const_mul ((m-1:ℕ):ℝ))).sub (hb j.rev)
    simp only [mul_zero,add_zero,Function.comp_def] at h
    refine h.congr' ?_
    filter_upwards [hce j] with N he
    rw [he]
    ring
  have hc₂ (j : Fin m) : Tendsto (fun N : ℕ ↦ ((c N j:ℝ)-(N:ℝ)*(t-u))/√(N:ℝ)) atTop
      (𝓝 (x-z j.rev)) := by
    have h := (hx.add (hInvS.const_mul ((m-1:ℕ):ℝ))).sub (hz j.rev)
    simp only [mul_zero,add_zero,Function.comp_def] at h
    refine h.congr' ?_
    filter_upwards [hce j] with N he
    rw [he]
    ring
  refine (tendsto_det_oyPoissonAtom_consecutiveStart (b := c) (sub_pos.mpr hut)
    (fun i ↦ x-z i.rev) hc₁ hc₂).congr' ?_
  filter_upwards [hOk] with N hOk
  exact congrArg (_ * ·) (det_oyPoissonAtom_consecutiveEnd_reflect _ (k N) (b N)
    (fun i ↦ (hOk i).trans (Nat.le_add_right _ _))).symm

end HalfSpaceKPZ.Polymer
