module

public import HalfSpaceKPZ.Polymer.ACQInhomogeneousSquareLaplace
public import HalfSpaceKPZ.Polymer.ACQCircleNodeResidues
public import HalfSpaceKPZ.Polymer.FredholmProductSeries

/-! # The initial Mellin–Barnes circle Fredholm determinant -/

public section

open Finset Real Complex Metric MeasureTheory
open scoped Real

namespace HalfSpaceKPZ.Polymer

/-- The first factor of the circle Fredholm kernel. Its real-coordinate
normalizations are `dv/(2πi)` and `dy/(2π)`. -/
@[expose] noncomputable def circleLogGammaFactorA {d : ℕ} (α ν : Fin d → ℝ)
    (r b : ℝ) (c : ℂ) (R : ℝ) (t y : ℝ) : ℂ :=
  let q := circleMap c R t
  let w := (b:ℂ)+(y:ℂ)*Complex.I
  ((2*(π:ℂ))⁻¹*(2*(π:ℂ)*Complex.I)⁻¹)*deriv (circleMap c R) t *
    (((π:ℂ)/Complex.sin ((π:ℂ)*(q-w)))*logGammaMellinFactor α ν r w /
      logGammaMellinFactor α ν r q)

/-- The Cauchy factor of the circle Fredholm kernel. -/
@[expose] noncomputable def circleLogGammaFactorB (b : ℝ) (c : ℂ) (R : ℝ) (y t : ℝ) : ℂ :=
  ((b:ℂ)+(y:ℂ)*Complex.I-circleMap c R t)⁻¹

/-- Mellin–Barnes Fredholm kernel in real coordinates on the circle. -/
@[expose] noncomputable def circleLogGammaKernel {d : ℕ} (α ν : Fin d → ℝ) (r b : ℝ)
    (c : ℂ) (R : ℝ) (t t' : ℝ) : ℂ :=
  ∫ y : ℝ, circleLogGammaFactorA α ν r b c R t y*circleLogGammaFactorB b c R y t'

private theorem re_bounds_of_mem_closedBall {v c : ℂ} {R : ℝ} (h : v ∈ closedBall c R) :
    c.re-R ≤ v.re ∧ v.re ≤ c.re+R := by
  have hn : ‖v-c‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using h
  have hx := (Complex.abs_re_le_norm (v-c)).trans hn
  rw [Complex.sub_re,abs_le] at hx
  constructor <;> linarith [hx.1,hx.2]

/-- The circle Fredholm determinant reduces to the finite row-node
determinant and every coefficient above its rank vanishes. -/
theorem circleLogGammaFredholm_eq_fixedNodeDet_and_truncates_of_envelope (n : ℕ)
    (α ν : Fin (n+1) → ℝ) (r : ℝ) {a b l u : ℝ}
    (hαinj : Function.Injective α) (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hNode : ∀ j, (α j:ℂ) ∈ ball c R)
    (hc_lo : b-1 < c.re-R) (hc_hi : c.re+R < b) (hcα : ∀ k, α k-1 < c.re-R)
    (mA : Measurable (Function.uncurry (circleLogGammaFactorA α ν r b c R)))
    (D : ℝ → ℝ) (hD : Integrable D) (hD₀ : ∀ y, 0 ≤ D y)
    (hA : ∀ t y, ‖circleLogGammaFactorA α ν r b c R t y‖ ≤ D y) :
    (fredholmPlusDet (volume.restrict (Set.Ioc 0 (2*π))) (circleLogGammaKernel α ν r b c R) =
      (1+logGammaFixedNodeMatrix α ν r b).det) ∧
    ∀ k : ℕ, n+1 < k →
      fredholmPlusTerm (volume.restrict (Set.Ioc 0 (2*π))) (circleLogGammaKernel α ν r b c R) k = 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
  let A := circleLogGammaFactorA α ν r b c R
  let B := circleLogGammaFactorB b c R
  let w (y : ℝ) := (b:ℂ)+(y:ℂ)*Complex.I
  let C (i : Fin (n+1)) := ((2*π:ℝ):ℂ)*logGammaResidueProfile α ν r i (α i:ℂ)
  let f (i : Fin (n+1)) (y : ℝ) := (w y-(α i:ℂ))⁻¹
  let g (i : Fin (n+1)) (y : ℝ) := -logGammaResidueProfile α ν r i (w y)/C i
  have hw (y : ℝ) : (w y).re = b := by simp [w,Complex.add_re,Complex.mul_re]
  have hbν (k : Fin (n+1)) : b < ν k := by linarith [(hν k).1]
  have hc (t : ℝ) : (circleMap c R t).re ≤ c.re+R :=
    (re_bounds_of_mem_closedBall (sphere_subset_closedBall (circleMap_mem_sphere c hR.le t))).2
  have hDen (y t : ℝ) : b-(c.re+R) ≤ ‖w y-circleMap c R t‖ := by
    have h := Complex.abs_re_le_norm (w y-circleMap c R t)
    rw [Complex.sub_re,hw] at h
    exact (by linarith [hc t] : b-(c.re+R) ≤ b-(circleMap c R t).re).trans ((le_abs_self _).trans h)
  have hgap : 0 < b-(c.re+R) := sub_pos.mpr hc_hi
  have hB (y t : ℝ) : ‖B y t‖ ≤ (b-(c.re+R))⁻¹ := by
    unfold B circleLogGammaFactorB
    rw [norm_inv]
    exact inv_anti₀ hgap (hDen y t)
  have mB : Measurable (Function.uncurry B) := by
    unfold B circleLogGammaFactorB Function.uncurry
    have hQ : Continuous (fun p : ℝ × ℝ ↦ circleMap c R p.2) :=
      (continuous_circleMap c R).comp continuous_snd
    fun_prop
  have hFeature (i j : Fin (n+1)) (y : ℝ) :
      f j y*g i y = logGammaFixedNodeEntry α ν r i j (w y)/C i := by
    unfold f g logGammaFixedNodeEntry
    simp only [div_eq_mul_inv]
    ring
  have hfg (i j : Fin (n+1)) : Integrable (fun y ↦ f i y*g j y) := by
    simp_rw [hFeature,div_eq_mul_inv]
    exact (logGammaFixedNodeEntry_integrable_and_shift_of_strip α ν r j i
      (hleft i) (hright i) hl ha hν hα).2.1.mul_const _
  have hMat : finiteRankMatrix volume f g = logGammaFixedNodeMatrix α ν r b := by
    ext i j
    simp only [finiteRankMatrix,logGammaFixedNodeMatrix,Matrix.of_apply]
    simp_rw [mul_comm (g i _),hFeature,div_eq_mul_inv]
    rw [integral_mul_const]
  have hComp (y y' : ℝ) : (∫ t, B y t*A t y' ∂μ) = finiteRankKernel f g y y' := by
    let K := logGammaContourPair α ν r (w y') (w y)
    let m := (2*(π:ℂ))⁻¹
    let e := (2*(π:ℂ)*Complex.I)⁻¹
    have hEq (t : ℝ) : B y t*A t y' = (m*e)*(deriv (circleMap c R) t*K (circleMap c R t)) := by
      dsimp only [A,B,m,e,K,w,circleLogGammaFactorA,circleLogGammaFactorB,logGammaContourPair]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    have hRes := circleIntegral_logGammaContourPair α ν r hαinj hR hNode (w y') (w y)
      (fun v hv k ↦ ((re_bounds_of_mem_closedBall hv).2.trans_lt hc_hi).trans (hbν k))
      (fun v hv k ↦ (hcα k).trans_le (re_bounds_of_mem_closedBall hv).1)
      (fun v hv ↦ by
        rw [hw]
        have hZ := re_bounds_of_mem_closedBall hv
        exact ⟨hZ.2.trans_lt hc_hi,by linarith [hc_lo,hZ.1]⟩)
      (fun v hv ↦ by rw [hw]; exact (re_bounds_of_mem_closedBall hv).2.trans_lt hc_hi)
    change e*(∮ v in C(c,R), K v) = _ at hRes
    unfold μ
    rw [← intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
    simp_rw [hEq]
    rw [intervalIntegral.integral_const_mul,mul_assoc]
    change m*(e*(∮ v in C(c,R), K v)) = _
    rw [hRes,Finset.mul_sum]
    unfold finiteRankKernel
    apply Finset.sum_congr rfl
    intro i _
    have hEq' := logGammaMellinFactor_mul_sine_eq α ν r i
      (w := w y') (by rw [hw]; linarith [hright i])
      (fun h ↦ by have h' := congrArg Complex.re h; rw [hw,Complex.ofReal_re] at h'; exact (hright i).ne' h')
    rw [hEq']
    unfold f g C m
    simp only [div_eq_mul_inv,mul_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  constructor
  · change fredholmPlusDet μ (fun t t' ↦ ∫ y, A t y*B y t') = _
    rw [fredholmPlusDet_comp_eq_flip_of_envelope μ volume A B mA mB D hD hD₀
      (inv_nonneg.mpr hgap.le) hA hB]
    simp_rw [hComp]
    rw [fredholmPlusDet_finiteRankKernel volume f g hfg,hMat]
  · intro k hk
    change fredholmPlusTerm μ (fun t t' ↦ ∫ y, A t y*B y t') k = _
    rw [fredholmPlusTerm_comp_eq_flip_of_envelope μ volume A B mA mB D hD hD₀
      (inv_nonneg.mpr hgap.le) hA hB]
    simp_rw [hComp]
    exact fredholmPlusTerm_finiteRankKernel_eq_zero_of_card_lt volume f g hfg
      (by simpa only [Fintype.card_fin] using hk)

end HalfSpaceKPZ.Polymer
