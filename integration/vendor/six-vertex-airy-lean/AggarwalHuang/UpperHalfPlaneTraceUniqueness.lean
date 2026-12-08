import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniqueness of holomorphic functions from their imaginary boundary trace
-/

namespace AggarwalHuang

open Bornology Filter Set
open scoped Topology ComplexConjugate

private theorem im_nonpos_of_zero_boundary
    {f : ℂ → ℂ} {p : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f {z | 0 < z.im}) (hp : Continuous p)
    (hp_im : ∀ z : ℂ, 0 < z.im → p z = (f z).im) (hp_real : ∀ x : ℝ, p (x:ℂ) = 0)
    (hside : ∀ ε > (0:ℝ), ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R ≤ |z.re| → ‖f z‖ ≤ ε)
    (htop : ∀ ε > (0:ℝ), ∃ H : ℝ, ∀ z : ℂ, 0 < z.im → H ≤ z.im → ‖f z‖ ≤ ε)
    {z : ℂ} (hz : 0 < z.im) : (f z).im ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨R₀,hR₀⟩ := hside ε hε
  obtain ⟨H₀,hH₀⟩ := htop ε hε
  let R := max R₀ (|z.re|+1)
  let H := max H₀ (z.im+1)
  have hR : 0 < R := (by positivity : 0 < |z.re|+1).trans_le (le_max_right _ _)
  have hzR : |z.re| < R := (lt_add_one _).trans_le (le_max_right _ _)
  have hzH : z.im < H := (lt_add_one _).trans_le (le_max_right _ _)
  let K := Icc (-R) R ×ℂ Icc (0:ℝ) H
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨η,hη,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hp.continuousOn) ε hε
  let b := min (η/2) (z.im/2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbη : b < η := (min_le_left _ _).trans_lt (by linarith only [hη])
  have hbz : b < z.im := (min_le_right _ _).trans_lt (by linarith only [hz])
  have hbH : b < H := hbz.trans hzH
  let U := Ioo (-R) R ×ℂ Ioo b H
  let g (w : ℂ) : ℂ := Complex.exp (-Complex.I*f w)
  have hn (w : ℂ) : ‖g w‖ = Real.exp ((f w).im) := by
    simp [g,Complex.norm_exp,Complex.mul_re]
  have hClosure : closure U = Icc (-R) R ×ℂ Icc b H := by
    dsimp only [U]
    rw [Complex.closure_reProdIm,closure_Ioo (neg_lt_self hR).ne,closure_Ioo hbH.ne]
  have hCl : closure U ⊆ {w : ℂ | 0 < w.im} := by
    rw [hClosure]
    exact fun _ hw => hb.trans_le hw.2.1
  have hdg : DiffContOnCl ℂ g U := by
    have hD : DifferentiableOn ℂ g {w : ℂ | 0 < w.im} := (hd.const_mul _).cexp
    exact ⟨hD.mono (subset_closure.trans hCl),hD.continuousOn.mono hCl⟩
  have hBd : ∀ w ∈ frontier U, ‖g w‖ ≤ Real.exp ε := by
    intro w hw
    have hwCl := frontier_subset_closure hw
    have hwi := hCl hwCl
    rw [hClosure] at hwCl
    rw [hn,Real.exp_le_exp]
    dsimp only [U] at hw
    rw [Complex.frontier_reProdIm,closure_Ioo (neg_lt_self hR).ne,frontier_Ioo hbH,
      closure_Ioo hbH.ne,frontier_Ioo (neg_lt_self hR)] at hw
    rcases hw with hl | hv
    · rcases hl.2 with hB | hTop
      · change w.im = b at hB
        have hwK : w ∈ K := ⟨hwCl.1,hwi.le,hwCl.2.2⟩
        have hwReK : (w.re:ℂ) ∈ K := by
          refine ⟨?_,?_⟩
          · change (w.re : ℂ).re ∈ Icc (-R) R
            rw [Complex.ofReal_re]
            exact hwCl.1
          · change (0:ℝ) ≤ (w.re:ℂ).im ∧ (w.re:ℂ).im ≤ H
            simp only [Complex.ofReal_im,le_refl,true_and]
            exact (hz.trans hzH).le
        have hwDist : dist w (w.re:ℂ) < η := by
          have he : w-(w.re:ℂ) = (w.im:ℂ)*Complex.I := by
            apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
          rw [dist_eq_norm,he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hwi.le]
          change w.im < η
          rwa [hB]
        have ht := hU w hwK (w.re:ℂ) hwReK hwDist
        rw [hp_im w hwi,hp_real,Real.dist_eq,sub_zero] at ht
        exact (le_abs_self _).trans ht.le
      · change w.im = H at hTop
        exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
          (hH₀ w hwi ((le_max_left _ _).trans_eq hTop.symm)))
    · have hV : |w.re| = R := (abs_eq hR.le).mpr hv.1.symm
      exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
        (hR₀ w hwi ((le_max_left _ _).trans_eq hV.symm)))
  have hzU : z ∈ U := ⟨abs_lt.mp hzR,hbz,hzH⟩
  have hMax := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)) hdg hBd (subset_closure hzU)
  rw [hn,Real.exp_le_exp] at hMax
  exact hMax

theorem eq_zero_of_holomorphic_imaginaryTrace_eq_zero
    {f : ℂ → ℂ} {p : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f {z | 0 < z.im}) (hp : Continuous p)
    (hp_im : ∀ z : ℂ, 0 < z.im → p z = (f z).im) (hp_real : ∀ x : ℝ, p (x:ℂ) = 0)
    (hside : ∀ ε > (0:ℝ), ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R ≤ |z.re| → ‖f z‖ ≤ ε)
    (htop : ∀ ε > (0:ℝ), ∃ H : ℝ, ∀ z : ℂ, 0 < z.im → H ≤ z.im → ‖f z‖ ≤ ε)
    {z : ℂ} (hz : 0 < z.im) : f z = 0 := by
  let U : Set ℂ := {w | 0 < w.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hzU : z ∈ U := hz
  have hIm (w : ℂ) (hw : w ∈ U) : (f w).im = 0 := by
    have h := im_nonpos_of_zero_boundary hd hp hp_im hp_real hside htop hw
    have hN : (- f w).im ≤ 0 := by
      apply im_nonpos_of_zero_boundary hd.neg hp.neg
        (fun ζ hζ => by simpa using congrArg Neg.neg (hp_im ζ hζ))
        (fun x => by simp [hp_real])
      · simpa only [Pi.neg_apply,norm_neg] using hside
      · simpa only [Pi.neg_apply,norm_neg] using htop
      · exact hw
    exact le_antisymm h (neg_nonpos.mp (by simpa using hN))
  let g (w : ℂ) : ℂ := Complex.exp (-Complex.I*f w)
  have hdg : DifferentiableOn ℂ g U := (hd.const_mul _).cexp
  have hn (w : ℂ) (hw : w ∈ U) : ‖g w‖ = 1 := by
    simp [g,Complex.norm_exp,Complex.mul_re,hIm w hw]
  have hC : EqOn g (fun _ => g z) U :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hdg hzU
      (fun w hw => by change ‖g w‖ ≤ ‖g z‖; rw [hn _ hw,hn _ hzU])
  have hD : EqOn (deriv f) (fun _ => 0) U := by
    intro w hw
    have hN : ∀ᶠ ζ in 𝓝 w, ζ ∈ U := ho.mem_nhds hw
    have hE : g =ᶠ[𝓝 w] (fun _ => g z) := hN.mono fun ζ hζ => hC hζ
    have hf := ((hd w hw).differentiableAt (ho.mem_nhds hw)).hasDerivAt
    have hg := (hf.const_mul (-Complex.I)).cexp
    have he : deriv g w = 0 := by rw [hE.deriv_eq,deriv_const]
    rw [hg.deriv] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _))).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  have hConst (w : ℂ) (hw : w ∈ U) : f w = f z :=
    ho.is_const_of_deriv_eq_zero hc hd hD hw hzU
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  obtain ⟨H,hH⟩ := htop ε hε
  let w : ℂ := (max H 1:ℝ)*Complex.I
  have hW : w.im = max H 1 := by simp [w,Complex.mul_im]
  have hw : 0 < w.im := by rw [hW]; exact zero_lt_one.trans_le (le_max_right _ _)
  rw [← hConst w hw]
  exact hH w hw (by rw [hW]; exact le_max_left _ _)

end AggarwalHuang
