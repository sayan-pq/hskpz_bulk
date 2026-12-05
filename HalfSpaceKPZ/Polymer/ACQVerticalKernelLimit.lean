module

public import HalfSpaceKPZ.Polymer.ACQVerticalGammaRatio
public import HalfSpaceKPZ.Polymer.ACQAiryDoubleContour
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Convergence of the square saddle weights on a fixed vertical line -/

public section

open Filter MeasureTheory Real Set
open scoped ComplexConjugate Topology

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def acqSquareLeftLine (v : ℝ) : ℂ := -1/4+(v:ℂ)*Complex.I

/-- The centered weight of the inclusive lattice square on the line left
of the critical point by one quarter. -/
@[expose] noncomputable def acqSquareLeftWeight (t : ℝ) (N : ℕ) (v : ℝ) : ℂ :=
  Complex.exp (-(t:ℂ)*acqSquareLeftLine v/24) *
    (acqSquareGammaRatio (√(N:ℝ)) (acqSquareLeftLine v))^(⌊t*(N:ℝ)/2⌋.toNat+1)

theorem tendsto_acqSquareLeftWeight {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    Tendsto (fun N ↦ acqSquareLeftWeight t N v) atTop
      (𝓝 (Complex.exp (-(t:ℂ)*(acqSquareLeftLine v)^3/6))) :=
  tendsto_centered_pow_squareSaddle_gammaRatio ht (z := fun _ ↦ acqSquareLeftLine v) tendsto_const_nhds

private theorem norm_acqSquareLeftWeight_eq {N : ℕ} (hN : 0 < N) (t v : ℝ) :
    ‖acqSquareLeftWeight t N v‖ = ‖acqSquareLeftWeight t N 0‖ *
      ‖acqVerticalGammaRatio (√(N:ℝ)+1/4) v‖^(⌊t*(N:ℝ)/2⌋.toNat+1) := by
  let r := √(N:ℝ)
  let m := ⌊t*(N:ℝ)/2⌋.toNat+1
  have hr : 0 < r := sqrt_pos_of_pos (Nat.cast_pos.mpr hN)
  have hExp (v : ℝ) : ‖Complex.exp (-(t:ℂ)*acqSquareLeftLine v/24)‖ = exp (t/96) := by
    rw [Complex.norm_exp]
    congr 1
    unfold acqSquareLeftLine
    norm_num [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im,Complex.neg_re,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  unfold acqSquareLeftWeight
  rw [norm_mul,norm_mul,norm_pow,norm_pow,hExp,hExp]
  change _ * ‖acqSquareGammaRatio r (-1/4+(v:ℂ)*Complex.I)‖^m =
    _ * ‖acqSquareGammaRatio r (-1/4+(↑(0:ℝ):ℂ)*Complex.I)‖^m * _
  rw [norm_acqSquareGammaRatio_left_eq hr,Complex.ofReal_zero,zero_mul,add_zero,mul_pow,mul_assoc]

/-- Uniform integrable domination holds on the full vertical line. The
constant in the quadratic denominator is explicit and positive for t > 0. -/
theorem eventually_norm_acqSquareLeftWeight_le {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ v : ℝ,
      ‖acqSquareLeftWeight t N v‖ ≤ C*(1+(t/128)*v^2)⁻¹ := by
  let r (N : ℕ) := √(N:ℝ)
  let m (N : ℕ) := ⌊t*(N:ℝ)/2⌋.toNat+1
  let Z := Complex.exp (-(t:ℂ)*(acqSquareLeftLine 0)^3/6)
  let C := ‖Z‖+1
  have hCentral : ∀ᶠ N in atTop, ‖acqSquareLeftWeight t N 0‖ ≤ C :=
    (tendsto_acqSquareLeftWeight ht.le 0).norm.eventually_le_const (by unfold C; linarith)
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge : ∀ᶠ N : ℕ in atTop, 16 ≤ t*(N:ℝ)/2 :=
    ((hN.const_mul_atTop ht).atTop_div_const two_pos).eventually_ge_atTop 16
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hCentral,hLarge,eventually_gt_atTop (0:ℕ)] with N hCN hL hN₀
  intro v
  let k := m N/8
  have hmPos : 0 ≤ t*(N:ℝ)/2 := by positivity
  have hm : t*(N:ℝ)/2 ≤ (m N:ℝ) := by
    have h := Int.lt_floor_add_one (t*(N:ℝ)/2)
    have he : (m N:ℝ) = (⌊t*(N:ℝ)/2⌋:ℝ)+1 := by
      unfold m
      have hF : ((⌊t*(N:ℝ)/2⌋.toNat:ℕ):ℝ) = (⌊t*(N:ℝ)/2⌋:ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hmPos)
      rw [Nat.cast_add,Nat.cast_one,hF]
    rw [he]
    exact h.le
  have hm16 : 16 ≤ m N := by exact_mod_cast hL.trans hm
  have hK : 8*k ≤ m N := by unfold k; omega
  have hK' : m N ≤ 16*k := by unfold k; omega
  have hK'' : t*(N:ℝ)/2 ≤ 16*(k:ℝ) := hm.trans (by exact_mod_cast hK')
  have hrSq : (r N)^2 = (N:ℝ) := sq_sqrt (Nat.cast_nonneg N)
  have hr : 1 ≤ r N := one_le_sqrt.mpr (by exact_mod_cast hN₀)
  have ha : (r N+1/4+1/2)^2 ≤ 4*(N:ℝ) := by
    rw [← hrSq]
    nlinarith [sq_nonneg (r N-1),mul_nonneg (show 0 ≤ r N-1 by linarith) (show 0 ≤ r N by linarith)]
  have hden : 0 < (r N+1/4+1/2)^2 := by have := hr; positivity
  have hc : t/128 ≤ (k:ℝ)/(r N+1/4+1/2)^2 := by
    apply (le_div_iff₀ hden).2
    have hp := mul_le_mul_of_nonneg_left ha (show 0 ≤ t/128 by positivity)
    nlinarith [hK'']
  have hNorm := norm_acqVerticalGammaRatio_pow_le (show 0 < r N+1/4 by have := hr; positivity) v hK
  let A := (1+(t/128)*v^2)⁻¹
  have ha₀ : 0 ≤ A := by unfold A; positivity
  have ha₁ : A ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hI : (1+(k:ℝ)*v^2/(r N+1/4+1/2)^2)⁻¹ ≤ A := by
    apply inv_anti₀ (by positivity)
    rw [mul_div_right_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg v)) 1
  have ha₂ : A^2 ≤ A := by rw [pow_two]; simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ ha₀
  have hf : ‖acqVerticalGammaRatio (r N+1/4) v‖^(m N) ≤ A :=
    hNorm.trans ((pow_le_pow_left₀ (by positivity) hI 2).trans ha₂)
  rw [norm_acqSquareLeftWeight_eq hN₀]
  exact mul_le_mul hCN hf (by positivity) (by unfold C; positivity)

theorem continuous_acqSquareLeftWeight (t : ℝ) (N : ℕ) : Continuous (acqSquareLeftWeight t N) := by
  let f := acqSquareLeftLine
  let r := √(N:ℝ)
  have hF : Continuous f := by unfold f acqSquareLeftLine; fun_prop
  have hRe (v : ℝ) : (f v).re = -1/4 := by
    unfold f acqSquareLeftLine
    norm_num [Complex.add_re,Complex.mul_re,Complex.I_re]
  let A (v : ℝ) := (r:ℂ)+1/2+f v
  let B (v : ℝ) := (r:ℂ)+1/2-f v
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hA₀ v : 0 < (A v).re := by
    simp only [A,Complex.add_re,Complex.ofReal_re,Complex.div_ofNat_re,Complex.one_re,hRe]
    have := sqrt_nonneg (N:ℝ)
    dsimp [r]
    linarith
  have hB₀ v : 0 < (B v).re := by
    simp only [B,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.div_ofNat_re,Complex.one_re,hRe]
    have := sqrt_nonneg (N:ℝ)
    dsimp [r]
    linarith
  have hG (D : ℝ → ℂ) (hD : Continuous D) (hD₀ : ∀ v, 0 < (D v).re) :
      Continuous (fun v ↦ Complex.Gamma (D v)) := by
    rw [continuous_iff_continuousAt]
    intro v
    have hp (m : ℕ) : D v ≠ -(m:ℂ) := by
      intro h
      have hv := hD₀ v
      rw [h,Complex.neg_re,Complex.natCast_re] at hv
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.continuousAt_Gamma _ hp).comp hD.continuousAt
  have h1 : Continuous (fun v ↦ -(t:ℂ)*f v/24) := by fun_prop
  have h2 : Continuous (fun v ↦ -2*f v*(log r:ℂ)) := by fun_prop
  exact (Complex.continuous_exp.comp h1).mul (((Complex.continuous_exp.comp h2).mul
    ((hG A hA hA₀).div (hG B hB hB₀) (fun _ ↦ Complex.Gamma_ne_zero_of_re_pos (hB₀ _)))).pow _)

theorem norm_acqSquareLeftExponential (κ x v : ℝ) :
    ‖Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine v)‖ = exp (-κ*x/4) := by
  rw [Complex.norm_exp]
  congr 1
  unfold acqSquareLeftLine
  norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_ofNat_re,
    Complex.div_ofNat_im,Complex.I_re,Complex.I_im]
  ring

/-- The single-contour factor in the square's straight-line kernel. -/
@[expose] noncomputable def acqSquareContourAi (κ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  κ*((∫ v : ℝ, Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine v) * acqSquareLeftWeight (2*κ^3) N v).re/(2*π))

theorem ofReal_acqSquareContourAi (κ : ℝ) (N : ℕ) (x : ℝ) :
    (acqSquareContourAi κ N x : ℂ) = (κ:ℂ)/(2*(π:ℂ)) *
      ∫ v : ℝ, Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine v)*acqSquareLeftWeight (2*κ^3) N v := by
  let f (v : ℝ) := Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine v)*acqSquareLeftWeight (2*κ^3) N v
  have he (v : ℝ) : conj (acqSquareLeftLine v) = acqSquareLeftLine (-v) := by
    simp only [acqSquareLeftLine,map_add,map_mul,map_div₀,map_neg,map_one,map_ofNat,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]
  have hΓ (z : ℂ) : conj (acqSquareGammaRatio (√(N:ℝ)) z) =
      acqSquareGammaRatio (√(N:ℝ)) (conj z) := by
    simp only [acqSquareGammaRatio,map_mul,map_neg,map_ofNat,map_div₀,map_add,map_sub,map_one,
      Complex.conj_ofReal,← Complex.exp_conj,← Complex.Gamma_conj]
  have hf (v : ℝ) : conj (f v) = f (-v) := by
    simp only [f,acqSquareLeftWeight,map_mul,← Complex.exp_conj,map_div₀,map_ofNat,map_pow,
      Complex.conj_ofReal,map_neg,hΓ,he]
  have hreal : ((∫ v, f v).re:ℂ) = ∫ v, f v := by
    apply Complex.conj_eq_iff_re.mp
    rw [← integral_conj]
    simp_rw [hf]
    simpa using Measure.integral_comp_mul_left f (-1)
  change ((κ*((∫ v, f v).re/(2*π)):ℝ):ℂ) = _
  push_cast
  rw [hreal]
  ring

theorem measurable_acqSquareContourAi (κ : ℝ) (N : ℕ) : Measurable (acqSquareContourAi κ N) := by
  let f (p : ℝ × ℝ) := Complex.exp ((κ:ℂ)*(p.2:ℂ)*acqSquareLeftLine p.1) * acqSquareLeftWeight (2*κ^3) N p.1
  have hline : Continuous acqSquareLeftLine := by unfold acqSquareLeftLine; fun_prop
  have hf : Continuous f := by
    unfold f
    exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      (hline.comp continuous_fst))).mul ((continuous_acqSquareLeftWeight _ _).comp continuous_fst)
  have mI : Measurable (fun x ↦ ∫ v : ℝ, f (v,x)) := hf.stronglyMeasurable.integral_prod_left'.measurable
  exact ((Complex.continuous_re.measurable.comp mI).div_const (2*π)).const_mul κ

private theorem integrable_acqSquareEnvelope {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ ↦ (1+c*v^2)⁻¹) := by
  have hi := integrable_inv_one_add_mul_sq (b := sqrt c) (sqrt_pos_of_pos hc).ne'
  simpa only [mul_pow,sq_sqrt hc.le,mul_comm c] using hi

/-- The common vertical decay bound makes the square weights integrable
along the saddle line for sufficiently large squares. -/
theorem eventually_integrable_acqSquareLeftWeight {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Integrable (acqSquareLeftWeight t N) := by
  obtain ⟨D,_,hDom⟩ := eventually_norm_acqSquareLeftWeight_le ht
  have hg := (integrable_acqSquareEnvelope (show 0 < t/128 by positivity)).const_mul D
  filter_upwards [hDom] with N hN
  exact hg.mono' (continuous_acqSquareLeftWeight t N).aestronglyMeasurable (ae_of_all _ hN)

theorem norm_acqSquareContourAi_le {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (x : ℝ) :
    ‖acqSquareContourAi κ N x‖ ≤
      (κ/(2*π)*(∫ v : ℝ, ‖acqSquareLeftWeight (2*κ^3) N v‖))*exp (-κ*x/4) := by
  let f (v : ℝ) := Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine v)*acqSquareLeftWeight (2*κ^3) N v
  have hb : ‖(∫ v, f v).re‖ ≤ exp (-κ*x/4)*(∫ v : ℝ, ‖acqSquareLeftWeight (2*κ^3) N v‖) := by
    calc
      _ ≤ ‖∫ v, f v‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ v, ‖f v‖ := norm_integral_le_integral_norm _
      _ = _ := by simp only [f,norm_mul,norm_acqSquareLeftExponential,integral_const_mul]
  change ‖κ*((∫ v, f v).re/(2*π))‖ ≤ _
  rw [norm_mul,norm_div,Real.norm_of_nonneg hκ.le,Real.norm_of_nonneg (mul_nonneg two_pos.le pi_pos.le)]
  calc
    _ ≤ κ*(exp (-κ*x/4)*(∫ v : ℝ, ‖acqSquareLeftWeight (2*κ^3) N v‖)/(2*π)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) hκ.le
    _ = _ := by ring

theorem eventually_norm_acqSquareContourAi_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ x : ℝ, ‖acqSquareContourAi κ N x‖ ≤ C*exp (-κ*x/4) := by
  let t := 2*κ^3
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨D,hD,hDom⟩ := eventually_norm_acqSquareLeftWeight_le ht
  let g (v : ℝ) := D*(1+(t/128)*v^2)⁻¹
  have hg : Integrable g := (integrable_acqSquareEnvelope (by positivity : 0 < t/128)).const_mul _
  have hg₀ v : 0 ≤ g v := by unfold g; positivity
  let C := κ/(2*π)*(∫ v, g v)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hκ.le (by positivity)) (integral_nonneg hg₀)
  refine ⟨C,hC,hDom.mono fun N hN x ↦ (norm_acqSquareContourAi_le hκ N x).trans ?_⟩
  have hI : Integrable (fun v ↦ ‖acqSquareLeftWeight t N v‖) :=
    hg.mono' (continuous_acqSquareLeftWeight t N).norm.aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hN v)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_mono hI hg hN) (by positivity)) (exp_nonneg _)

/-- Dominated convergence on the unbounded vertical line gives the Airy
function with its exact real normalization. -/
theorem tendsto_acqSquareContourAi {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    Tendsto (fun N ↦ acqSquareContourAi κ N x) atTop (𝓝 (airyAi x)) := by
  let t := 2*κ^3
  have ht : 0 < t := by unfold t; positivity
  let E (v : ℝ) := Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine v)
  let g (v : ℝ) := E v*Complex.exp (-(t:ℂ)*(acqSquareLeftLine v)^3/6)
  obtain ⟨C,_,hDom⟩ := eventually_norm_acqSquareLeftWeight_le ht
  have hE : Continuous E := by unfold E acqSquareLeftLine; fun_prop
  have hLim : Tendsto (fun N ↦ ∫ v : ℝ, E v*acqSquareLeftWeight t N v) atTop (𝓝 (∫ v : ℝ, g v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v ↦ (exp (-κ*x/4)*C)*(1+(t/128)*v^2)⁻¹)
    · exact Eventually.of_forall fun N ↦ (hE.mul (continuous_acqSquareLeftWeight t N)).aestronglyMeasurable
    · filter_upwards [hDom] with N hN
      exact ae_of_all _ fun v ↦ by
        rw [norm_mul,show ‖E v‖ = exp (-κ*x/4) from norm_acqSquareLeftExponential κ x v,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hN v) (exp_nonneg _)
    · exact (integrable_acqSquareEnvelope (by positivity : 0 < t/128)).const_mul _
    · exact ae_of_all _ fun v ↦ (tendsto_acqSquareLeftWeight ht.le v).const_mul (E v)
  have hMeasure : (∫ v : ℝ, g v) = (κ:ℂ)⁻¹*airyVerticalIntegral (κ/4) x := by
    let F (u : ℝ) := Complex.exp (((((κ/4:ℝ):ℂ)+(u:ℂ)*Complex.I)^3)/3-
      (x:ℂ)*(((κ/4:ℝ):ℂ)+(u:ℂ)*Complex.I))
    have hg (v : ℝ) : g v = F (-κ*v) := by
      unfold g E F
      rw [← Complex.exp_add]
      congr 1
      unfold acqSquareLeftLine t
      push_cast
      ring
    simp_rw [hg]
    have he := Measure.integral_comp_mul_left F (-κ)
    rw [abs_inv,abs_neg,abs_of_pos hκ] at he
    exact he.trans (by simp only [Complex.real_smul,Complex.ofReal_inv]; rfl)
  have hResult := (((Complex.continuous_re.continuousAt.tendsto.comp hLim).div_const (2*π)).const_mul κ)
  have hId : κ*((∫ v : ℝ, g v).re/(2*π)) = airyAi x := by
    rw [hMeasure,airyAi_eq_real_vertical,← airyVerticalIntegral_eq_of_pos (a := κ/4) (by positivity) one_pos x,
      ← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    field_simp [hκ.ne',Real.pi_ne_zero]
  rw [hId] at hResult
  exact hResult

end HalfSpaceKPZ.Polymer
