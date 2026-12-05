module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonInteriorLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The Poisson local limit under bounded microscopic clock perturbations -/

noncomputable section
public section

open Filter Finset ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_bounded_mul_zero {f g : ℕ → ℝ} {B : ℝ}
    (hf : ∀ᶠ n in atTop, |f n|≤B) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ f n*g n) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hAim : Tendsto (fun n ↦ B*|g n|) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hg.abs.const_mul B
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hAim
  filter_upwards [hf] with n hn
  rw [sub_zero,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

private theorem abs_log_one_add_sub_le {z : ℝ} (h : |z|≤1/2) :
    |log (1+z)-z|≤2*|z|^2 := by
  have h' : |(-z)|<1 := by rw [abs_neg]; linarith only [h]
  have hw := abs_log_sub_add_sum_range_le h' 1
  have he : |log (1+z)-z|≤|z|^2/(1-|z|) := by
    rw [show log (1+z)-z = -z+log (1-(-z)) by rw [sub_neg_eq_add]; ring]
    simpa [abs_neg] using hw
  apply he.trans
  apply (div_le_iff₀ (by linarith only [h])).mpr
  nlinarith only [mul_nonneg (sq_nonneg |z|) (show 0≤1-2*|z| by linarith only [h])]

/-- The local central limit theorem is unchanged if the Poisson parameter
is perturbed by a bounded number of microscopic clock ticks. -/
theorem tendsto_sqrt_mul_poissonMeasure_real_singleton_boundedRate
    {k : ℕ → ℕ} {d x : ℝ} (hd : 0<d) (r : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(r N:ℝ)-(N:ℝ)*d|≤B)
    (hk : Tendsto (fun N ↦ (k N:ℝ)/N) atTop (𝓝 d))
    (hx : Tendsto (fun N ↦ ((k N:ℝ)-(N:ℝ)*d)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ √(N:ℝ)*(poissonMeasure (r N)).real {k N}) atTop
      (𝓝 (heatKernel d.toNNReal x)) := by
  let δ (N : ℕ) := (r N:ℝ)-(N:ℝ)*d
  let z (N : ℕ) := δ N/((N:ℝ)*d)
  have hInv : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hBound : ∀ᶠ N in atTop, |z N|≤(B/d)*(N:ℝ)⁻¹ := by
    filter_upwards [hr,eventually_gt_atTop (0:ℕ)] with N hN hN₀
    have hL : 0<(N:ℝ)*d := mul_pos (Nat.cast_pos.mpr hN₀) hd
    change |δ N|≤B at hN
    dsimp only [z]
    rw [abs_div,abs_of_pos hL,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_comm ((N:ℝ)⁻¹),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity)) (by positivity)
  have hDz : Tendsto (fun N ↦ |z N|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hBound
      (by simpa only [mul_zero] using hInv.const_mul (B/d))
  have hSmall := hDz.eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  have hRem : Tendsto (fun N : ℕ ↦ (N:ℝ)*(log (1+z N)-z N)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hInv.const_mul (2*(B/d)^2))
    filter_upwards [hBound,hSmall,eventually_gt_atTop (0:ℕ)] with N hb hs hN
    have hPos : 0<(N:ℝ) := Nat.cast_pos.mpr hN
    rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_pos hPos]
    calc
      _ ≤ (N:ℝ)*(2*|z N|^2) := mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le hs.le) hPos.le
      _ ≤ (N:ℝ)*(2*((B/d)*(N:ℝ)⁻¹)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb _) (by norm_num)) hPos.le
      _ = _ := by field_simp
  have hK : Tendsto (fun N ↦ (k N:ℝ)/N/d-1) atTop (𝓝 0) := by
    have h := (hk.div_const d).sub_const 1
    rwa [div_self hd.ne',sub_self] at h
  have hA := tendsto_bounded_mul_zero hr hK
  have hD : Tendsto (fun N ↦ (k N:ℝ)*log (1+z N)-δ N) atTop (𝓝 0) := by
    have h := hA.add (hk.mul hRem)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    change δ N*((k N:ℝ)/N/d-1)+((k N:ℝ)/N)*((N:ℝ)*(log (1+z N)-z N)) = _
    dsimp only [z]
    have hN' : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN',hd.ne']
    ring
  have hFactor := Real.continuous_exp.continuousAt.tendsto.comp hD
  rw [exp_zero] at hFactor
  have hOrig := tendsto_sqrt_mul_poissonMeasure_real_singleton hd hk hx
  have h := hFactor.mul hOrig
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hSmall,eventually_gt_atTop (0:ℕ)] with N hz hN
  have hN' : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hp : 0<1+z N := by linarith only [(abs_lt.mp hz).1]
  have hRate : (r N:ℝ) = ((N:ℝ)*d)*(1+z N) := by
    dsimp only [z,δ]
    field_simp [hN'.ne',hd.ne']
    ring
  change exp ((k N:ℝ)*log (1+z N)-δ N)*(√(N:ℝ)*
    (poissonMeasure (((N:ℝ)*d).toNNReal)).real {k N}) = _
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,Real.coe_toNNReal _ (mul_nonneg hN'.le hd.le),
    exp_sub,exp_natCast_mul,exp_log hp]
  rw [show exp (-(r N:ℝ)) = exp (-δ N)*exp (-((N:ℝ)*d)) by rw [← exp_add]; congr 1; dsimp [δ]; ring,
    hRate]
  simp only [mul_pow,exp_neg]
  ring

/-- The killed diffusive transition determinant is stable under bounded
perturbations of its microscopic Poisson clock. -/
theorem tendsto_oyPoissonNonintersectingTransition_atRate {m : ℕ} {d : ℝ} (hd : 0 < d)
    (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(d:ℝ)-(N:ℝ)*d|≤B)
    (a b : ℕ → OYParticleConfiguration m) (x y : Fin m → ℝ)
    (hR : ∀ i j, Tendsto (fun N : ℕ ↦ (((b N).level j:ℝ)-((a N).level i:ℝ))/N) atTop (𝓝 d))
    (hZ : ∀ i j, Tendsto (fun N : ℕ ↦ ((((b N).level j:ℝ)-((a N).level i:ℝ))-(N:ℝ)*d)/√(N:ℝ))
      atTop (𝓝 (y j-x i))) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^m*oyPoissonNonintersectingTransition (rate N) d (a N) (b N)) atTop
      (𝓝 (oyGaussianTransition d x y)) := by
  let M (N : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    √(N:ℝ)*oyPoissonAtom (((rate N:ℝ)*d).toNNReal) (((b N).level j:ℤ)-((a N).level i:ℤ))
  have hM : Tendsto M atTop (𝓝 (Matrix.of fun i j ↦ heatKernel d.toNNReal (y j-x i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let k (N : ℕ) := (b N).level j-(a N).level i
    have hLe : ∀ᶠ N : ℕ in atTop, (a N).level i ≤ (b N).level j := by
      filter_upwards [(hR i j).eventually_const_lt hd,eventually_gt_atTop (0:ℕ)] with N hD hN
      have hP := (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mp hD
      have hR' : ((a N).level i:ℝ) ≤ ((b N).level j:ℝ) := by linarith
      exact_mod_cast hR'
    have hK : ∀ᶠ N : ℕ in atTop, (k N:ℝ) = ((b N).level j:ℝ)-((a N).level i:ℝ) :=
      hLe.mono (fun N hN ↦ Nat.cast_sub hN)
    have h₁ : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 d) :=
      (hR i j).congr' (hK.mono fun _ h ↦ by dsimp only; rw [h])
    have h₂ : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*d)/√(N:ℝ)) atTop (𝓝 (y j-x i)) :=
      (hZ i j).congr' (hK.mono fun _ h ↦ by dsimp only; rw [h])
    have hRate : ∀ᶠ N in atTop, |((((rate N:ℝ)*d).toNNReal):ℝ)-(N:ℝ)*d|≤B := by
      filter_upwards [hr] with N hN
      rwa [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) hd.le)]
    refine (tendsto_sqrt_mul_poissonMeasure_real_singleton_boundedRate hd
      (fun N ↦ ((rate N:ℝ)*d).toNNReal) hRate h₁ h₂).congr' ?_
    filter_upwards [hLe] with N hN
    change _ = √(N:ℝ)*oyPoissonAtom (((rate N:ℝ)*d).toNNReal) (((b N).level j:ℤ)-((a N).level i:ℤ))
    rw [← Int.natCast_sub hN,oyPoissonAtom_natCast]
  refine (continuous_id.matrix_det.continuousAt.tendsto.comp hM).congr' ?_
  exact Eventually.of_forall fun N ↦ by
    change (M N).det = _
    have he : M N = √(N:ℝ) • Matrix.of (fun i j ↦ oyPoissonAtom (((rate N:ℝ)*d).toNNReal)
        (((b N).level j:ℤ)-((a N).level i:ℤ))) := by ext i j; rfl
    simp only [he,Matrix.det_smul,Fintype.card_fin,oyPoissonNonintersectingTransition ]

end HalfSpaceKPZ.Polymer
