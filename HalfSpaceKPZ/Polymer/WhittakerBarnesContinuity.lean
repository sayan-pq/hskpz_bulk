module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesEvaluation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Continuity of the Barnes evaluation at colliding right parameters -/

public section

open Finset Filter Matrix MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_whittakerBarnesIntegrand_bound_of_shape_interval {n : ℕ} (k : ℕ)
    {l u θ : ℝ} (hl : 0 < l) (hθ : |θ| ≤ n*π) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ (a b : Fin (n+1) → ℝ),
      (∀ i, a i ∈ Icc l u) → (∀ i, b i ∈ Icc l u) → ∀ t y : ℝ,
      ‖whittakerBarnesIntegrand a b k t θ ((y:ℂ)*Complex.I)‖ ≤
        D*((1+|y|)^K*exp (-π*|y|)) := by
  obtain ⟨C,hC,m,hG⟩ := exists_norm_Gamma_add_imag_bound_Icc (b := u) hl
  refine ⟨C^(2*(n+1)),by positivity,k+m*(2*(n+1)),?_⟩
  intro a b ha hb t y
  let z := (y:ℂ)*Complex.I
  let G := C*(1+|y|)^m*exp (-(π*|y|)/2)
  have hCard : (∏ _ : Fin (n+1), G) = G^(n+1) := by simp
  have hA : (∏ i, ‖Complex.Gamma ((a i:ℂ)+z)‖) ≤ G^(n+1) := by
    rw [← hCard]
    exact prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hG _ (ha i) y)
  have hB : (∏ i, ‖Complex.Gamma ((b i:ℂ)-z)‖) ≤ G^(n+1) := by
    rw [← hCard]
    refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [show (b i:ℂ)-z = (b i:ℂ)+((-y:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring]
    simpa only [abs_neg] using hG _ (hb i) (-y)
  have hE : ‖Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*z)‖ ≤ exp (n*π*|y|) := by
    rw [Complex.norm_exp]
    simp only [z,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add,zero_sub,neg_zero]
    exact exp_le_exp.mpr ((neg_le_abs (θ*y)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hθ (abs_nonneg _)))
  have hZ : ‖z‖^k ≤ (1+|y|)^k := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  change ‖whittakerBarnesIntegrand a b k t θ z‖ ≤ _
  simp only [whittakerBarnesIntegrand,whittakerBarnesGammaProduct,norm_mul,norm_pow,norm_prod]
  calc
    _ ≤ (1+|y|)^k*exp (n*π*|y|)*(G^(n+1)*G^(n+1)) := by gcongr
    _ = _ := by
      unfold G
      rw [← pow_add,show n+1+(n+1) = 2*(n+1) by omega]
      simp only [mul_pow,← pow_mul,← exp_natCast_mul,pow_add]
      have hExp : exp (n*π*|y|)*exp ((↑(2*(n+1)):ℝ)*(-(π*|y|)/2)) = exp (-π*|y|) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      linear_combination (C^(2*(n+1))*(1+|y|)^k*(1+|y|)^(m*(2*(n+1))))*hExp

private theorem continuousAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
  apply Complex.continuousAt_Gamma
  intro m h
  have he := congrArg Complex.re h
  simp only [Complex.neg_re,Complex.natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Vertical Barnes moments are continuous in the positive right-hand
Gamma parameters, with no condition on their collisions. -/
theorem tendsto_whittakerBarnesMomentAt_zero_of_shapes {n : ℕ} {α : Type*} {L : Filter α}
    [L.IsCountablyGenerated] (a b : Fin (n+1) → ℝ) (B : α → Fin (n+1) → ℝ)
    (k : ℕ) (t θ : ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hθ : |θ| ≤ n*π)
    (hB : ∀ i, Tendsto (fun s ↦ B s i) L (𝓝 (b i))) :
    Tendsto (fun s ↦ whittakerBarnesMomentAt a (B s) k t θ 0) L
      (𝓝 (whittakerBarnesMomentAt a b k t θ 0)) := by
  let q : ℝ := min (univ.inf' univ_nonempty a) (univ.inf' univ_nonempty b)
  let u : ℝ := max (univ.sup' univ_nonempty a) (univ.sup' univ_nonempty b)
  have hq : 0 < q := lt_min
    (inf'_induction (p := fun x : ℝ ↦ 0 < x) univ_nonempty _
      (fun _ hx _ hy ↦ lt_min hx hy) fun i _ ↦ ha i)
    (inf'_induction (p := fun x : ℝ ↦ 0 < x) univ_nonempty _
      (fun _ hx _ hy ↦ lt_min hx hy) fun i _ ↦ hb i)
  have hLa (i : Fin (n+1)) : q ≤ a i := (min_le_left _ _).trans (inf'_le a (mem_univ i))
  have hLb (i : Fin (n+1)) : q ≤ b i := (min_le_right _ _).trans (inf'_le b (mem_univ i))
  have hRa (i : Fin (n+1)) : a i ≤ u := (le_sup' a (mem_univ i)).trans (le_max_left _ _)
  have hRb (i : Fin (n+1)) : b i ≤ u := (le_sup' b (mem_univ i)).trans (le_max_right _ _)
  have hEvt : ∀ᶠ s in L, ∀ i, B s i ∈ Icc (q/2) (u+1) := by
    refine eventually_all.2 fun i ↦ (hB i).eventually ?_
    exact Icc_mem_nhds (by linarith [hLb i]) (by linarith [hRb i])
  obtain ⟨D,hD,K,hG⟩ := exists_whittakerBarnesIntegrand_bound_of_shape_interval (u := u+1) k
    (half_pos hq) hθ
  let F (U : Fin (n+1) → ℝ) (y : ℝ) := whittakerBarnesIntegrand a U k t θ ((y:ℂ)*Complex.I)
  have hMeas : ∀ᶠ s in L, AEStronglyMeasurable (F (B s)) volume := by
    filter_upwards [hEvt] with s hs
    have hP (i : Fin (n+1)) : 0 < B s i := (half_pos hq).trans_le (hs i).1
    simpa only [F,Complex.ofReal_zero,zero_add] using
      (integrable_whittakerBarnesIntegrand a (B s) k t θ 0 (by simpa using ha) (by simpa using hP) hθ).aestronglyMeasurable
  have hDom : ∀ᶠ s in L, ∀ᵐ y : ℝ, ‖F (B s) y‖ ≤ D*((1+|y|)^K*exp (-π*|y|)) := by
    filter_upwards [hEvt] with s hs
    exact ae_of_all _ fun y ↦ hG a (B s) (fun i ↦ ⟨by linarith [hLa i],by linarith [hRa i]⟩) hs t y
  have hPt : ∀ᵐ y : ℝ, Tendsto (fun s ↦ F (B s) y) L (𝓝 (F b y)) := by
    apply ae_of_all
    intro y
    let z := (y:ℂ)*Complex.I
    have hTerm (i : Fin (n+1)) : Tendsto (fun s ↦ Complex.Gamma ((B s i:ℂ)-z)) L
        (𝓝 (Complex.Gamma ((b i:ℂ)-z))) := by
      have hPos : 0 < ((b i:ℂ)-z).re := by simpa [z,Complex.sub_re,Complex.mul_re] using hb i
      have he := ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hB i)).sub_const z)
      exact (continuousAt_Gamma_of_re_pos hPos).tendsto.comp he
    change Tendsto (fun s ↦ z^k*Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*z)*
      ((∏ i, Complex.Gamma ((a i:ℂ)+z)) * ∏ i, Complex.Gamma ((B s i:ℂ)-z))) L
      (𝓝 (z^k*Complex.exp (((t:ℂ)+(θ:ℂ)*Complex.I)*z)*
        ((∏ i, Complex.Gamma ((a i:ℂ)+z)) * ∏ i, Complex.Gamma ((b i:ℂ)-z))))
    exact ((tendsto_finsetProd _ fun i _ ↦ hTerm i).const_mul _).const_mul _
  have hI := tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ ↦ D*((1+|y|)^K*exp (-π*|y|))) hMeas hDom
    ((integrable_one_add_abs_pow_mul_exp_neg_abs K pi_pos).const_mul D) hPt
  simpa only [whittakerBarnesMomentAt,F,Complex.ofReal_zero,zero_add] using hI.const_mul ((2*(π:ℂ))⁻¹)

/-- The Barnes determinant evaluation remains valid when right parameters
coalesce in the same strip. -/
theorem det_whittakerBarnesMomentMatrix_eq_of_width {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hWidth : ∀ i j, b i-b j < 1) (t : ℝ) :
    (whittakerBarnesMomentMatrix a b t).det =
      (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card *
        (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))) *
      Complex.exp (whittakerBarnesAbelExponent a b t:ℂ) := by
  let L := 𝓝[>] (0:ℝ)
  let B (s : ℝ) (i : Fin (n+1)) := b i+s*(i.val:ℝ)
  have hB (i : Fin (n+1)) : Tendsto (fun s ↦ B s i) L (𝓝 (b i)) := by
    have hc : Continuous (fun s ↦ B s i) := by unfold B; fun_prop
    have h : Tendsto (fun s ↦ B s i) L (𝓝 (B 0 i)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [B,zero_mul,add_zero] using h
  have hPair (i j : Fin (n+1)) : ∀ᶠ s in L, B s i = B s j → i = j := by
    by_cases h : b i = b j
    · filter_upwards [self_mem_nhdsWithin] with s hs he
      have hs' : 0 < s := hs
      have he' : s*(i.val:ℝ) = s*(j.val:ℝ) := by unfold B at he; linarith
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hs'.ne' he')
    · have hNe := ((hB i).sub (hB j)).eventually_ne (sub_ne_zero.mpr h)
      exact hNe.mono fun s hs he ↦ False.elim (hs (sub_eq_zero.mpr he))
  have hInj : ∀ᶠ s in L, Function.Injective (B s) :=
    (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hPair i j).mono fun _ hs _ _ ↦ hs _ _
  have hPos : ∀ᶠ s in L, ∀ i, 0 < B s i := eventually_all.2 fun i ↦
    (hB i).eventually (Ioi_mem_nhds (hb i))
  have hStrip : ∀ᶠ s in L, ∀ i j, B s i-B s j < 1 := eventually_all.2 fun i ↦
    eventually_all.2 fun j ↦ ((hB i).sub (hB j)).eventually (Iio_mem_nhds (hWidth i j))
  have hMom (i j : Fin (n+1)) : Tendsto (fun s ↦ whittakerBarnesMomentMatrix a (B s) t i j) L
      (𝓝 (whittakerBarnesMomentMatrix a b t i j)) :=
    tendsto_whittakerBarnesMomentAt_zero_of_shapes a b B j.val t (whittakerBarnesRotation i)
      ha hb (abs_whittakerBarnesRotation_le i) hB
  have hDet := tendsto_det_of_entrywise hMom
  have hProd : Tendsto (fun s ↦ ∏ i : Fin (n+1), ∏ j : Fin (n+1),
      Complex.Gamma ((a j:ℂ)+(B s i:ℂ))) L
      (𝓝 (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ)))) := by
    apply tendsto_finsetProd
    intro i _
    apply tendsto_finsetProd
    intro j _
    have hpos : 0 < ((a j:ℂ)+(b i:ℂ)).re := by simpa using add_pos (ha j) (hb i)
    have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hB i)).const_add (a j:ℂ))
    exact (continuousAt_Gamma_of_re_pos hpos).tendsto.comp h
  have hAbel : Tendsto (fun s ↦ Complex.exp (whittakerBarnesAbelExponent a (B s) t:ℂ)) L
      (𝓝 (Complex.exp (whittakerBarnesAbelExponent a b t:ℂ))) := by
    have hS := tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) fun i _ ↦ hB i
    have hL := (hS.mul_const t).sub ((hS.const_add (∑ i, a i)).mul_const (log (1+exp t)))
    exact Complex.continuous_exp.continuousAt.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.comp hL)
  refine tendsto_nhds_unique hDet
    (((hProd.const_mul ((2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card)).mul hAbel).congr' ?_)
  filter_upwards [hPos,hInj,hStrip] with s hp hi hw
  exact (det_whittakerBarnesMomentMatrix_eq a (B s) ha hp hi hw t).symm

end HalfSpaceKPZ.Polymer
