module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingWickParabolicScale
public import HalfSpaceKPZ.Polymer.OConnellYorParabolicNoiseContinuity
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Joint positive-time and spatial continuity of the coalescing Wick limits -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem reindexOrderedWienerTests_oyCoalescingSpaceShear_zero (n : ℕ) (f : OrderedWienerTests n) :
    reindexOrderedWienerTests (measurePreserving_oyCoalescingSpaceShear 0)
      (oyCoalescingSpaceShear_time 0) n f = f := by
  apply Subtype.ext
  apply Lp.ext
  have h (z : Fin n → ℝ × ℝ) : reindexOrderedPoints (oyCoalescingSpaceShear 0) n z = z := by
    funext j
    simp [reindexOrderedPoints,oyCoalescingSpaceShear]
  exact (coeFn_reindexOrderedWienerTests (measurePreserving_oyCoalescingSpaceShear 0)
    (oyCoalescingSpaceShear_time 0) f).mono (fun z hz ↦ hz.trans (congrArg (⇑f.val) (h z)))

private theorem oyGaussianCoalescingAllWienerTests_congr (m n : ℕ)
    {s t y x : ℝ} (hs : 0 < s) (ht : 0 < t) (hT : s = t) (hX : y = x) :
    oyGaussianCoalescingAllWienerTests m s y hs n = oyGaussianCoalescingAllWienerTests m t x ht n := by
  subst t x
  rfl

private theorem tendsto_apply_varying_isometry {E : Type*} [MetricSpace E]
    {A : ℕ → E → E} (hA : ∀ N, Isometry (A N)) {f : ℕ → E} {x : E}
    (hf : Tendsto f atTop (𝓝 x)) (hAx : Tendsto (fun N ↦ A N x) atTop (𝓝 x)) :
    Tendsto (fun N ↦ A N (f N)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hAx (ε/2) (half_pos hε)] with N hF hX
  have hTri := dist_triangle (A N (f N)) (A N x) x
  rw [(hA N).dist_eq] at hTri
  exact hTri.trans_lt (by linarith)

/-- At fixed rank, varying the endpoints and positive duration jointly
preserves strong L² convergence of the canonical Gaussian Wick field. -/
theorem tendsto_oyGaussianCoalescingWickLimit_of_time_space_tendsto (m : ℕ)
    {t x : ℝ} (ht : 0 < t) {tN xN : ℕ → ℝ} (htN : ∀ N, 0 < tN N)
    (hT : Tendsto tN atTop (𝓝 t)) (hX : Tendsto xN atTop (𝓝 x)) :
    Tendsto (fun N ↦ oyGaussianCoalescingWickLimit m (tN N) (xN N) (htN N)) atTop
      (𝓝 (oyGaussianCoalescingWickLimit m t x ht)) := by
  let δ (N : ℕ) := √(t/tN N)
  let a (N : ℕ) := (√(δ N))⁻¹
  let v (N : ℕ) := (xN N-x/δ N)/tN N
  have hδ (N : ℕ) : 0 < δ N := sqrt_pos.mpr (div_pos ht (htN N))
  have ha (N : ℕ) : 0 < a N := inv_pos.mpr (sqrt_pos.mpr (hδ N))
  have hδT : Tendsto δ atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := t)).div hT ht.ne'
    rw [div_self ht.ne'] at h
    simpa only [δ,Function.comp_def,Pi.div_apply,sqrt_one] using continuous_sqrt.continuousAt.tendsto.comp h
  have haT : Tendsto a atTop (𝓝 1) := by
    have h := (continuous_sqrt.continuousAt (x := (1:ℝ))).tendsto.comp hδT
    simp only [sqrt_one] at h
    simpa only [a,Function.comp_apply,inv_one] using h.inv₀ one_ne_zero
  have hvT : Tendsto v atTop (𝓝 0) := by
    have hScaled : Tendsto (fun N ↦ x/δ N) atTop (𝓝 x) := by
      have h := (tendsto_const_nhds (x := x)).div hδT one_ne_zero
      change Tendsto (fun N ↦ x/δ N) atTop (𝓝 (x/(1:ℝ))) at h
      simpa only [div_one] using h
    have h := (hX.sub hScaled).div hT ht.ne'
    change Tendsto v atTop (𝓝 ((x-x)/t)) at h
    simpa only [sub_self,zero_div] using h
  let G (n : ℕ) := oyGaussianCoalescingAllWienerTests m t x ht n
  let GN (N n : ℕ) := oyGaussianCoalescingAllWienerTests m (tN N) (xN N) (htN N) n
  let S (v : ℝ) (n : ℕ) := reindexOrderedWienerTests
    (measurePreserving_oyCoalescingSpaceShear v) (oyCoalescingSpaceShear_time v) n
  let D (N n : ℕ) := oyParabolicOrderedWienerLinearIsometry n (hδ N)
  have hTransform (N n : ℕ) : GN N n = (a N)^n • S (v N) n (D N n (G n)) := by
    have hδTime : (δ N)^2*tN N = t := by
      dsimp only [δ]
      rw [sq_sqrt (div_nonneg ht.le (htN N).le),div_mul_cancel₀ _ (htN N).ne']
    have hδX : δ N*(x/δ N) = x := by
      rw [mul_comm,div_mul_cancel₀ _ (hδ N).ne']
    have hV : x/δ N+v N*tN N = xN N := by
      dsimp only [v]
      rw [div_mul_cancel₀ _ (htN N).ne']
      ring
    have h := oyGaussianCoalescingAllWienerTests_parabolic_scale m n (hδ N) (htN N) (x/δ N)
    rw [oyGaussianCoalescingAllWienerTests_congr m n _ ht hδTime hδX] at h
    have hPull : oyGaussianCoalescingAllWienerTests m (tN N) (x/δ N) (htN N) n =
        (a N)^n • D N n (G n) := by
      rw [show D N n (G n) =
        (√(δ N))^n • oyGaussianCoalescingAllWienerTests m (tN N) (x/δ N) (htN N) n from h]
      rw [smul_smul,← mul_pow,show a N*√(δ N) = 1 from
        inv_mul_cancel₀ (sqrt_pos.mpr (hδ N)).ne',one_pow,one_smul]
    have hShear := reindex_oyGaussianCoalescingAllWienerTests_shear m (htN N) (v N) (x/δ N) n
    rw [hV] at hShear
    change S (v N) n (oyGaussianCoalescingAllWienerTests m (tN N) (x/δ N) (htN N) n) = GN N n at hShear
    rw [← hShear,hPull,map_smul]
  have hG (n : ℕ) : Tendsto (fun N ↦ GN N n) atTop (𝓝 (G n)) := by
    have hD : Tendsto (fun N ↦ D N n (G n)) atTop (𝓝 (G n)) := by
      simpa only [D,oyParabolicOrderedWienerLinearIsometry_one] using
        tendsto_oyParabolicOrderedWienerLinearIsometry n (show 0 < (1:ℝ) from zero_lt_one) hδ hδT (G n)
    have hS : Tendsto (fun N ↦ S (v N) n (G n)) atTop (𝓝 (G n)) := by
      simpa only [S,Function.comp_def,reindexOrderedWienerTests_oyCoalescingSpaceShear_zero] using
        (continuous_reindexOrderedWienerTests_oyCoalescingSpaceShear n (G n)).continuousAt.tendsto.comp hvT
    have hDS := tendsto_apply_varying_isometry (fun N ↦ (S (v N) n).isometry) hD hS
    simpa only [← hTransform,one_pow,one_smul] using (haT.pow n).smul hDS
  obtain ⟨k,hk,hx⟩ := exists_oyGaussianReferencePin ht x
  obtain ⟨C,hC⟩ := exists_oyGaussianCoalescingAllWienerTests_norm_le m ht hk hx
  have hMajorant : Summable (fun n : ℕ ↦ C*(3/4:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(3/4:ℝ)‖ < 1)).mul_left C
  change Tendsto (fun N ↦ ∑' n, orderedWienerIntegral n (GN N n)) atTop
    (𝓝 (∑' n, orderedWienerIntegral n (G n)))
  apply tendsto_tsum_of_dominated_convergence hMajorant
    (fun n ↦ (orderedWienerIntegral n).continuous.continuousAt.tendsto.comp (hG n))
  filter_upwards [haT.eventually_lt_const (by norm_num : (1:ℝ) < 3/2)] with N hA n
  change ‖orderedWienerIntegral n (GN N n)‖ ≤ C*(3/4:ℝ)^n
  rw [(orderedWienerIntegral n).norm_map,hTransform,norm_smul,Real.norm_of_nonneg (pow_nonneg (ha N).le n),
    LinearIsometry.norm_map,LinearIsometry.norm_map]
  calc
    _ ≤ (3/2:ℝ)^n*‖G n‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha N).le hA.le n) (norm_nonneg _)
    _ ≤ (3/2:ℝ)^n*(C*(1/2:ℝ)^n) := mul_le_mul_of_nonneg_left (hC n) (by positivity)
    _ = _ := by
      rw [show (3/4:ℝ) = (3/2:ℝ)*(1/2:ℝ) by norm_num,mul_pow]
      ring

end HalfSpaceKPZ.Polymer
