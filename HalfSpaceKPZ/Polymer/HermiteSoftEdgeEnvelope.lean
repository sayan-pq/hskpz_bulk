module

public import HalfSpaceKPZ.Polymer.HermiteAiryMehlerLimit
public import HalfSpaceKPZ.Polymer.HermiteOrnsteinUhlenbeck
public import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # A uniform occupied-mode envelope from Bessel's inequality and Mehler -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

theorem memLp_gaussianHermiteFunction (i : ℕ) :
    MemLp (gaussianHermiteFunction i) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_gaussianHermiteFunction i).aestronglyMeasurable).2
  simp_rw [Real.norm_eq_abs,sq_abs,pow_two]
  exact integrable_gaussianHermiteFunction_mul i i

/-- Normalized Hermite functions as vectors of real Lebesgue `L²`. -/
@[expose] def gaussianHermiteLp (i : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_gaussianHermiteFunction i).toLp _

theorem coeFn_gaussianHermiteLp (i : ℕ) : (gaussianHermiteLp i : ℝ → ℝ) =ᵐ[volume] gaussianHermiteFunction i :=
  (memLp_gaussianHermiteFunction i).coeFn_toLp

/-- Hermite polynomials with the Gaussian weight give an orthonormal system. -/
theorem orthonormal_gaussianHermiteLp : Orthonormal ℝ gaussianHermiteLp := by
  apply orthonormal_iff_ite.2
  intro i j
  rw [L2.inner_def,←integral_gaussianHermiteFunction_mul i j]
  apply integral_congr_ae
  filter_upwards [coeFn_gaussianHermiteLp i,coeFn_gaussianHermiteLp j] with x hx hy
  simp [hx,hy,RCLike.inner_apply,mul_comm]

theorem symmetricMehlerKernel_symmetric {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    symmetricMehlerKernel h x y = symmetricMehlerKernel h y x := by
  rw [symmetricMehlerKernel_eq hh,symmetricMehlerKernel_eq hh]
  dsimp only
  congr 2
  ring

theorem symmetricMehlerKernel_nonneg_at_pos {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    0 ≤ symmetricMehlerKernel h x y := by rw [symmetricMehlerKernel_eq hh]; positivity

private theorem sq_symmetricMehlerKernel_le {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    let r := exp (-h)
    let C := (√(2*π*(1-r^2)))⁻¹
    let a := ((1-r)/(1+r))/4
    symmetricMehlerKernel h x y^2 ≤ C^2*exp (-(2*a)*y^2) := by
  intro r C a
  rw [symmetricMehlerKernel_eq hh]
  change (C*exp (-r*(y-x)^2/(2*(1-r^2))-((1-r)/(1+r))*(x^2+y^2)/4))^2 ≤ C^2*exp (-(2*a)*y^2)
  have hr₀ : 0 < r := exp_pos _
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hv : 0 < 1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr₁) (show 0 < 1+r by positivity)]
  have ha : 0 < a := div_pos (div_pos (sub_pos.mpr hr₁) (by positivity)) (by norm_num)
  rw [mul_pow,←exp_natCast_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  apply exp_le_exp.mpr
  have hD : 0 ≤ r*(y-x)^2/(2*(1-r^2)) := by positivity
  have hA : 0 ≤ a*x^2 := by positivity
  change (2:ℝ)*(-r*(y-x)^2/(2*(1-r^2))-((1-r)/(1+r))*(x^2+y^2)/4) ≤ -(2*a)*y^2
  have he : ((1-r)/(1+r))*(x^2+y^2)/4 = a*x^2+a*y^2 := by unfold a; ring
  rw [he,neg_mul,neg_div]
  linarith only [hD,hA]

theorem memLp_symmetricMehlerKernel_row {h : ℝ} (hh : 0 < h) (x : ℝ) :
    MemLp (symmetricMehlerKernel h x) 2 (volume : Measure ℝ) := by
  let r := exp (-h)
  let C := (√(2*π*(1-r^2)))⁻¹
  let a := ((1-r)/(1+r))/4
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have ha : 0 < a := div_pos (div_pos (sub_pos.mpr hr₁) (by positivity)) (by norm_num)
  have hPair : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have hc : Continuous (symmetricMehlerKernel h x) := by
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using
      (continuous_symmetricMehlerKernel h).comp hPair
  have hG : Integrable (fun y : ℝ => C^2*exp (-(2*a)*y^2)) volume :=
    (integrable_exp_neg_mul_sq (show 0 < 2*a by positivity)).const_mul _
  have hsq : Integrable (fun y : ℝ => ‖symmetricMehlerKernel h x y‖^2) volume := by
    have hm : Continuous (fun y : ℝ => ‖symmetricMehlerKernel h x y‖^2) := hc.norm.pow 2
    refine hG.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    change ‖‖symmetricMehlerKernel h x y‖^2‖ ≤ C^2*exp (-(2*a)*y^2)
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (symmetricMehlerKernel_nonneg_at_pos hh x y)]
    exact sq_symmetricMehlerKernel_le hh x y
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 hsq

private theorem integral_sq_symmetricMehlerKernel_half {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∫ y, symmetricMehlerKernel (h/2) x y ^2) = symmetricMehlerKernel h x x := by
  simp_rw [pow_two]
  have he : (fun y => symmetricMehlerKernel (h/2) x y*symmetricMehlerKernel (h/2) x y) =
      fun y => symmetricMehlerKernel (h/2) x y*symmetricMehlerKernel (h/2) y x := by
    funext y
    rw [symmetricMehlerKernel_symmetric (half_pos hh) y x]
  rw [he,integral_symmetricMehlerKernel_mul (half_pos hh) (half_pos hh),show h/2+h/2=h by ring]

/-- A weighted finite square sum of Hermite modes is bounded by the Mehler
heat kernel on the diagonal. Completeness of the modes is unnecessary. -/
theorem sum_exp_mul_gaussianHermiteFunction_sq_le_symmetricMehlerKernel
    (N : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∑ i ∈ range N, exp (-(i:ℝ)*h)*gaussianHermiteFunction i x^2) ≤ symmetricMehlerKernel h x x := by
  let f := symmetricMehlerKernel (h/2) x
  let hf := memLp_symmetricMehlerKernel_row (half_pos hh) x
  let F : Lp ℝ 2 (volume : Measure ℝ) := hf.toLp f
  have hF : (F : ℝ → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have hI (i : ℕ) : ⟪gaussianHermiteLp i,F⟫ = exp (-(i*(h/2)))*gaussianHermiteFunction i x := by
    rw [L2.inner_def,←integral_symmetricMehlerKernel_mul_gaussianHermiteFunction i (half_pos hh) x]
    apply integral_congr_ae
    filter_upwards [coeFn_gaussianHermiteLp i,hF] with y hy hfy
    simp [hy,hfy,RCLike.inner_apply,mul_comm,f]
  have hN : ‖F‖^2 = symmetricMehlerKernel h x x := by
    rw [norm_sq_L2_eq_integral_sq,←integral_sq_symmetricMehlerKernel_half hh x]
    apply integral_congr_ae
    exact hF.mono fun y hy => congrArg (fun z : ℝ => z^2) hy
  have hB := orthonormal_gaussianHermiteLp.sum_inner_products_le F (s := range N)
  simp_rw [hI, Real.norm_eq_abs,sq_abs,mul_pow,←exp_natCast_mul] at hB
  rw [hN] at hB
  refine (le_of_eq ?_).trans hB
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  ring

@[expose] def shiftedMehlerDiagonal (n : ℕ) (d x : ℝ) : ℝ :=
  let h := hermiteSoftEdgeTimeMesh (n+1)*d
  let X := hermiteSoftEdgePosition (n+1) x
  hermiteSoftEdgeSpatialMesh (n+1)*exp (((n+1:ℕ):ℝ)*h)*symmetricMehlerKernel h X X

/-- Comparison of the occupied kernel with two shifted Mehler diagonals. A
single larger positive Mehler time handles either sign of the time gap. -/
theorem sq_abs_hermiteSoftEdgeOccupiedKernel_le_mehler {k : ℕ} (n : ℕ) (t : Fin k → ℝ)
    (p q : Fin k × ℝ) {d : ℝ} (hd : 0 < d) (hgap : t q.1-t p.1 ≤ d) :
    ‖hermiteSoftEdgeOccupiedKernel n t p q‖^2 ≤ shiftedMehlerDiagonal n d p.2*shiftedMehlerDiagonal n d q.2 := by
  let N := n+1
  let δ := hermiteSoftEdgeSpatialMesh N
  let η := hermiteSoftEdgeTimeMesh N
  let h := η*d
  let x := hermiteSoftEdgePosition N p.2
  let y := hermiteSoftEdgePosition N q.2
  let a (i : Fin N) := δ*exp (((N:ℝ)-i.val)*h)
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh N; positivity
  have hη : 0 < η := by unfold η hermiteSoftEdgeTimeMesh N; positivity
  have hh : 0 < h := mul_pos hη hd
  have ha (i : Fin N) : 0 ≤ a i := mul_nonneg hδ.le (exp_nonneg _)
  have hcompare (z : ℝ) : ∑ i : Fin N, a i * gaussianHermiteFunction i.val z^2 ≤
      δ*exp ((N:ℝ)*h)*symmetricMehlerKernel h z z := by
    have hB := sum_exp_mul_gaussianHermiteFunction_sq_le_symmetricMehlerKernel N hh z
    rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ => exp (-(i:ℝ)*h)*gaussianHermiteFunction i z^2)] at hB
    calc
      _ = (δ*exp ((N:ℝ)*h))*(∑ i : Fin N, exp (-(i.val:ℝ)*h)*gaussianHermiteFunction i.val z^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [a,sub_mul,exp_sub,show -(i.val:ℝ)*h = -((i.val:ℝ)*h) by ring,exp_neg,div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  have hB : ‖hermiteSoftEdgeOccupiedKernel n t p q‖ ≤ ∑ i : Fin N,
      (√(a i)*|gaussianHermiteFunction i.val x|)*(√(a i)*|gaussianHermiteFunction i.val y|) := by
    unfold hermiteSoftEdgeOccupiedKernel
    change ‖δ * ∑ i : Fin N, exp (((i.val:ℝ)-N)*(η*t p.1-η*t q.1))*
      gaussianHermiteFunction i.val x * gaussianHermiteFunction i.val y‖ ≤ _
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hI : 0 ≤ (N:ℝ)-i.val := sub_nonneg.mpr (by exact_mod_cast i.isLt.le)
    have hExp : exp (((i.val:ℝ)-N)*(η*t p.1-η*t q.1)) ≤ exp (((N:ℝ)-i.val)*h) := by
      apply exp_le_exp.mpr
      rw [show ((i.val:ℝ)-N)*(η*t p.1-η*t q.1) = ((N:ℝ)-i.val)*(η*(t q.1-t p.1)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap hη.le) hI
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ.le,abs_of_nonneg (exp_nonneg _)]
    calc
      _ ≤ δ*exp (((N:ℝ)-i.val)*h) * |gaussianHermiteFunction i.val x| * |gaussianHermiteFunction i.val y| := by
        simp only [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExp hδ.le) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by
        change a i * |gaussianHermiteFunction i.val x| * |gaussianHermiteFunction i.val y| = _
        calc
          _ = (√(a i))^2 * |gaussianHermiteFunction i.val x| * |gaussianHermiteFunction i.val y| := by rw [sq_sqrt (ha i)]
          _ = _ := by ring
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i => √(a i)*|gaussianHermiteFunction i.val x|) (fun i => √(a i)*|gaussianHermiteFunction i.val y|)
  simp only [mul_pow,sq_sqrt (ha _),sq_abs] at hC
  change _ ≤ (δ*exp ((N:ℝ)*h)*symmetricMehlerKernel h x x)*(δ*exp ((N:ℝ)*h)*symmetricMehlerKernel h y y)
  exact (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans (hC.trans
    (mul_le_mul (hcompare x) (hcompare y) (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))
      (by have := symmetricMehlerKernel_nonneg_at_pos hh x x; positivity)))

/-- The common integrable row envelope for the occupied Hermite contribution,
valid for an arbitrary finite family of observation times. -/
theorem exists_hermiteSoftEdgeOccupiedKernel_rowEnvelope {k : ℕ} (t b : Fin k → ℝ) :
    ∃ g : Fin k × ℝ → ℝ,
      Integrable g (extendedAiryGapRegion b) ∧ (∀ p, 0 ≤ g p) ∧
      (∀ᶠ n : ℕ in atTop, ∀ p, b p.1 < p.2 → ∀ q, b q.1 < q.2 →
        ‖hermiteSoftEdgeOccupiedKernel n t p q‖ ≤ g p) := by
  classical
  obtain ⟨L,hL⟩ := Finite.bddBelow_range b
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun ij : Fin k × Fin k => t ij.2-t ij.1)
  let d := max 1 D
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,hM⟩ := exists_scaled_symmetricMehlerKernel_rowBound hd L L
  let g₀ (x : ℝ) := C*exp (-(d/8)*(x-L))
  let g (p : Fin k × ℝ) := g₀ p.2
  have hg₀ : Integrable g₀ (volume.restrict (Ioi L)) := by
    have h : -(d/8) < 0 := by linarith
    unfold g₀
    simp_rw [mul_sub,sub_eq_add_neg,exp_add,←mul_assoc]
    exact ((integrableOn_exp_mul_Ioi h L).const_mul _).mul_const _
  have hμ : extendedAiryGapRegion b ≤ (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi L)) := by
    have hin : {p : Fin k × ℝ | b p.1 < p.2} ⊆ (Set.univ : Set (Fin k)) ×ˢ Ioi L :=
      fun p hp => ⟨mem_univ _,(hL (mem_range_self p.1)).trans_lt hp⟩
    calc
      extendedAiryGapRegion b ≤ ((Measure.count : Measure (Fin k)).prod volume).restrict (Set.univ ×ˢ Ioi L) :=
        Measure.restrict_mono hin le_rfl
      _ = _ := by rw [←Measure.prod_restrict,Measure.restrict_univ]
  have hg : Integrable g (extendedAiryGapRegion b) := by
    apply Integrable.mono_measure _ hμ
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg₀).comp_snd (Measure.count : Measure (Fin k)))
  refine ⟨g,hg,fun _ => mul_nonneg hC.le (exp_nonneg _),?_⟩
  filter_upwards [hM] with n hn p hp q hq
  have hpL : L ≤ p.2 := (hL (mem_range_self p.1)).trans hp.le
  have hqL : L ≤ q.2 := (hL (mem_range_self q.1)).trans hq.le
  have hgap : t q.1-t p.1 ≤ d := (hD (mem_range_self (p.1,q.1))).trans (le_max_right _ _)
  have hB := sq_abs_hermiteSoftEdgeOccupiedKernel_le_mehler n t p q hd hgap
  have hMp : shiftedMehlerDiagonal n d p.2 ≤ C*exp (-(d/4)*(p.2-L)) :=
    (le_abs_self _).trans (hn p.2 hpL p.2 hpL)
  have hMq : shiftedMehlerDiagonal n d q.2 ≤ C := calc
    _ ≤ C*exp (-(d/4)*(q.2-L)) := (le_abs_self _).trans (hn q.2 hqL q.2 hqL)
    _ ≤ C := mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hqL)]))
  have h0 : 0 ≤ shiftedMehlerDiagonal n d q.2 := by
    unfold shiftedMehlerDiagonal
    have hh : 0 < hermiteSoftEdgeTimeMesh (n+1)*d :=
      mul_pos (by unfold hermiteSoftEdgeTimeMesh; positivity) hd
    have hK := symmetricMehlerKernel_nonneg_at_pos hh (hermiteSoftEdgePosition (n+1) q.2) (hermiteSoftEdgePosition (n+1) q.2)
    unfold hermiteSoftEdgeSpatialMesh
    positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (exp_nonneg _))).1
  refine hB.trans ((mul_le_mul hMp hMq h0 (by positivity)).trans_eq ?_)
  change C*exp (-(d/4)*(p.2-L))*C = (C*exp (-(d/8)*(p.2-L)))^2
  rw [show -(d/4)*(p.2-L) = ((2:ℕ):ℝ)*(-(d/8)*(p.2-L)) by push_cast; ring,exp_natCast_mul]
  ring

end HalfSpaceKPZ.Polymer
