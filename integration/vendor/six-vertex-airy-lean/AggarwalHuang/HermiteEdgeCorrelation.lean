import AHPortCompat
import AggarwalHuang.HermiteCorrelations
import AggarwalHuang.HermiteKernelEdgeLimit

/-!
# Actual rescaled Hermite correlations against Lebesgue measure

The affine change of variables moves each Gaussian weight and
Jacobian into the kernel. The time-dependent conjugation cancels
from every determinant.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal

noncomputable section

local notation "γ" => gaussianReal 0 1

private theorem gaussianReal_map_affineInverse {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (γ : Measure ℝ).map (fun x => a⁻¹*(x-b)) =
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (a*heatDensity 1 (b+a*y))) := by
  let v : ℝ≥0 := NNReal.mk ((a⁻¹)^2) (sq_nonneg _)
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
    exact (pow_ne_zero _ (inv_ne_zero ha.ne')) h'
  change (γ : Measure ℝ).map ((fun x => a⁻¹*x) ∘ (fun x => x-b)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_sub_const,
    gaussianReal_map_const_mul,mul_one,zero_sub,gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext y
  rw [gaussianPDF_def]
  unfold gaussianPDFReal heatDensity
  change ENNReal.ofReal _ = ENNReal.ofReal _
  apply congrArg ENNReal.ofReal
  change (Real.sqrt (2*Real.pi*(a⁻¹)^2))⁻¹ *
      Real.exp (-(y-a⁻¹*(-b))^2/(2*(a⁻¹)^2)) = _
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq (inv_nonneg.mpr ha.le),
    mul_inv,inv_inv,mul_one]
  have he : -(y-a⁻¹*(-b))^2/(2*(a⁻¹)^2) = -(b+a*y)^2/2 := by
    field_simp [ha.ne']
    ring
  rw [he]
  ring

private theorem integrable_gaussianAffineDensity {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun y => a*heatDensity 1 (b+a*y)) volume := by
  let g := fun y => a*heatDensity 1 (b+a*y)
  have hM : Measurable g := by unfold g heatDensity; fun_prop
  have hMass : (∫⁻ y, ENNReal.ofReal (g y)) = 1 := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) (gaussianReal_map_affineInverse ha b)
    change ((γ : Measure ℝ).map (fun x => a⁻¹*(x-b))) univ =
      (volume.withDensity (fun y => ENNReal.ofReal (g y))) univ at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    haveI : IsProbabilityMeasure ((γ : Measure ℝ).map (fun x => a⁻¹*(x-b))) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    simpa only [measure_univ] using h.symm
  have hI := integrable_toReal_of_lintegral_ne_top (μ := volume)
    (ENNReal.measurable_ofReal.comp hM).aemeasurable (by
      change (∫⁻ y, ENNReal.ofReal (g y)) ≠ ⊤
      rw [hMass]
      simp)
  apply hI.congr
  exact ae_of_all _ fun y => ENNReal.toReal_ofReal (by unfold g heatDensity; positivity)

def hermiteEdgeUnspace (n : ℕ) (x : ℝ) : ℝ :=
  ((n:ℝ)^(-(1/6:ℝ)))⁻¹*(x-2*Real.sqrt n)

private theorem hermiteEdgeSpace_unspace {n : ℕ} (hn : 0 < n) (x : ℝ) :
    hermiteEdgeSpace n (hermiteEdgeUnspace n x) = x := by
  have h : 0 < (n:ℝ)^(-(1/6:ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  unfold hermiteEdgeSpace hermiteEdgeUnspace
  rw [← mul_assoc,mul_inv_cancel₀ h.ne',one_mul,add_sub_cancel]

def rescaledHermiteSiteDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s x : ι → ℝ) : ℝ :=
  (Matrix.of fun i j => rescaledExtendedHermiteKernel n (s i) (x i) (s j) (x j)).det

/-- The spatial edge Jacobians multiply the correlation determinant,
and the temporal gauge drops out of its determinant. -/
theorem rescaledHermiteSiteDet_eq_jacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s x : ι → ℝ) :
    rescaledHermiteSiteDet n s x =
      (∏ i, (n:ℝ)^(-(1/6:ℝ))*heatDensity 1 (hermiteEdgeSpace n (x i))) *
        hermiteSiteDet n (fun i => s i*hermiteEdgeStep n) (fun i => hermiteEdgeSpace n (x i)) := by
  let a := (n:ℝ)^(-(1/6:ℝ))
  let u (i : ι) := Real.sqrt (heatDensity 1 (hermiteEdgeSpace n (x i)))
  let g (i : ι) := (n:ℝ)*s i*hermiteEdgeStep n
  let V : Matrix ι ι ℝ := Matrix.of fun i j =>
    extendedHermiteKernel n (s i*hermiteEdgeStep n) (hermiteEdgeSpace n (x i))
      (s j*hermiteEdgeStep n) (hermiteEdgeSpace n (x j))
  let L := fun i => Real.exp (-g i)*u i
  let R := fun i => Real.exp (g i)*u i
  have hEach (i : ι) : L i*R i = heatDensity 1 (hermiteEdgeSpace n (x i)) := by
    dsimp only [L,R,u]
    rw [show Real.exp (-g i)*Real.sqrt (heatDensity 1 (hermiteEdgeSpace n (x i)))*
        (Real.exp (g i)*Real.sqrt (heatDensity 1 (hermiteEdgeSpace n (x i)))) =
      (Real.exp (-g i)*Real.exp (g i))*(Real.sqrt (heatDensity 1 (hermiteEdgeSpace n (x i))))^2 by ring,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,Real.sq_sqrt (by unfold heatDensity; positivity)]
  have hMat : Matrix.of (fun i j =>
      rescaledExtendedHermiteKernel n (s i) (x i) (s j) (x j)) =
      a • (diagonal L*V*diagonal R) := by
    ext i j
    simp only [rescaledExtendedHermiteKernel,Matrix.of_apply,Matrix.smul_apply,
      Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul,a,V,L,R,u]
    rw [show Real.exp (-(n:ℝ)*(s i-s j)*hermiteEdgeStep n) =
        Real.exp (-g i)*Real.exp (g j) by
      rw [← Real.exp_add]
      congr 1
      dsimp [g]
      ring]
    ring
  unfold rescaledHermiteSiteDet hermiteSiteDet
  rw [hMat,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show a ^ Fintype.card ι * ((∏ i, L i) * V.det * ∏ i, R i) =
    a ^ Fintype.card ι * ((∏ i, L i) * ∏ i, R i) * V.det by ring]
  rw [← Finset.prod_mul_distrib]
  simp_rw [hEach]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

/-- The finite soft-edge coordinates of the actual Dyson bridge have
the rescaled Hermite correlations with respect to Lebesgue measure. -/
theorem lintegral_softEdgeSelectionSum_eq_correlation {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} (hn : 0 < n)
    {t : Fin (m+1) → ℝ} (ht : StrictMono t) (τ : ι → Fin (m+1))
    (hCount : ∀ j, siteCount (fun i => t (τ i)*hermiteEdgeStep n)
      (t j*hermiteEdgeStep n) ≤ n)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, hermiteSelectionSum (n := n) τ f (fun i j => hermiteEdgeUnspace n
        (observeStationaryDysonBridgeList (fun i => t i*hermiteEdgeStep n) p i j))
      ∂hermitianBridgeFamilyMeasure n) =
      ∫⁻ x, ENNReal.ofReal (rescaledHermiteSiteDet n (t ∘ τ) x)*f x
        ∂Measure.pi fun _ : ι => volume := by
  let a := (n:ℝ)^(-(1/6:ℝ))
  let b := 2*Real.sqrt (n:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  let e (z : ι → ℝ) (i : ι) := hermiteEdgeUnspace n (z i)
  have he : Measurable e := Measurable.of_eval fun i => by
    unfold e hermiteEdgeUnspace
    fun_prop
  let X (x : ι → ℝ) (i : ι) := hermiteEdgeSpace n (x i)
  have hX (i : ι) : Measurable (fun x => X x i) := by
    unfold X hermiteEdgeSpace
    fun_prop
  let t' : Fin (m+1) → ℝ := fun i => t i*hermiteEdgeStep n
  have ht' : StrictMono t' := fun _ _ h => mul_lt_mul_of_pos_right (ht h) (hermiteEdgeStep_pos hn)
  let D (x : ι → ℝ) := hermiteSiteDet n (t' ∘ τ) (X x)
  have hD : Measurable D := measurable_hermiteSiteDet _ _ hX
  let F (x : ι → ℝ) := ENNReal.ofReal (D x)*f x
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp hD).mul hf
  have h := lintegral_hermiteSelectionSum_eq_correlation ht' τ hCount (hf.comp he)
  refine h.trans ?_
  have hXE (x : ι → ℝ) : X (e x) = x := funext fun i => hermiteEdgeSpace_unspace hn (x i)
  change (∫⁻ x, ENNReal.ofReal (hermiteSiteDet n (t' ∘ τ) x)*f (e x)
    ∂Measure.pi fun _ : ι => γ) = _
  have hPoint (x : ι → ℝ) : ENNReal.ofReal (hermiteSiteDet n (t' ∘ τ) x)*f (e x) = F (e x) := by
    simp only [F,D,hXE]
  simp_rw [hPoint]
  rw [← lintegral_map hF he]
  let w (y : ℝ) := a*heatDensity 1 (hermiteEdgeSpace n y)
  have hW (y : ℝ) : 0 ≤ w y := by unfold w heatDensity; positivity
  have hWI : Integrable w volume := integrable_gaussianAffineDensity ha b
  have hWM : Measurable w := by unfold w hermiteEdgeSpace heatDensity; fun_prop
  have hMap : (Measure.pi fun _ : ι => γ).map e =
      (Measure.pi fun _ : ι => volume).withDensity (fun x => ENNReal.ofReal (∏ i, w (x i))) := by
    rw [Measure.pi_map_pi (fun _ => (show Measurable (hermiteEdgeUnspace n) from by
      unfold hermiteEdgeUnspace
      fun_prop).aemeasurable)]
    simp_rw [show (γ : Measure ℝ).map (hermiteEdgeUnspace n) = volume.withDensity
      (fun x => ENNReal.ofReal (w x)) from gaussianReal_map_affineInverse ha b]
    exact measure_pi_withRealDensity volume hWI hW
  have hWeight : Measurable (fun x : ι → ℝ => ENNReal.ofReal (∏ i, w (x i))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_fun_prod _ fun i _ => hWM.comp (measurable_pi_apply i))
  rw [hMap,lintegral_withDensity_eq_lintegral_mul _ hWeight hF]
  apply lintegral_congr_ae (ae_of_all _ fun x => ?_)
  change ENNReal.ofReal (∏ i, w (x i))*(ENNReal.ofReal (D x)*f x) =
    ENNReal.ofReal (rescaledHermiteSiteDet n (t ∘ τ) x)*f x
  rw [rescaledHermiteSiteDet_eq_jacobian n,ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => hW (x i)),mul_assoc]
  rfl

end

end AggarwalHuang
