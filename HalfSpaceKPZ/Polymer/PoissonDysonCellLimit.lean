module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialCellLimit
public import HalfSpaceKPZ.Polymer.PoissonDysonClockPerturbation
public import HalfSpaceKPZ.Polymer.OConnellYorDysonPoissonization
public import HalfSpaceKPZ.Polymer.BrownianDysonKernel

/-! # Diffusive cell density of the genuine Poisson Dyson transition -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped Classical ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Center and scale a particle configuration observed at macroscopic
clock time `s`. -/
@[expose] def poissonDysonCenter {m : ℕ} (N : ℕ) (s : ℝ) (a : OYParticleConfiguration m) : Fin m → ℝ :=
  fun i ↦ ((a.level i:ℝ)-(N:ℝ)*s)/√(N:ℝ)

private theorem tendsto_poissonDysonLevel_div_of_center {m : ℕ} {s : ℝ}
    (a : ℕ → OYParticleConfiguration m) (i : Fin m) {x : ℝ}
    (h : Tendsto (fun N ↦ poissonDysonCenter N s (a N) i) atTop (𝓝 x)) :
    Tendsto (fun N ↦ ((a N).level i:ℝ)/N) atTop (𝓝 s) := by
  have hScale := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun N : ℕ ↦ poissonDysonCenter N s (a N) i*(√(N:ℝ))⁻¹+s)
      atTop (𝓝 s) := by
    simpa only [mul_zero,zero_add,Function.comp_apply] using (h.mul hScale).add (tendsto_const_nhds (x := s))
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  rw [poissonDysonCenter,div_eq_mul_inv _ (√(N:ℝ)),mul_assoc,← mul_inv,Real.mul_self_sqrt hn.le]
  field_simp
  exact sub_add_cancel _ _

private theorem det_vandermonde_poissonDysonCenter {m : ℕ} (N : ℕ) (s : ℝ) (a : OYParticleConfiguration m) :
    (Matrix.vandermonde (poissonDysonCenter N s a)).det =
      oyParticleVandermonde a / (∏ i : Fin m, ∏ _j ∈ Ioi i, √(N:ℝ)) := by
  simp only [poissonDysonCenter,oyParticleVandermonde,Matrix.det_vandermonde,← sub_div,
    sub_sub_sub_cancel_right,prod_div_distrib]

private theorem oyParticleVandermonde_ratio_center {m : ℕ} {N : ℕ} (hN : 0<N) (s t : ℝ)
    (a b : OYParticleConfiguration m) :
    oyParticleVandermonde b/oyParticleVandermonde a =
      (Matrix.vandermonde (poissonDysonCenter N t b)).det /
        (Matrix.vandermonde (poissonDysonCenter N s a)).det := by
  rw [det_vandermonde_poissonDysonCenter,det_vandermonde_poissonDysonCenter,
    div_div_div_cancel_right₀ (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun _ _ ↦
      (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')]

private theorem det_vandermonde_pos_of_ordered {m : ℕ} {x : Fin m → ℝ} (hx : StrictMono x) :
    0<(Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact prod_pos fun i _ ↦ prod_pos fun j hj ↦ sub_pos.mpr (hx (mem_Ioi.mp hj))

/-- Moving-start and moving-endpoint Poisson Dyson atoms have the
Brownian Dyson density after multiplication by the inverse cell volume. -/
theorem tendsto_scaled_oyPoissonDysonTransition_atRate {m : ℕ} {s t : ℝ} (hst : s<t)
    (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t-s)-(N:ℝ)*(t-s)|≤B)
    (a b : ℕ → OYParticleConfiguration m) (x y : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x))
    (hb : Tendsto (fun N ↦ poissonDysonCenter N t (b N)) atTop (𝓝 y)) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^m * oyPoissonDysonTransition (rate N) (t-s) (a N) (b N)) atTop
      (𝓝 (brownianDysonTransitionDensity (t-s).toNNReal x y)) := by
  have hLocal := tendsto_oyPoissonNonintersectingTransition_atRate (sub_pos.mpr hst) rate hr a b x y (by
      intro i j
      simpa only [← sub_div] using
        (tendsto_poissonDysonLevel_div_of_center b j (tendsto_pi_nhds.mp hb j)).sub
          (tendsto_poissonDysonLevel_div_of_center a i (tendsto_pi_nhds.mp ha i))) (by
      intro i j
      refine ((tendsto_pi_nhds.mp hb j).sub (tendsto_pi_nhds.mp ha i)).congr' ?_
      exact Eventually.of_forall (fun N ↦ by dsimp only [poissonDysonCenter]; rw [← sub_div]; ring))
  have hDet : Continuous (fun v : Fin m → ℝ ↦ (Matrix.vandermonde v).det) := by
    rw [show (fun v : Fin m → ℝ ↦ (Matrix.vandermonde v).det) =
      (fun v ↦ ∏ i, ∏ j ∈ Ioi i, (v j-v i)) from funext (fun _ ↦ Matrix.det_vandermonde _)]
    exact continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦
      (continuous_apply j).sub (continuous_apply i)
  have hRatio := (hDet.continuousAt.tendsto.comp hb).div (hDet.continuousAt.tendsto.comp ha)
    (det_vandermonde_pos_of_ordered hx).ne'
  have he : oyGaussianTransition (t-s) x y = brownianDeterminantTransition (t-s).toNNReal x y := rfl
  rw [brownianDysonTransitionDensity,mul_comm,← he]
  apply (hLocal.mul hRatio).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change _ * ((Matrix.vandermonde (poissonDysonCenter N t (b N))).det/
    (Matrix.vandermonde (poissonDysonCenter N s (a N))).det) = _
  rw [← oyParticleVandermonde_ratio_center hN,oyPoissonDysonTransition,mul_assoc]

/-- Spread each endpoint atom uniformly over its diffusive ceiling cell.
Negative and nonordered lattice levels have zero mass. -/
@[expose] def poissonDysonCellDensityAtRate {m : ℕ} (N : ℕ) (rate : ℝ≥0) (s t : ℝ) (a : OYParticleConfiguration m)
    (y : Fin m → ℝ) : ℝ≥0∞ :=
  let l := fun i ↦ oyPoissonSpatialGridRank N t (y i)
  if h : (∀ i, 0≤l i) ∧ StrictMono (fun i ↦ (l i).toNat) then
    ENNReal.ofReal ((√(N:ℝ))^m*oyPoissonDysonTransition rate (t-s) a ⟨_,h.2⟩)
  else 0

/-- Ceiling density with the usual diffusive clock rate. -/
@[expose] def poissonDysonCellDensity {m : ℕ} (N : ℕ) (s t : ℝ) (a : OYParticleConfiguration m)
    (y : Fin m → ℝ) : ℝ≥0∞ := poissonDysonCellDensityAtRate N (N:ℝ≥0) s t a y

theorem eventually_poissonDysonCell_valid {m : ℕ} {t : ℝ} (ht : 0<t)
    (y : Fin m → ℝ) (hy : StrictMono y) :
    ∀ᶠ N in atTop, (∀ i, 0≤oyPoissonSpatialGridRank N t (y i)) ∧
      StrictMono (fun i ↦ (oyPoissonSpatialGridRank N t (y i)).toNat) := by
  let l (N : ℕ) (i : Fin m) := oyPoissonSpatialGridRank N t (y i)
  have hn (i : Fin m) : ∀ᶠ N in atTop, 0≤l N i := by
    filter_upwards [(tendsto_oyPoissonSpatialGridRank_div t (y i)).eventually_const_lt ht] with N h
    have hPos := (div_pos_iff.mp h).resolve_right fun hn ↦ (Nat.cast_nonneg N).not_gt hn.2
    exact_mod_cast hPos.1.le
  have ho (i j : Fin m) : ∀ᶠ N in atTop, i<j → l N i<l N j := by
    by_cases hij : i<j
    · filter_upwards [(tendsto_oyPoissonSpatialGridRank_center t (y i)).eventually_lt
        (tendsto_oyPoissonSpatialGridRank_center t (y j)) (hy hij),eventually_gt_atTop (0:ℕ)] with N h hN
      intro _
      change ((l N i:ℝ)-(N:ℝ)*t)/√(N:ℝ)<((l N j:ℝ)-(N:ℝ)*t)/√(N:ℝ) at h
      rw [div_lt_div_iff_of_pos_right (sqrt_pos.mpr (Nat.cast_pos.mpr hN)),sub_lt_sub_iff_right] at h
      exact_mod_cast h
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  filter_upwards [eventually_all.mpr hn,eventually_all.mpr (fun i ↦ eventually_all.mpr (ho i))] with N hN hO
  exact ⟨hN,fun i j hij ↦ (Int.toNat_lt_toNat (lt_of_le_of_lt (hN i) (hO i j hij))).mpr (hO i j hij)⟩

/-- Pointwise diffusive convergence of the normalized cell density at
both strictly ordered and unordered terminal rows. -/
theorem tendsto_poissonDysonCellDensity_atRate {m : ℕ} {s t : ℝ} (hst : s<t) (ht : 0<t)
    (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t-s)-(N:ℝ)*(t-s)|≤B)
    (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x)) (y : Fin m → ℝ) :
    Tendsto (fun N ↦ poissonDysonCellDensityAtRate N (rate N) s t (a N) y) atTop
      (𝓝 (brownianDysonDensity (t-s).toNNReal x y)) := by
  let l (N : ℕ) (i : Fin m) := oyPoissonSpatialGridRank N t (y i)
  let good (N : ℕ) := (∀ i, 0≤l N i) ∧ StrictMono (fun i ↦ (l N i).toNat)
  by_cases hy : StrictMono y
  · let b (N : ℕ) : OYParticleConfiguration m :=
      if h : good N then ⟨fun i ↦ (l N i).toNat,h.2⟩ else oyConsecutiveParticleConfiguration m 0
    have hg : ∀ᶠ N in atTop, good N := eventually_poissonDysonCell_valid ht y hy
    have hb : Tendsto (fun N ↦ poissonDysonCenter N t (b N)) atTop (𝓝 y) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply (tendsto_oyPoissonSpatialGridRank_center t (y i)).congr'
      filter_upwards [hg] with N hN
      have hc : ((l N i).toNat:ℝ)=(l N i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hN.1 i)
      simp only [poissonDysonCenter,b,dite_eq_left hN,hc]
      rfl
    rw [brownianDysonDensity,ite_eq_left hy]
    apply (ENNReal.tendsto_ofReal (tendsto_scaled_oyPoissonDysonTransition_atRate hst rate hr a b x y hx ha hb)).congr'
    filter_upwards [hg] with N hN
    have hN' : (∀ i, 0≤oyPoissonSpatialGridRank N t (y i)) ∧
        StrictMono (fun i ↦ (oyPoissonSpatialGridRank N t (y i)).toNat) := hN
    simp only [poissonDysonCellDensityAtRate,b,dite_eq_left hN,dite_eq_left hN',l]
  · rw [brownianDysonDensity,ite_eq_right hy]
    simp only [StrictMono] at hy
    push Not at hy
    obtain ⟨i,j,hij,hle⟩ := hy
    have hneg (N : ℕ) : ¬good N := by
      intro h
      have hL : l N j≤l N i := Int.ceil_mono (add_le_add_right
        (mul_le_mul_of_nonneg_left hle (sqrt_nonneg (N:ℝ))) _)
      exact (not_lt_of_ge (Int.toNat_le_toNat hL)) (h.2 hij)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun N ↦ by
      change (0:ℝ≥0∞) = poissonDysonCellDensityAtRate N (rate N) s t (a N) y
      have hN : ¬ ((∀ i, 0≤oyPoissonSpatialGridRank N t (y i)) ∧
          StrictMono (fun i ↦ (oyPoissonSpatialGridRank N t (y i)).toNat)) := hneg N
      simp only [poissonDysonCellDensityAtRate,dite_eq_right hN]

end HalfSpaceKPZ.Polymer
