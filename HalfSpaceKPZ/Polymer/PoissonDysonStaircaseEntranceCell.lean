module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonEntrance
public import HalfSpaceKPZ.Polymer.PoissonDysonCellLimit
public import HalfSpaceKPZ.Polymer.BrownianDysonEquallySpacedEntrance

/-! # The diffusive ceiling-cell density from the actual Poisson staircase -/

noncomputable section
public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Matrix

namespace HalfSpaceKPZ.Polymer

private theorem det_vandermonde_finVal (m : ℕ) :
    (Matrix.vandermonde (fun i : Fin m ↦ (i.val:ℝ))).det = ∏ i : Fin m, (i.val.factorial:ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial,Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (i.factorial:ℝ))]
    exact_mod_cast (Nat.prod_range_succ_factorial m).symm

/-- The exact Dyson atom from the consecutive staircase starting row. -/
theorem oyPoissonDysonTransition_staircase {m : ℕ} (rate : ℝ≥0) (d : ℝ)
    (a b : OYParticleConfiguration m) (ha : a.level = Fin.val)
    (hr : 0 < ((rate:ℝ)*d).toNNReal) :
    let r := ((rate:ℝ)*d).toNNReal
    oyPoissonDysonTransition rate d a b =
      (oyParticleVandermonde b)^2 / (((r:ℝ)^(∑ i : Fin m, i.val)) *
        ∏ i : Fin m, (i.val.factorial:ℝ)) * (∏ i, (poissonMeasure r).real {b.level i}) := by
  dsimp only
  rw [oyPoissonDysonTransition,oyPoissonNonintersectingTransition,ha,
    det_oyPoissonAtom_consecutiveStart hr,Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
  have hA : oyParticleVandermonde a = ∏ i : Fin m, (i.val.factorial:ℝ) := by
    rw [oyParticleVandermonde,ha,det_vandermonde_finVal]
  rw [hA]
  change (_ * oyParticleVandermonde b * _) * (oyParticleVandermonde b / _) = _
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem det_vandermonde_lattice_center_eq {m N : ℕ} (hN : 0 < N) (t : ℝ) (b : OYParticleConfiguration m) :
    oyParticleVandermonde b = (√(N:ℝ))^(∑ i : Fin m, i.val) *
      (Matrix.vandermonde (poissonDysonCenter N t b)).det := by
  let d := √(N:ℝ)
  have hd : d ≠ 0 := (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hC : (fun i : Fin m ↦ (b.level i:ℝ)) = fun i ↦ d*poissonDysonCenter N t b i + (N:ℝ)*t := by
    funext i
    change _ = d*(((b.level i:ℝ)-(N:ℝ)*t)/d)+(N:ℝ)*t
    rw [← mul_div_assoc,mul_comm d,mul_div_cancel_right₀ _ hd,sub_add_cancel]
  have hS : Matrix.vandermonde (fun i ↦ d * poissonDysonCenter N t b i) =
      Matrix.of (fun i j ↦ d^j.val*(Matrix.vandermonde (poissonDysonCenter N t b)) i j) := by
    ext i j
    simp only [Matrix.vandermonde,Matrix.of_apply,mul_pow]
  rw [oyParticleVandermonde,hC,Matrix.det_vandermonde_add,hS,Matrix.det_mul_row,Finset.prod_pow_eq_pow_sum]

private theorem tendsto_poissonDysonLevel_div_of_center {m : ℕ} {t : ℝ} (b : ℕ → OYParticleConfiguration m)
    (i : Fin m) {y : ℝ} (h : Tendsto (fun N ↦ poissonDysonCenter N t (b N) i) atTop (𝓝 y)) :
    Tendsto (fun N : ℕ ↦ ((b N).level i:ℝ)/N) atTop (𝓝 t) := by
  have hScale := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun N : ℕ ↦ poissonDysonCenter N t (b N) i*(√(N:ℝ))⁻¹+t)
      atTop (𝓝 t) := by
    simpa only [mul_zero,zero_add,Function.comp_apply] using (h.mul hScale).add (tendsto_const_nhds (x := t))
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  rw [poissonDysonCenter,div_eq_mul_inv _ (√(N:ℝ)),mul_assoc,← mul_inv,Real.mul_self_sqrt hn.le]
  field_simp
  exact sub_add_cancel _ _

/-- The diffusive atom limit holds for the true staircase at time zero and
bounded perturbations of the observation clock, including floor-grid times. -/
theorem tendsto_scaled_oyPoissonDysonTransition_staircase_atRate {m : ℕ} {t : ℝ} (ht : 0 < t)
    (rate : ℕ → ℝ≥0) {B : ℝ} (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*t-(N:ℝ)*t| ≤ B)
    (a : OYParticleConfiguration m) (ha : a.level = Fin.val) (b : ℕ → OYParticleConfiguration m)
    (y : Fin m → ℝ) (hb : Tendsto (fun N ↦ poissonDysonCenter N t (b N)) atTop (𝓝 y)) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^m * oyPoissonDysonTransition (rate N) t a (b N)) atTop
      (𝓝 (brownianDysonEntranceDensity t.toNNReal y)) := by
  let r (N : ℕ) := ((rate N:ℝ)*t).toNNReal
  let q := ∑ i : Fin m, i.val
  let A := ∏ i : Fin m, (i.val.factorial:ℝ)
  let V (N : ℕ) := (Matrix.vandermonde (poissonDysonCenter N t (b N))).det
  have hNN (N : ℕ) : (r N:ℝ) = (rate N:ℝ)*t := Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) ht.le)
  have hR : Tendsto (fun N : ℕ ↦ (r N:ℝ)/N) atTop (𝓝 t) := by
    have hδ : Tendsto (fun N : ℕ ↦ ((r N:ℝ)-(N:ℝ)*t)/(N:ℝ)) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [Real.dist_eq,sub_zero]
      have hInv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        (by simpa only [Function.comp_def,mul_zero] using hInv.const_mul B)
      filter_upwards [hr] with N hN
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),hNN,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hN (Nat.cast_nonneg _)
    apply (show Tendsto (fun N : ℕ ↦ ((r N:ℝ)-(N:ℝ)*t)/(N:ℝ)+t) atTop (𝓝 t) from by
      simpa only [zero_add] using hδ.add_const t).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    field_simp
    ring
  have hV : Tendsto V atTop (𝓝 (Matrix.vandermonde y).det) := by
    have hC : Continuous (fun v : Fin m → ℝ ↦ (Matrix.vandermonde v).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (continuous_apply i).pow j.val
    exact hC.continuousAt.tendsto.comp hb
  have hAtoms : Tendsto (fun N : ℕ ↦ ∏ i : Fin m, √(N:ℝ)*(poissonMeasure (r N)).real {(b N).level i})
      atTop (𝓝 (∏ i, heatKernel t.toNNReal (y i))) := by
    refine tendsto_finsetProd univ fun i _ ↦ tendsto_sqrt_mul_poissonMeasure_real_singleton_boundedRate ht r
      (hr.mono fun N hN ↦ by rwa [hNN]) (tendsto_poissonDysonLevel_div_of_center b i (tendsto_pi_nhds.mp hb i))
      (tendsto_pi_nhds.mp hb i)
  have hA : A ≠ 0 := (prod_pos fun _ _ ↦ by positivity).ne'
  have h := (hAtoms.mul (hV.pow 2)).div (((hR.pow q).mul_const A)) (mul_ne_zero (pow_ne_zero _ ht.ne') hA)
  rw [show (∏ i, heatKernel t.toNNReal (y i))*(Matrix.vandermonde y).det^2/(t^q*A) =
      brownianDysonEntranceDensity t.toNNReal y from by
    rw [brownianDysonEntranceDensity,Real.coe_toNNReal _ ht.le]] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),hR.eventually_const_lt ht] with N hN hRN
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hPos : 0 < r N := NNReal.coe_pos.mp ((div_pos_iff_of_pos_right hn).mp hRN)
  have hdet := det_vandermonde_lattice_center_eq hN t (b N)
  rw [oyPoissonDysonTransition_staircase _ _ _ _ ha hPos]
  change (∏ i, √(N:ℝ)*(poissonMeasure (r N)).real {(b N).level i})*V N^2/
    (((r N:ℝ)/(N:ℝ))^q*A) = (√(N:ℝ))^m * (oyParticleVandermonde (b N)^2/((r N:ℝ)^q*A)*_)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hdet,div_pow,mul_pow,
    ← pow_mul,Nat.mul_comm q 2,pow_mul,sq_sqrt hn.le]
  have hR' : (r N:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hPos).ne'
  field_simp
  ring

/-- The exact finite cell density from the Poisson staircase converges
pointwise to the ordered Brownian Dyson entrance, including unordered rows. -/
theorem tendsto_poissonDysonCellDensity_staircase_atRate {m : ℕ} {t : ℝ} (ht : 0 < t)
    (rate : ℕ → ℝ≥0) {B : ℝ} (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*t-(N:ℝ)*t| ≤ B)
    (a : OYParticleConfiguration m) (ha : a.level = Fin.val) (y : Fin m → ℝ) :
    Tendsto (fun N : ℕ ↦ poissonDysonCellDensityAtRate N (rate N) 0 t a y) atTop
      (𝓝 (brownianDysonOrderedEntranceDensity t.toNNReal y)) := by
  let l (N : ℕ) (i : Fin m) := oyPoissonSpatialGridRank N t (y i)
  let good (N : ℕ) := (∀ i, 0≤l N i) ∧ StrictMono (fun i ↦ (l N i).toNat)
  by_cases hy : StrictMono y
  · let b (N : ℕ) : OYParticleConfiguration m :=
      if h : good N then ⟨fun i ↦ (l N i).toNat,h.2⟩ else a
    have hg : ∀ᶠ N in atTop, good N := eventually_poissonDysonCell_valid ht y hy
    have hb : Tendsto (fun N ↦ poissonDysonCenter N t (b N)) atTop (𝓝 y) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply (tendsto_oyPoissonSpatialGridRank_center t (y i)).congr'
      filter_upwards [hg] with N hN
      have hc : ((l N i).toNat:ℝ)=(l N i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hN.1 i)
      simp only [poissonDysonCenter,b,dite_eq_left hN,hc]
      rfl
    rw [brownianDysonOrderedEntranceDensity,ite_eq_left hy]
    apply (ENNReal.tendsto_ofReal (tendsto_scaled_oyPoissonDysonTransition_staircase_atRate ht rate hr a ha b y hb)).congr'
    filter_upwards [hg] with N hN
    have hN' : (∀ i, 0≤oyPoissonSpatialGridRank N t (y i)) ∧
        StrictMono (fun i ↦ (oyPoissonSpatialGridRank N t (y i)).toNat) := hN
    simp only [poissonDysonCellDensityAtRate,b,dite_eq_left hN,dite_eq_left hN',l,sub_zero]
  · rw [brownianDysonOrderedEntranceDensity,ite_eq_right hy]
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
      change (0:ℝ≥0∞) = poissonDysonCellDensityAtRate N (rate N) 0 t a y
      have hN : ¬ ((∀ i, 0≤oyPoissonSpatialGridRank N t (y i)) ∧
          StrictMono (fun i ↦ (oyPoissonSpatialGridRank N t (y i)).toNat)) := hneg N
      simp only [poissonDysonCellDensityAtRate,dite_eq_right hN]

end HalfSpaceKPZ.Polymer
