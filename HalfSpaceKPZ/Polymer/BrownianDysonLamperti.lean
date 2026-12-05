module

public import HalfSpaceKPZ.Polymer.HermitePhysicalPathLaw
public import HalfSpaceKPZ.Polymer.GelfandTsetlinHeatIntertwining
public import HalfSpaceKPZ.Polymer.OUConsecutiveGridDisintegration

/-! # Brownian Dyson coordinates for ordered Hermite paths -/

noncomputable section

public section

open MeasureTheory Set Real
open scoped NNReal ENNReal Matrix

namespace HalfSpaceKPZ.Polymer

private theorem det_vandermonde_mul_coordinates {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    (Matrix.vandermonde (fun i ↦ a*x i)).det =
      (∏ i : Fin n, a^i.val) * (Matrix.vandermonde x).det := by
  rw [show Matrix.vandermonde (fun i ↦ a*x i) =
      Matrix.of (fun i j ↦ a^j.val * Matrix.vandermonde x i j) by
        ext i j
        simp [Matrix.vandermonde, mul_pow]]
  rw [Matrix.det_mul_row]

private theorem elapsedClock_sub_eq (s t : ℝ) :
    ouBrownianClockReal t-ouBrownianClockReal s = exp (2*t)-exp (2*s) := by
  unfold ouBrownianClockReal
  ring

/-- All-rank ordered transition under the Lamperti space and time change.
The only Jacobian is that of the new arrival coordinates. -/
theorem brownianDysonTransitionDensity_lamperti {n : ℕ} {s t : ℝ} (hst : s < t)
    {x : Fin n → ℝ} (hx : Function.Injective x) (y : Fin n → ℝ) :
    brownianDysonTransitionDensity (exp (2*t)-exp (2*s)).toNNReal
      (fun i ↦ exp s*x i) (fun i ↦ exp t*y i) =
      (exp t)⁻¹^n * ouOrderedTransitionDensity (t-s) x y := by
  have hM : (Matrix.of fun i j ↦ heatKernel (exp (2*t)-exp (2*s)).toNNReal
        (exp t*y j-exp s*x i)) =
      (exp t)⁻¹ • (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel (exp (-(t-s))) (x i) (y j)) := by
    ext i j
    simpa [Matrix.smul_apply, smul_eq_mul, fullChainKernel, ouElapsedKernel, elapsedClock_sub_eq]
      using fullChainKernel_ouBrownianClockReal hst (x i) (y j)
  have hExp : exp s = exp t * exp (-(t-s)) := by
    rw [← exp_add]
    congr 1
    ring
  have hP : (∏ i : Fin n, (exp s)^i.val) =
      (∏ i : Fin n, (exp t)^i.val) * ∏ i : Fin n, (exp (-(t-s)))^i.val := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← mul_pow, ← hExp]
  have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hT := (Finset.prod_pos fun i : Fin n ↦ fun (_ : i ∈ Finset.univ) ↦ pow_pos (exp_pos t) i.val).ne'
  have hR := (Finset.prod_pos fun i : Fin n ↦ fun (_ : i ∈ Finset.univ) ↦
    pow_pos (exp_pos (-(t-s))) i.val).ne'
  have hF : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold brownianDysonTransitionDensity brownianDeterminantTransition ouOrderedTransitionDensity
    noncollidingOUTransitionDensity
  rw [hM, Matrix.det_smul, Fintype.card_fin, det_vandermonde_mul_coordinates,
    det_vandermonde_mul_coordinates, hP]
  field_simp

/-- Ordered entrance density of Brownian Dyson particles coalescing at zero. -/
@[expose] def brownianDysonEntranceDensity {n : ℕ} (T : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  (∏ i, heatKernel T (x i)) * (Matrix.vandermonde x).det^2 /
    ((T : ℝ)^(∑ i : Fin n, i.val) * ∏ i : Fin n, (i.val.factorial : ℝ))

private theorem heatKernel_lamperti_initial (t x : ℝ) :
    heatKernel (exp (2*t)).toNNReal (exp t*x) = (exp t)⁻¹ * heatKernel 1 x := by
  have hE : exp (2*t) = (exp t)^2 := by rw [pow_two, ← exp_add]; congr 1; ring
  simp only [heatKernel_apply, Real.coe_toNNReal _ (exp_pos _).le, NNReal.coe_one]
  rw [hE, show 2 * π * exp t ^ 2 = (exp t)^2 * (2*π) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos t).le, mul_inv]
  have h : -(exp t*x)^2/(2*(exp t)^2) = -x^2/2 := by
    rw [show -(exp t*x)^2 = (exp t)^2 * (-x^2) by ring,
      show 2*((exp t)^2) = (exp t)^2*2 by ring, mul_div_mul_left _ _ (pow_ne_zero _ (exp_ne_zero t))]
  rw [h, mul_one, mul_one, mul_assoc]

/-- Exact Lamperti transport of the finite ordered Hermite entrance density. -/
theorem brownianDysonEntranceDensity_lamperti {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    brownianDysonEntranceDensity (exp (2*t)).toNNReal (fun i ↦ exp t*x i) =
      (exp t)⁻¹^n * hermiteDet x^2 := by
  have hE : exp (2*t) = (exp t)^2 := by rw [pow_two, ← exp_add]; congr 1; ring
  have hP : (∏ i : Fin n, (exp t)^i.val)^2 = exp (2*t)^(∑ i : Fin n, i.val) := by
    rw [Finset.prod_pow_eq_pow_sum, hE, ← pow_mul, ← pow_mul, mul_comm _ 2]
  have hQ : (∏ i : Fin n, (√(i.val.factorial : ℝ))⁻¹)^2 =
      (∏ i : Fin n, (i.val.factorial : ℝ))⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [inv_pow, sq_sqrt (by positivity : 0 ≤ ((Nat.factorial i.val) : ℝ))]
  have hA : (∏ i : Fin n, √(heatKernel 1 (x i)))^2 = ∏ i, heatKernel 1 (x i) := by
    rw [← Finset.prod_pow]
    simp_rw [sq_sqrt (heatKernel_nonneg 1 _)]
  have hNZ : (∏ i : Fin n, (i.val.factorial : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ by positivity).ne'
  rw [brownianDysonEntranceDensity, hermiteDet_eq_vandermonde, mul_pow, mul_pow, hQ, hA,
    det_vandermonde_mul_coordinates, mul_pow, hP, Real.coe_toNNReal _ (exp_pos _).le]
  simp_rw [heatKernel_lamperti_initial, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp



/-- Ordered Brownian Dyson density for a finite grid of positive times. -/
@[expose] def brownianDysonChainDensity {n k : ℕ} (T : Fin (k+1) → ℝ)
    (x : Fin (k+1) → Fin n → ℝ) : ℝ :=
  brownianDysonEntranceDensity (T 0).toNNReal (x 0) *
    ∏ j : Fin k, brownianDysonTransitionDensity (T j.succ - T j.castSucc).toNNReal
      (x j.castSucc) (x j.succ)

private def gridExpScale {J : Type*} {n : ℕ} (t : J → ℝ) (x : J → Fin n → ℝ) :
    J → Fin n → ℝ := fun j i ↦ exp (t j)*x j i

private theorem measurable_gridExpScale {J : Type*} {n : ℕ} (t : J → ℝ) :
    Measurable (gridExpScale (n := n) t) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ by
    change Measurable (fun x : J → Fin n → ℝ ↦ exp (t j)*x j i)
    have m : Measurable (fun x : J → Fin n → ℝ ↦ x j) := measurable_pi_apply j
    exact ((measurable_pi_apply i).comp m).const_mul _

private theorem gridExpScale_mem_iff {J : Type*} {n : ℕ} (t : J → ℝ) (x : J → Fin n → ℝ) :
    gridExpScale t x ∈ strictOUGridChamber J n ↔ x ∈ strictOUGridChamber J n := by
  simp only [gridExpScale, strictOUGridChamber, mem_ofPred_eq, StrictMono,
    mul_lt_mul_iff_right₀ (exp_pos _)]

private theorem pi_smul_eq {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, MeasureSpace (A j)] [∀ j, SigmaFinite (volume : Measure (A j))]
    (a : J → ℝ≥0) :
    Measure.pi (fun j : J ↦ (a j : ℝ≥0∞) • (volume : Measure (A j))) =
      (∏ j, (a j : ℝ≥0∞)) • (volume : Measure (∀ j, A j)) := by
  have (j : J) : SigmaFinite ((a j : ℝ≥0∞) • (volume : Measure (A j))) := SMul.sigmaFinite (a j)
  apply Measure.pi_eq
  intro s hs
  simp only [smul_apply, smul_eq_mul, volume_pi_pi, Finset.prod_mul_distrib]

private theorem map_volume_expScaleRow (n : ℕ) (s : ℝ) :
    Measure.map (fun x : Fin n → ℝ ↦ fun i ↦ exp s*x i) volume =
      ENNReal.ofReal ((exp s)⁻¹^n) • volume := by
  have h (i : Fin n) : (volume : Measure ℝ).map (fun x ↦ exp s*x) =
      ENNReal.ofReal ((exp s)⁻¹) • volume := by
    rw [Real.map_volume_mul_left (exp_ne_zero s), abs_of_pos (inv_pos.mpr (exp_pos s))]
  have hσ (i : Fin n) : SigmaFinite ((volume : Measure ℝ).map (fun x ↦ exp s*x)) := by
    rw [h i]
    exact SMul.sigmaFinite ((exp s)⁻¹.toNNReal)
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))).map _ = _
  rw [Measure.pi_map_pi (μ := fun _ ↦ (volume : Measure ℝ))
    (f := fun (_ : Fin n) (x : ℝ) ↦ exp s*x) (hμ := hσ) (fun _ ↦
    (measurable_id.const_mul (exp s)).aemeasurable)]
  have he : (fun _ : Fin n ↦ (volume : Measure ℝ).map (fun x ↦ exp s*x)) =
      fun _ ↦ ((exp s)⁻¹.toNNReal : ℝ≥0∞) • (volume : Measure ℝ) := funext h
  rw [he, pi_smul_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (exp s)⁻¹)]
  rfl

private theorem map_volume_gridExpScale {J : Type*} [Fintype J] (n : ℕ) (t : J → ℝ) :
    Measure.map (gridExpScale (n := n) t) volume =
      ENNReal.ofReal (∏ j, (exp (t j))⁻¹^n) • volume := by
  have hσ (j : J) : SigmaFinite (Measure.map (fun x : Fin n → ℝ ↦ fun i ↦ exp (t j)*x i) volume) := by
    rw [map_volume_expScaleRow]
    exact SMul.sigmaFinite (((exp (t j))⁻¹^n).toNNReal)
  change (Measure.pi (fun _ : J ↦ (volume : Measure (Fin n → ℝ)))).map
    (fun x j i ↦ exp (t j)*x j i) = _
  rw [Measure.pi_map_pi (f := fun j (x : Fin n → ℝ) i ↦ exp (t j)*x i)
    (hμ := hσ) (fun j ↦ (Measurable.of_eval fun i : Fin n ↦
    (measurable_pi_apply i).const_mul (exp (t j))).aemeasurable)]
  simp_rw [map_volume_expScaleRow]
  change Measure.pi (fun j ↦ (↑((exp (t j))⁻¹^n).toNNReal : ℝ≥0∞) • volume) = _
  rw [pi_smul_eq, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  rfl

private theorem brownianDysonChainDensity_lamperti {n k : ℕ} {t : Fin (k+1) → ℝ}
    (ht : StrictMono t) {x : Fin (k+1) → Fin n → ℝ} (hx : x ∈ strictOUGridChamber _ n) :
    brownianDysonChainDensity (fun j ↦ exp (2*t j)) (gridExpScale t x) =
      (∏ j, (exp (t j))⁻¹^n) * orderedOUChainDensity t x := by
  unfold brownianDysonChainDensity orderedOUChainDensity gridExpScale
  rw [brownianDysonEntranceDensity_lamperti (t 0) (x 0)]
  have h (j : Fin k) : brownianDysonTransitionDensity (exp (2*t j.succ)-exp (2*t j.castSucc)).toNNReal
      (fun i ↦ exp (t j.castSucc)*x j.castSucc i) (fun i ↦ exp (t j.succ)*x j.succ i) =
      (exp (t j.succ))⁻¹^n * ouOrderedTransitionDensity (t j.succ-t j.castSucc) (x j.castSucc) (x j.succ) :=
    brownianDysonTransitionDensity_lamperti (ht (Fin.castSucc_lt_succ (i := j))) (hx j.castSucc).injective _
  simp_rw [h, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_succ]
  ring

theorem measurable_brownianDysonChainDensity {n k : ℕ} (T : Fin (k+1) → ℝ) :
    Measurable (brownianDysonChainDensity (n := n) T) := by
  have mV : Measurable (fun z : Fin n → ℝ ↦ (Matrix.vandermonde z).det) := by
    apply Continuous.measurable
    apply Continuous.matrix_det
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).pow j.val
  unfold brownianDysonChainDensity brownianDysonEntranceDensity
    brownianDysonTransitionDensity brownianDeterminantTransition
  refine Measurable.mul ?_ (Finset.measurable_prod _ fun j _ ↦ Measurable.mul ?_ ?_)
  · apply Measurable.div _ measurable_const
    apply Measurable.mul (Finset.measurable_prod _ fun i _ ↦
      (continuous_heatKernel _).measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply 0)))
    exact (mV.comp (measurable_pi_apply 0)).pow_const _
  · exact (mV.comp (measurable_pi_apply j.succ)).div (mV.comp (measurable_pi_apply j.castSucc))
  · apply Continuous.measurable
    apply Continuous.matrix_det
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ (continuous_heatKernel _).comp ?_
    change Continuous (fun z : Fin (k+1) → Fin n → ℝ ↦ z j.succ b-z j.castSucc a)
    fun_prop

private theorem map_restrict_volume_gridExpScale {J : Type*} [Fintype J] (n : ℕ) (t : J → ℝ) :
    Measure.map (gridExpScale (n := n) t) (volume.restrict (strictOUGridChamber J n)) =
      ENNReal.ofReal (∏ j, (exp (t j))⁻¹^n) • volume.restrict (strictOUGridChamber J n) := by
  ext s hs
  have m := measurable_gridExpScale (n := n) t
  have hC : gridExpScale (n := n) t ⁻¹' strictOUGridChamber J n = strictOUGridChamber J n :=
    Set.ext (gridExpScale_mem_iff t)
  rw [Measure.map_apply m hs, Measure.restrict_apply (m hs), ← hC, ← Set.preimage_inter,
    ← Measure.map_apply m (hs.inter measurableSet_strictOUGridChamber), map_volume_gridExpScale,
    smul_apply, smul_apply, Measure.restrict_apply hs, hC]

/-- Push the actual ordered finite Hermite grid through the Lamperti chart.
The resulting law has the Brownian Dyson entrance and transition densities
at the corresponding positive times. -/
theorem map_hermitePhysicalPathLaw_lampertiGrid_eq_withDensity {k : ℕ}
    (n : ℕ) (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    (hermitePhysicalPathLaw n).toMeasure.map (fun f j (i : Fin (n+1)) ↦ exp (t j)*f (i.rev,t j)) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity (fun j ↦ exp (2*t j)) x)) := by
  let C := strictOUGridChamber (Fin (k+1)) (n+1)
  let ν := (volume : Measure (Fin (k+1) → Fin (n+1) → ℝ)).restrict C
  let g := gridExpScale (n := n+1) t
  let D (x : Fin (k+1) → Fin (n+1) → ℝ) := ENNReal.ofReal (orderedOUChainDensity t x)
  let B (x : Fin (k+1) → Fin (n+1) → ℝ) :=
    ENNReal.ofReal (brownianDysonChainDensity (fun j ↦ exp (2*t j)) x)
  let J := ∏ j, (exp (t j))⁻¹^(n+1)
  have hJ : 0 < J := Finset.prod_pos fun _ _ ↦ by positivity
  have mE : Measurable (fun (f : C(Fin (n+1) × ℝ,ℝ)) j (i : Fin (n+1)) ↦ f (i.rev,t j)) :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mg : Measurable g := measurable_gridExpScale t
  have mD : Measurable D := (measurable_orderedOUChainDensity t).ennreal_ofReal
  have mB : Measurable B := (measurable_brownianDysonChainDensity _).ennreal_ofReal
  have hm : ν.map g = ENNReal.ofReal J • ν := map_restrict_volume_gridExpScale (n+1) t
  have hD : ∀ᵐ x ∂ν, B (g x) = ENNReal.ofReal J * D x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_strictOUGridChamber] with x hx
    dsimp [B]
    rw [brownianDysonChainDensity_lamperti ht hx, ENNReal.ofReal_mul hJ.le]
  change Measure.map (g ∘ _) (hermitePhysicalPathLaw n).toMeasure = _
  rw [← Measure.map_map mg mE, map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity n t ht]
  change (ν.withDensity D).map g = ν.withDensity B
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf mg]
  change (∫⁻ x, (f ∘ g) x ∂ν.withDensity D) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mD (mf.comp mg),
    lintegral_withDensity_eq_lintegral_mul _ mB mf]
  have hh := lintegral_map (mB.mul mf) mg (μ := ν)
  rw [hm, lintegral_smul_measure] at hh
  have h' : (∫⁻ x, (B * f) (g x) ∂ν) =
      ENNReal.ofReal J * ∫⁻ x, (D * (f ∘ g)) x ∂ν := by
    rw [← lintegral_const_mul _ (mD.mul (mf.comp mg))]
    apply lintegral_congr_ae
    filter_upwards [hD] with x hx
    simp [hx, mul_assoc]
  rw [h'] at hh
  exact (ENNReal.mul_right_inj (ne_of_gt (ENNReal.ofReal_pos.mpr hJ)) ENNReal.ofReal_ne_top).mp hh.symm



/-- Exact law of the Lamperti readout at any strictly increasing positive
Brownian time grid. The spatial scale is one square root of the corresponding
Brownian time, and the stationary OU time origin is arbitrary. -/
theorem map_hermitePhysicalPathLaw_brownianGrid_eq_withDensity {k : ℕ}
    (n : ℕ) (T : Fin (k+1) → ℝ) (hT : StrictMono T) (hPos : ∀ j, 0 < T j) :
    (hermitePhysicalPathLaw n).toMeasure.map (fun f j (i : Fin (n+1)) ↦ √(T j)*f (i.rev,log (T j)/2)) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity T x)) := by
  let t (j : Fin (k+1)) := log (T j)/2
  have ht : StrictMono t := fun i j hij ↦
    div_lt_div_of_pos_right (log_lt_log (hPos i) (hT hij)) (by norm_num)
  have hE : (fun j ↦ exp (2*t j)) = T := by
    funext j
    rw [show 2*t j = log (T j) by unfold t; ring, exp_log (hPos j)]
  have hS (j : Fin (k+1)) : exp (t j) = √(T j) := by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [sq_sqrt (hPos j).le, pow_two, ← exp_add, show t j+t j=2*t j by ring]
    exact congrFun hE j
  simpa only [hE, hS, t] using map_hermitePhysicalPathLaw_lampertiGrid_eq_withDensity n t ht



/-- The Brownian Dyson grid readout is independent of the chosen physical
OU time origin. The stationary Hermite grid law depends only on elapsed times. -/
theorem map_hermitePhysicalPathLaw_brownianGrid_shift_eq_withDensity {k : ℕ}
    (n : ℕ) (T : Fin (k+1) → ℝ) (hT : StrictMono T) (hPos : ∀ j, 0 < T j) (origin : ℝ) :
    (hermitePhysicalPathLaw n).toMeasure.map
      (fun f j (i : Fin (n+1)) ↦ √(T j)*f (i.rev,log (T j)/2+origin)) =
      (volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity T x)) := by
  let t (j : Fin (k+1)) := log (T j)/2
  let u (j : Fin (k+1)) := t j + origin
  let R (x : Fin (k+1) → Fin (n+1) → ℝ) (j : Fin (k+1)) (i : Fin (n+1)) := √(T j)*x j i
  have ht : StrictMono t := fun i j hij ↦
    div_lt_div_of_pos_right (log_lt_log (hPos i) (hT hij)) (by norm_num)
  have hu : StrictMono u := fun i j hij ↦ by
    change t i+origin < t j+origin
    linarith [ht hij]
  have mE (s : Fin (k+1) → ℝ) :
      Measurable (fun (f : C(Fin (n+1) × ℝ,ℝ)) j (i : Fin (n+1)) ↦ f (i.rev,s j)) :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mR : Measurable R := by
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
    have m : Measurable (fun x : Fin (k+1) → Fin (n+1) → ℝ ↦ x j) := measurable_pi_apply j
    exact ((measurable_pi_apply i).comp m).const_mul _
  have he : orderedOUChainDensity (n := n+1) u = orderedOUChainDensity t := by
    funext x
    simp only [orderedOUChainDensity, u, add_sub_add_right_eq_sub]
  rw [← map_hermitePhysicalPathLaw_brownianGrid_eq_withDensity n T hT hPos]
  change Measure.map (R ∘ _) (hermitePhysicalPathLaw n).toMeasure =
    Measure.map (R ∘ _) (hermitePhysicalPathLaw n).toMeasure
  rw [← Measure.map_map mR (mE u), ← Measure.map_map mR (mE t),
    map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity n u hu,
    map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity n t ht, he]

end HalfSpaceKPZ.Polymer
