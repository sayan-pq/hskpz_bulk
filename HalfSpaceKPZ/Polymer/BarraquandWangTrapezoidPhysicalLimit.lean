module

public import HalfSpaceKPZ.Polymer.BarraquandWangFiniteSpectral
public import HalfSpaceKPZ.Polymer.BarraquandWangPhysicalJoint
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidSpectralReduction
public import HalfSpaceKPZ.Polymer.WhittakerMixedBoundarySharedInput

/-! # Removal of the virtual left Baxter link in the physical trapezoid -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped ComplexConjugate Topology

set_option maxHeartbeats 550000

namespace HalfSpaceKPZ.Polymer

private theorem conj_bwTrapezoidRightProfile {n : ℕ} (θ ρ u : ℝ) (d : GRSKAnchorDiag (n+1)) :
    conj (bwTrapezoidRightProfile θ ρ u d) = bwTrapezoidRightProfile θ ρ u d := by
  unfold bwTrapezoidRightProfile
  rw [map_mul,← Complex.ofReal_exp,Complex.conj_ofReal]
  congr 1
  let b := whittakerRightTrapezoidProfile n ((2*θ:ℝ):ℂ) (2*u) (-d)
  have hb : (‖b‖:ℂ) = b := ofReal_norm_whittakerRightTrapezoidProfile n (2*θ) (2*u) (-d)
  change conj b = b
  rw [← hb,Complex.conj_ofReal]

private theorem bwTrapezoidJointWeight_fubini {n h : ℕ}
    (θ α ρ u : ℝ) (L : GRSKAnchorDiag (n+1) → ℂ) (mL : Measurable L)
    (hF : Integrable (bwTrapezoidJointWeight (n := n) (h := h) θ α ρ u) (volume.prod volume))
    (hFL : Integrable (fun z : BWStrip n h × BWTail n ↦
      (L (bwStripDiagonal z.1 0)/bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z.1 0)) *
      bwTrapezoidJointWeight θ α ρ u z) (volume.prod volume)) :
    (∫ z : BWStrip n h × BWTail n,
      (L (bwStripDiagonal z.1 0)/bwTrapezoidLeftProfile θ α ρ (bwStripDiagonal z.1 0)) *
        bwTrapezoidJointWeight θ α ρ u z ∂volume.prod volume) =
      ∫ d, L d*conj (bwStripRightIterate (ρ+2*θ) h (bwTrapezoidRightProfile θ ρ u) d) := by
  let A := bwTrapezoidLeftProfile (n := n) θ α ρ
  let B := bwTrapezoidRightProfile (n := n) θ ρ u
  let p := ρ+2*θ
  have hFib : ∀ᵐ z : BWStrip n h ∂volume,
      (∫ q : BWTail n, (L (bwStripDiagonal z 0)/A (bwStripDiagonal z 0)) *
        bwTrapezoidJointWeight θ α ρ u (z,q)) =
      L (bwStripDiagonal z 0)*bwStripWeight p z*B (bwStripDiagonal z (Fin.last h)) := by
    filter_upwards [hF.prod_right_ae] with z hz
    have hA : A (bwStripDiagonal z 0) ≠ 0 := Complex.exp_ne_zero _
    rw [integral_const_mul,bwTrapezoidJointWeight_fiber θ α ρ u z hz]
    change (L (bwStripDiagonal z 0)/A (bwStripDiagonal z 0)) *
      (A (bwStripDiagonal z 0)*bwStripWeight p z*B (bwStripDiagonal z (Fin.last h))) = _
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hA]
  have hW : Integrable (fun z : BWStrip n h ↦
      L (bwStripDiagonal z 0)*bwStripWeight p z*B (bwStripDiagonal z (Fin.last h))) :=
    hFL.integral_prod_left.congr hFib
  rw [integral_prod _ hFL,integral_congr_ae hFib,
    integral_bwStripWeight_eq_iterate p L B mL (measurable_bwTrapezoidRightProfile θ ρ u) hW]
  exact integral_congr_ae (ae_of_all _ fun d ↦ by
    change L d*bwStripRightIterate p h B d = L d*conj (bwStripRightIterate p h B d)
    rw [conj_bwStripRightIterate p (conj_bwTrapezoidRightProfile θ ρ u)])

private theorem norm_bwBaxterSmoothLeft_ratio_le {n : ℕ}
    (N r : ℕ) (θ α ρ C : ℝ) (d : GRSKAnchorDiag (n+1))
    (h : ‖bwBaxterSmoothLeft ((N:ℝ)+1) (bwBareLeftProfile (bwTrapezoidLeftCoefficient θ α ρ)) d‖ ≤
      C * (exp (-(∑ i, bwTrapezoidLeftCoefficient θ α ρ i*d i))/(1+1/(2*exp (d 0)))^r)) :
    ‖bwBaxterSmoothLeft ((N:ℝ)+1) (bwTrapezoidLeftProfile θ α ρ) d /
      bwTrapezoidLeftProfile θ α ρ d‖ ≤ C*bwPolynomialCorrection r (1/(2*exp (d 0))) := by
  let S := ∑ i, bwTrapezoidLeftCoefficient θ α ρ i*d i
  let A := 1/(2*exp (d 0))
  rw [funext (bwTrapezoidLeftProfile_eq_bare θ α ρ),norm_div]
  have hA : -1/(2*exp (d 0)) = -A := neg_div _ _
  unfold bwBareLeftProfile at *
  rw [hA]
  change ‖bwBaxterSmoothLeft ((N:ℝ)+1) (bwBareLeftProfile (bwTrapezoidLeftCoefficient θ α ρ)) d‖ /
    ‖Complex.exp ((-A-S:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_exp,Complex.ofReal_re]
  refine (div_le_div_of_nonneg_right h (exp_nonneg _)).trans_eq ?_
  change (C*(exp (-S)/(1+A)^r))/exp (-A-S) = C*(exp A/(1+A)^r)
  have hexp : exp (-S) = exp (-A-S)*exp A := by rw [← exp_add]; congr 1; ring
  rw [hexp]
  field_simp [exp_ne_zero]

private theorem tendsto_bwTrapezoidSmoothedPairing_nat {T m : ℕ} (hm : m ≤ T)
    {θ α ρ u : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (hu : 0 ≤ u) (hGauge : 1+|α| < ρ+θ) :
    Tendsto (fun N : ℕ ↦ bwTrapezoidSmoothedPairing (T-m) (2*m) θ α ρ u ((N:ℝ)+1))
      atTop (𝓝 (bwTrapezoidStripIntegral (T-m) (2*m) θ α ρ u)) := by
  let n := T-m
  let h := 2*m
  let Z := BWStrip n h × BWTail n
  let μ : Measure Z := volume.prod volume
  let d (z : Z) := bwStripDiagonal z.1 0
  let A := bwTrapezoidLeftProfile (n := n) θ α ρ
  let c := bwTrapezoidLeftCoefficient (n := n) θ α ρ
  let L (N : ℕ) := bwBaxterSmoothLeft ((N:ℝ)+1) A
  let F : Z → ℂ := bwTrapezoidJointWeight θ α ρ u
  let G (N : ℕ) (z : Z) := (L N (d z)/A (d z))*F z
  have hc : ∀ i, 1 < c i := one_lt_bwTrapezoidLeftCoefficient hGauge
  obtain ⟨hF, r, hr⟩ := integrable_bwTrapezoidJointWeight_and_correction hm hθ hα ρ hu
  obtain ⟨C, hC, hN⟩ := exists_eventually_norm_bwBaxterSmoothLeft_le_poly r c hc
  let D (z : Z) := C*(‖F z‖*bwPolynomialCorrection r (bwStripNorthwestReciprocal z.1))
  have hD : Integrable D μ := hr.const_mul C
  have mA : Measurable A := measurable_bwTrapezoidLeftProfile' θ α ρ
  have mL (N : ℕ) : Measurable (L N) := measurable_bwBaxterSmoothLeft _ mA
  have md : Measurable d := (measurable_bwStripDiagonal _).comp measurable_fst
  have mG (N : ℕ) : Measurable (G N) :=
    (((mL N).comp md).div (mA.comp md)).mul (measurable_bwTrapezoidJointWeight θ α ρ u)
  have hBound : ∀ᶠ N in atTop, ∀ᵐ z ∂μ, ‖G N z‖ ≤ D z := by
    filter_upwards [hN] with N hN
    refine ae_of_all _ (fun z ↦ ?_)
    have hR := norm_bwBaxterSmoothLeft_ratio_le N r θ α ρ C (d z) (hN (d z))
    unfold G D
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (by
      change (C*bwPolynomialCorrection r (bwStripNorthwestReciprocal z.1))*‖F z‖ = _
      ring)
  have hLim : ∀ᵐ z ∂μ, Tendsto (fun N ↦ G N z) atTop (𝓝 (F z)) := by
    refine ae_of_all _ (fun z ↦ ?_)
    have hL : Tendsto (fun N ↦ L N (d z)) atTop (𝓝 (A (d z))) := by
      dsimp only [L,A]
      rw [funext (bwTrapezoidLeftProfile_eq_bare θ α ρ)]
      exact tendsto_bwBaxterSmoothLeft_bare_pointwise c hc (d z)
    have hA : A (d z) ≠ 0 := Complex.exp_ne_zero _
    simpa only [div_self hA,one_mul,G] using (hL.div_const (A (d z))).mul_const (F z)
  have hDCT := tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall fun N ↦ (mG N).aestronglyMeasurable) hBound hD hLim
  have hFib : (∫ z, F z ∂μ) = bwTrapezoidStripIntegral n h θ α ρ u := by
    rw [integral_prod _ hF]
    exact integral_congr_ae (hF.prod_right_ae.mono fun z hz ↦
      bwTrapezoidJointWeight_fiber θ α ρ u z hz)
  rw [hFib] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [hBound] with N hN
  exact bwTrapezoidJointWeight_fubini θ α ρ u (L N) (mL N) hF
    (hD.mono' (mG N).aestronglyMeasurable hN)

/-- The virtual Baxter link can be removed from the physical trapezoid
pairing by dominated convergence against the actual Gamma input law. -/
theorem bwTrapezoidVirtualPhysicalLimit : BWTrapezoidVirtualPhysicalLimit := by
  intro T m hm hT θ α ρ u hθ hα hρ hu hGauge
  lift T to ℕ using hm.trans hT
  lift m to ℕ using hm
  have hTM : m ≤ T := by exact_mod_cast hT
  dsimp only
  rw [show ((T:ℤ)-(m:ℤ)).toNat = T-m by omega,
    show (2*(m:ℤ)).toNat = 2*m by omega]
  exact tendsto_bwTrapezoidSmoothedPairing_nat hTM hθ hα hu.le hGauge

/-- The all-rank right boundary transform supplies the remaining
Ishii–Stade input to the two finite spectral formulas. -/
theorem bwFiniteSpectralIdentification_of_ishiiStade (hIS : WhittakerOddBoundaryIshiiStade) :
    BWFiniteSpectralIdentification :=
  bwFiniteSpectralIdentification_of_virtualPhysicalLimit hIS bwTrapezoidVirtualPhysicalLimit

/-- The aligned finite wall laws agree under the all-rank right boundary
Ishii–Stade evaluation. -/
theorem raw_wallTail_map_eq_of_ishiiStade (hIS : WhittakerOddBoundaryIshiiStade)
    {N : ℕ} {α t x : ℝ} (ha : 1 ≤ latticeTheta N+α)
    (hm : 0 ≤ ⌊x*Real.sqrt (N:ℝ)/2⌋) (hTm : ⌊x*Real.sqrt (N:ℝ)/2⌋ ≤ ⌊t*(N:ℝ)/2⌋) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) :=
  raw_wallTail_map_eq_of_spectralIdentification (bwFiniteSpectralIdentification_of_ishiiStade hIS)
    hIS ha hm hTm

end HalfSpaceKPZ.Polymer
