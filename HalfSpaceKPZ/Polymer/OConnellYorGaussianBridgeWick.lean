module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingLimit

/-! # Canonical Gaussian bridge chaos and independence of pin approximation -/

noncomputable section

public section

open Filter MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private abbrev gaussianReferencePin (t x : ℝ) (N : ℕ) : ℕ := (oyPoissonSpatialGridRank N t x).toNat

private theorem eventually_gaussianReferencePin_cast {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∀ᶠ N : ℕ in atTop,(gaussianReferencePin t x N:ℝ) = (oyPoissonSpatialGridRank N t x:ℝ) := by
  filter_upwards [(tendsto_oyPoissonSpatialGridRank_div t x).eventually_const_lt (half_lt_self ht),
    eventually_gt_atTop (0:ℕ)] with N hN hP
  have h : 0 < (oyPoissonSpatialGridRank N t x : ℝ)/(N:ℝ) := (half_pos ht).trans hN
  have hPos : 0 < (oyPoissonSpatialGridRank N t x : ℝ) :=
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hP)).mp h
  have hInt : 0 ≤ oyPoissonSpatialGridRank N t x := by exact_mod_cast hPos.le
  rw [gaussianReferencePin,← Int.cast_natCast,Int.toNat_of_nonneg hInt]

private theorem tendsto_gaussianReferencePin_div {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (gaussianReferencePin t x N:ℝ)/N) atTop (𝓝 t) :=
  (tendsto_oyPoissonSpatialGridRank_div t x).congr' ((eventually_gaussianReferencePin_cast ht x).mono
    fun N h ↦ congrArg (fun y : ℝ ↦ y/N) h.symm)

private theorem tendsto_gaussianReferencePin_center {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ((gaussianReferencePin t x N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x) :=
  (tendsto_oyPoissonSpatialGridRank_center t x).congr' ((eventually_gaussianReferencePin_cast ht x).mono
    fun N h ↦ congrArg (fun y : ℝ ↦ (y-(N:ℝ)*t)/Real.sqrt (N:ℝ)) h.symm)

/-- There are integer terminal pins with the prescribed macroscopic speed
and the prescribed centered diffusive endpoint. -/
theorem exists_oyGaussianReferencePin {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ k : ℕ → ℕ, Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t) ∧
      Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x) :=
  ⟨gaussianReferencePin t x,tendsto_gaussianReferencePin_div ht x,tendsto_gaussianReferencePin_center ht x⟩

/-- The positive-order canonical Wiener test of the coalescing Gaussian
bridge at spatial drift coordinate `x` and duration `t`. -/
def oyGaussianCoalescingWienerTest (m r : ℕ) (t x : ℝ) (ht : 0 < t) : OrderedWienerTests (r+1) :=
  (exists_tendsto_oyCoalescingOrderTest (m := m) (r := r) ht
    (tendsto_gaussianReferencePin_div ht x) (tendsto_gaussianReferencePin_center ht x)).choose

theorem ae_oyGaussianCoalescingWienerTest (m r : ℕ) (t x : ℝ) (ht : 0 < t) :
    ⇑(oyGaussianCoalescingWienerTest m r t x ht).val =ᵐ[volume] oyGaussianCoalescingOrderCoefficient m r t x :=
  (exists_tendsto_oyCoalescingOrderTest (m := m) (r := r) ht
    (tendsto_gaussianReferencePin_div ht x) (tendsto_gaussianReferencePin_center ht x)).choose_spec.1

/-- The normalized all-orders Gaussian bridge chaos on the common white noise. -/
@[expose] def oyGaussianCoalescingWickLimit (m : ℕ) (t x : ℝ) (ht : 0 < t) : Lp ℝ 2 whiteNoiseLaw :=
  ∑' n, orderedWienerIntegral n (match n with
    | 0 => orderedWickTest 0 0
    | r+1 => oyGaussianCoalescingWienerTest m r t x ht)

/-- Every admissible approximation of the terminal pin yields the same
ordered Gaussian bridge tests in the common-noise coupling. -/
theorem tendsto_oyCoalescingOrderTest (m r : ℕ) {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N (k N) t))
      atTop (𝓝 (oyGaussianCoalescingWienerTest m r t x ht)) := by
  obtain ⟨G,hG,hLim⟩ := exists_tendsto_oyCoalescingOrderTest (m := m) (r := r) ht hk hx
  have h : G = oyGaussianCoalescingWienerTest m r t x ht :=
    Subtype.ext (Lp.ext (hG.trans (ae_oyGaussianCoalescingWienerTest m r t x ht).symm))
  exact h ▸ hLim

/-- Coalescing intermediate disorder for every fixed rank and admissible
pin approximation, as strong L² convergence on the physical white noise. -/
theorem tendsto_oyCoalescingWickPartition (m : ℕ) {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/Real.sqrt (N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ oyCoalescingWickPartition m N (k N) t) atTop (𝓝 (oyGaussianCoalescingWickLimit m t x ht)) :=
  tendsto_oyCoalescingWickPartition_of_orderedCoefficients m ht hk hx (fun n ↦ match n with
    | 0 => orderedWickTest 0 0
    | r+1 => oyGaussianCoalescingWienerTest m r t x ht) rfl
    (fun r ↦ tendsto_oyCoalescingOrderTest m r ht hk hx)

end HalfSpaceKPZ.Polymer
