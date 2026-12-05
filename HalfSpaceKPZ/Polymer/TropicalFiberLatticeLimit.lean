module

public import HalfSpaceKPZ.Polymer.TropicalFiberStability
public import HalfSpaceKPZ.Probability.AffineLatticeCells
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform finite-width lattice fibers converge to Lebesgue fibers -/

noncomputable section
public section

open Filter MeasureTheory Set HalfSpaceKPZ
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

open IntegralTropicalTriangle

private theorem tropicalHiddenInterlaces_map_iff {R S : Type*} [LE R] [LE S]
    (F : R → S) (hF : ∀ x y, F x ≤ F y ↔ x ≤ y) {n : ℕ}
    (x : Fin n → R) (y : TropicalHiddenIndex n → R) :
    tropicalHiddenInterlaces n (F ∘ x) (F ∘ y) ↔ tropicalHiddenInterlaces n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (_ ∧ tropicalHiddenInterlaces n
      (F ∘ fun i ↦ y (.inr i)) (F ∘ fun i ↦ y (.inl i))) ↔ _
    rw [ih]
    change ((∀ i : Fin n, F (x i.succ) ≤ F (y (.inr i)) ∧
      F (y (.inr i)) ≤ F (x i.castSucc)) ∧ _) ↔ _
    simp only [tropicalHiddenInterlaces,hF]

open Classical in
/-- The finite lattice coordinates of the hidden rows. -/
@[expose] def tropicalFiberLattice {n : ℕ} (p : Fin n → ℤ) :
    Finset (TropicalHiddenIndex n → ℤ) :=
  (fiber n p).image hiddenCoordinates

theorem mem_tropicalFiberLattice {n : ℕ} (p : Fin n → ℤ) (q : TropicalHiddenIndex n → ℤ) :
    q ∈ tropicalFiberLattice p ↔ tropicalHiddenInterlaces n (fun i ↦ particleRow p i) q := by
  classical
  rw [tropicalFiberLattice,Finset.mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ⟨hPad,_,hTop⟩ := mem_fiber_iff.mp ht
    have hUpper : (fun i : Fin n ↦ t.upper i.val) = fun i : Fin n ↦ particleRow p i.val := by
      rw [← hTop,upper_eq_particleRow hPad]
    have hFull := ofHiddenCoordinates_eq hPad
    rw [hUpper] at hFull
    exact (ofHiddenCoordinates_mem_fiber_iff p _).mp (hFull.symm ▸ ht)
  · intro h
    refine ⟨ofHiddenCoordinates n (fun i ↦ particleRow p i) q,?_ ,
      hiddenCoordinates_ofHiddenCoordinates _ _⟩
    exact (ofHiddenCoordinates_mem_fiber_iff p q).mpr h

theorem hiddenCoordinates_injOn_fiber {n : ℕ} (p : Fin n → ℤ) :
    InjOn (hiddenCoordinates : IntegralTropicalTriangle n → TropicalHiddenIndex n → ℤ)
      (fiber n p : Set (IntegralTropicalTriangle n)) := by
  intro t ht u hu htu
  obtain ⟨hPad,_,hTop⟩ := mem_fiber_iff.mp ht
  obtain ⟨hPad',_,hTop'⟩ := mem_fiber_iff.mp hu
  have hUpper : t.upper = u.upper := by
    rw [← upper_eq_particleRow hPad,← upper_eq_particleRow hPad',hTop,hTop']
  rw [← ofHiddenCoordinates_eq hPad,← ofHiddenCoordinates_eq hPad',hUpper,htu]

theorem mem_tropicalFiberLattice_iff_scaled {n : ℕ} {h : ℝ} (hh : 0 < h) (s : ℝ)
    (p : Fin n → ℤ) (q : TropicalHiddenIndex n → ℤ) :
    q ∈ tropicalFiberLattice p ↔ affineLatticePoint h s q ∈ tropicalHiddenFiber
      (affineLatticePoint h s (fun i ↦ particleRow p i.val)) := by
  rw [mem_tropicalFiberLattice]
  exact (tropicalHiddenInterlaces_map_iff (fun x : ℤ ↦ s+h*(x:ℝ))
    (fun x y ↦ by rw [add_le_add_iff_left,mul_le_mul_iff_right₀ hh,Int.cast_le]) _ _).symm

/-- Arbitrary-width lattice-cell sums converge to Lebesgue integrals on
the limiting interlacing fiber, with moving affine lattice and top row. -/
theorem tendsto_tropicalFiberLattice_cellSum {n : ℕ} {h s : ℕ → ℝ}
    {P : ℕ → Fin n → ℤ} {x : Fin n → ℝ}
    (hh : ∀ k, 0 < h k) (hzero : Tendsto h atTop (𝓝 0))
    (hTop : Tendsto (fun k ↦ affineLatticePoint (h k) (s k)
      (fun i ↦ particleRow (P k) i.val)) atTop (𝓝 x))
    {f : (TropicalHiddenIndex n → ℝ) → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun k ↦ (h k)^(Fintype.card (TropicalHiddenIndex n)) *
      ∑ q ∈ tropicalFiberLattice (P k), f (affineLatticePoint (h k) (s k) q)) atTop
      (𝓝 (∫ z in tropicalHiddenFiber x, f z)) := by
  classical
  let X (k : ℕ) : Fin n → ℝ := affineLatticePoint (h k) (s k) (fun i ↦ particleRow (P k) i.val)
  let R (k : ℕ) (z : TropicalHiddenIndex n → ℝ) := affineLatticeFloor (h k) (s k) z
  let Q (k : ℕ) (z : TropicalHiddenIndex n → ℝ) := affineLatticePoint (h k) (s k) (R k z)
  let F (k : ℕ) := affineLatticeCellTest (h k) (s k) (tropicalFiberLattice (P k)) f
  let K := ‖x‖+1
  let D : Set (TropicalHiddenIndex n → ℝ) := univ.pi fun _ ↦ Icc (-K-1) (K+1)
  let g := D.indicator (fun _ : TropicalHiddenIndex n → ℝ ↦ M)
  have hDc : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hg : Integrable g := (integrable_indicator_iff hDc.measurableSet).mpr
    (integrableOn_const hDc.measure_lt_top.ne)
  have hXnorm : ∀ᶠ k in atTop, ‖X k‖ ≤ K :=
    hTop.norm.eventually_le_const (by dsimp [K]; linarith)
  have hAF : ∀ᶠ k in atTop, ∀ᵐ z ∂volume, ‖F k z‖ ≤ g z := by
    filter_upwards [hXnorm,hzero.eventually_le_const (by norm_num : (0:ℝ) < 1)] with k hk hh1
    apply ae_of_all
    intro z
    by_cases hq : R k z ∈ tropicalFiberLattice (P k)
    · have hReal : Q k z ∈ tropicalHiddenFiber (X k) :=
        (mem_tropicalFiberLattice_iff_scaled (hh k) (s k) _ _).mp hq
      have hT (i : Fin n) : X k i ∈ Icc (-K) K := by
        have hv : ‖X k i‖ ≤ K := (norm_le_pi_norm (X k) i).trans hk
        exact abs_le.mp hv
      have hB' := mem_univ_pi.mp (tropicalHiddenFiber_subset_box hT hReal)
      have hz : z ∈ D := by
        apply mem_univ_pi.mpr
        intro i
        have hQi := affineLatticePoint_floor_bounds (hh k) (s k) z i
        change Q k z i ≤ z i ∧ z i < Q k z i+h k at hQi
        exact ⟨by linarith [(hB' i).1,hQi.1],by linarith [(hB' i).2,hQi.2]⟩
      change ‖if R k z ∈ _ then f (Q k z) else 0‖ ≤ g z
      rw [ite_eq_left hq,show g z = M from indicator_of_mem hz _]
      exact hB _
    · change ‖if R k z ∈ _ then f (Q k z) else 0‖ ≤ g z
      rw [ite_eq_right hq,norm_zero]
      exact indicator_nonneg (fun _ _ ↦ hM) _
  have hLim : ∀ᵐ z ∂volume, Tendsto (fun k ↦ F k z) atTop
      (𝓝 ((tropicalHiddenFiber x).indicator f z)) := by
    filter_upwards [ae_tropicalHiddenFiber_off_faces x] with z hz
    have hQ : Tendsto (fun k ↦ Q k z) atTop (𝓝 z) :=
      tendsto_affineLatticePoint_floor hh hzero z
    have hSt := eventually_tropicalHiddenInterlaces_iff hTop hQ hz.1 hz.2
    have hMem : ∀ᶠ k in atTop, R k z ∈ tropicalFiberLattice (P k) ↔ z ∈ tropicalHiddenFiber x :=
      hSt.mono fun k hk ↦ (mem_tropicalFiberLattice_iff_scaled (hh k) (s k) _ _).trans hk
    by_cases h : z ∈ tropicalHiddenFiber x
    · rw [indicator_of_mem h]
      apply (hf.continuousAt.tendsto.comp hQ).congr'
      filter_upwards [hMem] with k hk
      change f (Q k z) = if R k z ∈ _ then f (Q k z) else 0
      rw [ite_eq_left (hk.mpr h)]
    · rw [indicator_of_notMem h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hMem] with k hk
      change 0 = if R k z ∈ _ then f (Q k z) else 0
      rw [ite_eq_right (fun he ↦ h (hk.mp he))]
  have hInt := tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := F)
    (f := (tropicalHiddenFiber x).indicator f) g
    (Eventually.of_forall fun k ↦ (measurable_affineLatticeCellTest (hh k) _ _ _).aestronglyMeasurable)
    hAF hg hLim
  simpa only [F,integral_affineLatticeCellTest (hh _),integral_indicator
    (isClosed_tropicalHiddenFiber x).measurableSet] using hInt

/-- Uniform laws on the actual integral hidden triangles converge against
every bounded continuous test to normalized Lebesgue measure on the
corresponding real fiber. -/
theorem tendsto_integralTropicalTriangle_uniformMean {n : ℕ} {h s : ℕ → ℝ}
    {P : ℕ → Fin n → ℤ} {x : Fin n → ℝ}
    (hh : ∀ k, 0 < h k) (hzero : Tendsto h atTop (𝓝 0))
    (hTop : Tendsto (fun k ↦ affineLatticePoint (h k) (s k)
      (fun i ↦ particleRow (P k) i.val)) atTop (𝓝 x))
    (hx : StrictAnti x)
    {f : (TropicalHiddenIndex n → ℝ) → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun k ↦ (∑ q ∈ fiber n (P k),
      f (affineLatticePoint (h k) (s k) q.hiddenCoordinates)) /
      ((fiber n (P k)).card:ℝ)) atTop
      (𝓝 ((∫ z in tropicalHiddenFiber x, f z) / volume.real (tropicalHiddenFiber x))) := by
  classical
  let S := tropicalHiddenFiber x
  let D : Set (TropicalHiddenIndex n → ℝ) := univ.pi fun _ ↦ Icc (-‖x‖) ‖x‖
  have hDc : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSub : S ⊆ D := tropicalHiddenFiber_subset_box fun i ↦ abs_le.mp (norm_le_pi_norm x i)
  have hVolPos : 0 < volume.real S :=
    ENNReal.toReal_pos (volume_tropicalHiddenFiber_pos hx).ne'
      ((measure_mono hSub).trans_lt hDc.measure_lt_top).ne
  have hMass := tendsto_tropicalFiberLattice_cellSum hh hzero hTop
    (f := fun _ ↦ (1:ℝ)) continuous_const (M := 1) zero_le_one (fun _ ↦ by simp)
  have hMass' : Tendsto (fun k ↦ (h k)^(Fintype.card (TropicalHiddenIndex n)) *
      ((tropicalFiberLattice (P k)).card:ℝ)) atTop (𝓝 (volume.real S)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one,setIntegral_const, smul_eq_mul,S] using hMass
  have hSum := tendsto_tropicalFiberLattice_cellSum hh hzero hTop hf hM hB
  apply (hSum.div hMass' hVolPos.ne').congr'
  apply Eventually.of_forall
  intro k
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ (pow_pos (hh k) _).ne']
  rw [tropicalFiberLattice,Finset.card_image_of_injOn (hiddenCoordinates_injOn_fiber (P k)),
    Finset.sum_image (hiddenCoordinates_injOn_fiber (P k))]

end HalfSpaceKPZ.Polymer
