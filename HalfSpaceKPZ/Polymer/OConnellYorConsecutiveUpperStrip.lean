module

public import HalfSpaceKPZ.Polymer.OConnellYorUpperStripThreshold
public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeEnvelopes
public import HalfSpaceKPZ.Polymer.OConnellYorPinnedExponentialOverlap

/-! # Uniform upper time-strip control in the actual consecutive history overlap -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Every fixed ordered normalized overlap moment of the actual consecutive
multipath bridge has uniformly vanishing mass when its final cut approaches
the terminal time. The small interval is independent of the lattice size. -/
theorem exists_eventually_integral_oyConsecutiveClockOverlap_upperStrip_lt
    {m : ℕ} (hm : 0 < m) {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (θ : ℝ) (hθ : 0 ≤ θ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m (k N)
      let μ := oyHistoryClockLaw a b 0 t
      (∫ q in oyJumpSimplex (r+1) 0 t ∩ {q | t-δ < q (Fin.last r)},
        (∫ p, ∏ j : Fin (r+1), (θ*√(N:ℝ))*oyHistoryClockSharedOccupation (p,q j) ∂μ.prod μ)) < ε := by
  obtain ⟨M,hExp⟩ := exists_eventually_integral_exp_oyConsecutiveClockOverlap_le hm ht hk hx θ hθ
  obtain ⟨η,hη,hThreshold⟩ := exists_oyUpperStripOccupationThreshold (T := ℝ) r (le_max_right M 0) hε
  obtain ⟨C,D,hC,hD,hCuts⟩ := eventually_oyPoissonBridgeCollisionCylinderSum_le hm ht hk hx
  let c := (C^2)*θ*D
  have hc : 0 ≤ c := by unfold c; positivity
  let H := oyOverlapOneCutEnvelope t c
  obtain ⟨δ₀,hδ₀,hCutoff,_⟩ := exists_small_oyOverlapEnvelopeCutoff ht c 0 hη
  let δ := min δ₀ (t/2)
  refine ⟨δ,lt_min hδ₀ (half_pos ht),?_⟩
  filter_upwards [hExp,hCuts,eventually_gt_atTop (0:ℕ)] with N hExpN hCutsN hN
  intro a b μ
  let L := k N+(m-1)
  have ha : a ∈ oyBoundedConfigurations m L := mem_oyBoundedConfigurations.mpr (fun i ↦ by
    dsimp [a,L,oyConsecutiveParticleConfiguration]; have := i.isLt; omega)
  have hb : b ∈ oyBoundedConfigurations m L := mem_oyBoundedConfigurations.mpr (fun i ↦ by
    dsimp [b,L,oyConsecutiveParticleConfiguration]; have := i.isLt; omega)
  have hab (i : Fin m) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  let X := OYHistoryClock a b × OYHistoryClock a b
  let F (p : X × ℝ) := (θ*√(N:ℝ))*oyHistoryClockSharedOccupation p
  have mF : Measurable F := measurable_oyHistoryClockSharedOccupation.const_mul _
  have hF (p : X × ℝ) : 0 ≤ F p ∧ F p ≤ (θ*√(N:ℝ))*(m:ℝ)^2 := by
    have h := oyHistoryClockSharedOccupation_nonneg_le p
    exact ⟨mul_nonneg (by positivity) h.1,mul_le_mul_of_nonneg_left h.2 (by positivity)⟩
  let I := Ioo (0:ℝ) t
  let ν := (volume : Measure ℝ).restrict I
  let B := Ioo (t-δ) t
  let S := oyJumpSimplex (r+1) 0 t ∩ {q | t-δ < q (Fin.last r)}
  have mS : MeasurableSet S := (isOpen_oyJumpSimplex _ _ _).measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))
  have hSI : S ⊆ Set.pi univ (fun _ : Fin (r+1) ↦ I) := fun q hq ↦
    mem_univ_pi.mpr hq.1.2
  have hSB : S ⊆ {q | ∃ i : Fin (r+1), q i ∈ B} := fun q hq ↦
    ⟨Fin.last r,hq.2,(hq.1.2 _).2⟩
  have hBI : B ⊆ I := by
    intro u hu
    exact ⟨by have := min_le_right δ₀ (t/2); linarith [hu.1],hu.2⟩
  have hBad : B ⊆ oyBadOverlapSingles t δ₀ := by
    intro u hu
    exact Or.inl (Or.inr ⟨by have := min_le_left δ₀ (t/2); linarith [hu.1],hu.2.le⟩)
  have : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hBν : ν.restrict B = (volume : Measure ℝ).restrict B := by
    change ((volume : Measure ℝ).restrict I).restrict B = _
    rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hBI]
  have hSN : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hOne (u : ℝ) (hu : u ∈ B) : (∫ p, F (p,u) ∂μ.prod μ) ≤ H u := by
    let q : Fin 1 → ℝ := fun _ ↦ u
    have hq : StrictMono q := fun i j hij ↦ False.elim (hij.ne (Subsingleton.elim _ _))
    have hu₀ := (hBI hu).1
    have huT := hu.2
    have hHalf : t/2 ≤ u := by have := min_le_right δ₀ (t/2); linarith [hu.1]
    have hObs := integral_prod_oyHistoryClockSharedOccupation_eq_cylinderSum
      (Nat.cast_pos.mpr hN) ⟨a,ha⟩ ⟨b,hb⟩ hab q hq.monotone ht hu₀.le huT.le
    simp only [q,Fin.prod_const,Nat.zero_add,pow_one] at hObs
    change (∫ p, oyHistoryClockSharedOccupation (p,u) ∂μ.prod μ) = _ at hObs
    have hBound := (hCutsN ⟨a,ha⟩ ⟨b,hb⟩ rfl rfl 0 q hq).2 hHalf huT
    simp only [q,Fin.prod_univ_zero,mul_one] at hBound
    simp only [F,integral_const_mul]
    rw [hObs]
    calc
      _ ≤ (θ*√(N:ℝ))*(C^2*(D/√((N:ℝ)*(t-u)))) :=
        mul_le_mul_of_nonneg_left hBound (by positivity)
      _ = c*(√(t-u))⁻¹ := by
        rw [sqrt_mul (Nat.cast_nonneg N)]
        unfold c
        field_simp [hSN.ne', (sqrt_pos.mpr (sub_pos.mpr huT)).ne']
      _ ≤ H u := oyOverlapOneCutEnvelope_backward hc hu₀ huT
  have hμF : Integrable (fun u ↦ ∫ p, F (p,u) ∂μ.prod μ) ((volume : Measure ℝ).restrict B) := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict B) := by
      rw [← hBν]
      infer_instance
    have hP : Integrable F ((μ.prod μ).prod (volume.restrict B)) :=
      Integrable.of_bound mF.aestronglyMeasurable _ (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (hF p).1]; exact (hF p).2)
    exact hP.integral_prod_right
  have hH := integrable_oyOverlapOneCutEnvelope ht c
  have hLow : (∫ u in B, (∫ p, F (p,u) ∂μ.prod μ) ∂ν) ≤ η := by
    rw [hBν]
    refine (integral_mono_ae hμF hH.integrableOn ?_).trans ?_
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hOne)
    · refine (setIntegral_mono_set hH.integrableOn (ae_of_all _ fun u ↦ ?_) (ae_of_all _ hBad)).trans hCutoff.le
      unfold oyOverlapOneCutEnvelope
      exact mul_nonneg hc (add_nonneg (oyOverlapGapEnvelope_nonneg _ _) (oyOverlapGapEnvelope_nonneg _ _))
  have hExp' : (∫ p, Real.exp (∫ u,F (p,u) ∂ν) ∂μ.prod μ) ≤ max M 0 := by
    simpa only [ν,I,F,integral_const_mul] using hExpN.trans (le_max_left M 0)
  have h := hThreshold (μ.prod μ) ν mF hF measurableSet_Ioo mS hSB hExp' hLow
  have hPi : (Measure.pi fun _ : Fin (r+1) ↦ ν) =
      (volume : Measure (Fin (r+1) → ℝ)).restrict (Set.pi univ (fun _ : Fin (r+1) ↦ I)) :=
    (Measure.restrict_pi_pi (fun _ : Fin (r+1) ↦ (volume : Measure ℝ)) (fun _ ↦ I)).symm
  rw [hPi,Measure.restrict_restrict mS,inter_eq_left.mpr hSI] at h
  exact h

end HalfSpaceKPZ.Polymer
