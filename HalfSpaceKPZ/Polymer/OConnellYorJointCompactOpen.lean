module

public import HalfSpaceKPZ.Polymer.OConnellYorBilinearPointLimit
public import HalfSpaceKPZ.Probability.GeometricGridModulus

/-! # Common-noise coupling on compact sets of endpoint pairs -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At a fixed positive time the actual bilinearly interpolated Brownian
polymer converges in probability to the SHE kernel, uniformly on every
compact set of initial and terminal spatial pairs, in the common noise. -/
theorem tendsto_measure_uniform_oyBilinearBrownianProfile
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N ↦ whiteNoiseLaw {ω | ∃ (z : ℝ × ℝ), z ∈ K ∧
      a ≤ |oyBilinearBrownianProfile N t z.1 z.2 ω-
        F.kernel ⟨((z.1,0),(z.2,t)),mem_univ _,mem_univ _,ht⟩ ω|}) atTop (𝓝 0) := by
  classical
  by_cases hK₀ : K.Nonempty
  · let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let _ : Nonempty K := ⟨⟨hK₀.choose,hK₀.choose_spec⟩⟩
    let R := (hK.isBounded.subset_closedBall (0:ℝ × ℝ)).choose
    have hBound (z : K) : ‖(z : ℝ × ℝ)‖ ≤ R := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp ((hK.isBounded.subset_closedBall (0:ℝ × ℝ)).choose_spec z.property)
    have h₁ (z : K) : |z.val.1| ≤ R := (norm_fst_le z.val).trans (hBound z)
    have h₂ (z : K) : |z.val.2| ≤ R := (norm_snd_le z.val).trans (hBound z)
    let X (N : ℕ) (z : K) := oyBilinearBrownianProfile N t z.val.1 z.val.2
    let endpoint (z : K) : SHEEndpointDomain Set.univ :=
      ⟨((z.val.1,0),(z.val.2,t)),mem_univ _,mem_univ _,ht⟩
    let Y (z : K) := F.kernel (endpoint z)
    have hPoint (z : K) : TendstoInMeasure whiteNoiseLaw (fun N ↦ X N z) atTop (Y z) :=
      tendstoInMeasure_oyBilinearBrownianProfile F ht z.val.1 z.val.2
    have hY (z : K) : AEMeasurable (Y z) whiteNoiseLaw :=
      (Lp.aestronglyMeasurable _).aemeasurable.congr (F.ae_eq (endpoint z))
    have hE : Continuous endpoint := by
      have h : Continuous (fun z : K ↦ ((z.val.1,(0:ℝ)),(z.val.2,t))) := by fun_prop
      exact h.subtype_mk _
    have hCont : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun z : K ↦ Y z ω) :=
      F.ae_continuous_and_holder.mono fun ω hω ↦ hω.1.comp hE
    have hCX (N : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun z : K ↦ X N z ω) :=
      ae_of_all _ fun ω ↦ (continuous_oyBilinearBrownianProfile N t ω).comp continuous_subtypeVal
    obtain ⟨B,hB,hLp⟩ := exists_lp_oyBilinearBrownianProfile_increment ht R 16 (by decide)
    have hTail : ∀ᶠ N in atTop, UniformIncrementTail whiteNoiseLaw (X N) (B^32) 8 32 := by
      filter_upwards [hLp] with N hN
      intro x y r hr
      let _ : Fact (1 ≤ (32:ℝ≥0∞)) := ⟨by norm_num⟩
      obtain ⟨G,hG,hNorm⟩ := hN x.val y.val (h₁ x) (h₂ x) (h₁ y) (h₂ y)
      have hNorm' : ‖G‖ ≤ B * dist x y^(1/4:ℝ) := hNorm
      have hMarkov := measure_lt_dist_le_of_ae_eq_Lp (k := 32) (by decide) G hG hr
      change whiteNoiseLaw {ω | r < dist (X N x ω) (X N y ω)} ≤ ENNReal.ofReal (B^32*dist x y^(8:ℝ)/r^(32:ℝ))
      rw [show (32:ℝ) = (32:ℕ) by norm_num,Real.rpow_natCast]
      refine hMarkov.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (pow_nonneg hr.le 32)))
      have hPow := pow_le_pow_left₀ (norm_nonneg G) hNorm' 32
      rw [mul_pow,← Real.rpow_mul_natCast dist_nonneg,
        show (1/4:ℝ)*(32:ℕ) = (8:ℕ) by norm_num,Real.rpow_natCast] at hPow
      simpa only [Real.rpow_natCast,show (8:ℝ) = (8:ℕ) by norm_num] using hPow
    let f (z : K) := (IsometryEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm (z : ℝ × ℝ)
    have hf : Isometry f := (IsometryEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.isometry.comp isometry_subtypeVal
    obtain ⟨M,hM⟩ := exists_nat_ge R
    obtain ⟨grid,pick,hCover⟩ := exists_geometricGrids_of_isometry f hf M (fun z j ↦ by
      fin_cases j
      · exact (h₁ z).trans hM
      · exact (h₂ z).trans hM)
    have hq : (4:ℝ)^2*(1/2:ℝ)^(8-(1/16:ℝ)*32) < 1 := by
      rw [show (8:ℝ)-(1/16:ℝ)*32 = (6:ℕ) by norm_num,Real.rpow_natCast]
      norm_num
    have hMod (η : ℝ) (hη : 0 < η) (ε : ℝ≥0∞) (hε : 0 < ε) :=
      eventually_modulus_of_geometricGrid_incrementTail whiteNoiseLaw X hCX
      (pow_nonneg hB 32) (by norm_num) (by norm_num : 0 < (1/16:ℝ)) hTail ((2*M+1)^2) 4 hq grid pick hCover hη hε
    have h := tendsto_measure_uniform_error_of_pointwise X Y hPoint hY hCont hMod ha
    refine h.congr' (Eventually.of_forall fun N ↦ ?_)
    congr 1
    ext ω
    exact ⟨fun ⟨z,hz⟩ ↦ ⟨z,z.property,hz⟩,fun ⟨z,hz,hw⟩ ↦ ⟨⟨z,hz⟩,hw⟩⟩
  · simp only [Set.not_nonempty_iff_eq_empty.mp hK₀,notMem_empty, false_and,exists_false,
      Set.ofPred_false,measure_empty,tendsto_const_nhds]

end HalfSpaceKPZ.Polymer
