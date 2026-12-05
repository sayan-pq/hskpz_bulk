module

public import HalfSpaceKPZ.Polymer.KPZScaledDyadicMidpointProbability
public import HalfSpaceKPZ.Polymer.KPZScaledDyadicTimeReadout
public import HalfSpaceKPZ.Polymer.KPZScaledDyadicForceCaps
public import HalfSpaceKPZ.Probability.DyadicMidpointModulus

/-! # Macroscopic second-curve modulus from the exact scaled Gibbs laws -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- At each level, the sum of expected absolute cell forces is controlled
by the two macroscopic adjacent-pair forces, restricted to the same event. -/
theorem sum_lintegral_kpzScaledDyadicMidpointForce_le_macro
    (μ : Measure (ℕ → C(ℝ,ℝ))) (m k : ℕ) (a : ℝ) {L : ℝ≥0} (hL : 0 < L)
    (n : ℕ) (c : ℝ≥0) (C : Set (ℕ → C(ℝ,ℝ))) :
    (∑ j : Fin (2^n), ∫⁻ p in C, ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k
      (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n) c p|) ∂μ) ≤
      ENNReal.ofReal (2*√2/(1-exp (-√2)))*(
        (∫⁻ p in C, ENNReal.ofReal (kpzScaledAdjacentTentForce m (a-L) (4*L) c p) ∂μ)+
        (∫⁻ p in C, ENNReal.ofReal (kpzScaledAdjacentTentForce (m+1) (a-L) (4*L) c p) ∂μ)) := by
  let T : ℝ≥0 := L/(2:ℝ≥0)^n
  let a' (j : ℕ) := kpzDyadicCellStart a L n j
  let d := √2/(1-exp (-√2))
  let Q (j : Fin (2^n)) (p : ℕ → C(ℝ,ℝ)) := |kpzScaledBottomRankMidpointTentForce m k (a' j.val) T c p|
  let W (i : ℕ) (p : ℕ → C(ℝ,ℝ)) := kpzScaledAdjacentTentForce i (a-L) (4*L) c p
  have hT : 0 < T := by unfold T; positivity
  have hU : 0 < (4*L:ℝ≥0) := by positivity
  have hC : 0 ≤ 1-exp (-√2) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _)))
  have hd : 0 ≤ d := div_nonneg (sqrt_nonneg _) hC
  have hW (i : ℕ) (p : ℕ → C(ℝ,ℝ)) : 0 ≤ W i p := by
    unfold W kpzScaledAdjacentTentForce
    exact mul_nonneg hC (mul_nonneg c.coe_nonneg (integral_nonneg fun _ ↦ mul_nonneg
      (brownianBridgeMidpointTent_nonneg hU _) (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c _)))
  have hPoint (p : ℕ → C(ℝ,ℝ)) : (∑ j, Q j p) ≤ (2*d)*(W m p+W (m+1) p) := by
    calc
      _ ≤ ∑ j : Fin (2^n), d*(kpzScaledAdjacentTentForce m (a' j.val) T c p+
          kpzScaledAdjacentTentForce (m+1) (a' j.val) T c p) :=
        Finset.sum_le_sum fun j _ ↦ abs_kpzScaledBottomRankMidpointTentForce_le_adjacent m k (a' j.val) hT c p
      _ = d*((∑ j ∈ Finset.range (2^n), kpzScaledAdjacentTentForce m (a' j) T c p)+
          (∑ j ∈ Finset.range (2^n), kpzScaledAdjacentTentForce (m+1) (a' j) T c p)) := by
        simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_fin_eq_sum_range]
        congr 1
        congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> rw [dite_eq_left (Finset.mem_range.mp hj)]
      _ ≤ d*(2*W m p+2*W (m+1) p) := mul_le_mul_of_nonneg_left
        (add_le_add (sum_kpzScaledAdjacentTentForce_dyadic_le m a hL n c p)
          (sum_kpzScaledAdjacentTentForce_dyadic_le (m+1) a hL n c p)) hd
      _ = _ := by ring
  have mQ (j : Fin (2^n)) : Measurable (fun p ↦ ENNReal.ofReal (Q j p)) :=
    (continuous_abs.measurable.comp (measurable_kpzScaledBottomRankMidpointTentForce m k (a' j.val) T c)).ennreal_ofReal
  have mW (i : ℕ) : Measurable (fun p ↦ ENNReal.ofReal (W i p)) :=
    (measurable_kpzScaledAdjacentTentForce i (a-L) (4*L) c).ennreal_ofReal
  change (∑ j, ∫⁻ p in C, ENNReal.ofReal (Q j p) ∂μ) ≤ _
  rw [← lintegral_finsetSum _ (fun j _ ↦ mQ j)]
  calc
    _ ≤ ∫⁻ p in C, ENNReal.ofReal ((2*d)*(W m p+W (m+1) p)) ∂μ := by
      apply lintegral_mono
      intro p
      change (∑ j : Fin (2^n), ENNReal.ofReal (Q j p)) ≤ _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun (j : Fin (2^n)) _ ↦ (abs_nonneg _ : 0 ≤ Q j p))]
      exact ENNReal.ofReal_le_ofReal (hPoint p)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hd),ENNReal.ofReal_add (hW m _) (hW (m+1) _)]
      have mAdd : Measurable (fun p ↦ ENNReal.ofReal (W m p)+ENNReal.ofReal (W (m+1) p)) :=
        (mW m).add (mW (m+1))
      rw [lintegral_const_mul _ mAdd,lintegral_add_left (mW m)]
      congr 2
      unfold d
      ring

/-- Uniform numerical upper bound for the two macroscopic capped force moments. -/
@[expose] def kpzScaledSecondDyadicForceBudget (L : ℝ≥0) (M : ℝ) : ℝ≥0∞ :=
  let T : ℝ≥0 := 4*L
  let A := 2*M/(√2)
  let K (v : ℝ≥0) := (A+1)/(v:ℝ)
  let C (v : ℝ≥0) := (√(2*π*(v:ℝ)))⁻¹ / (gaussianReal 0 v).real (Icc (A+1) (A+2))
  let R (v : ℝ≥0) := ENNReal.ofReal (exp (K v)-1+exp (K v)*C v)
  ENNReal.ofReal (2*√2/(1-exp (-√2)))*(R (T/4)+R ((T/4)/2))

theorem kpzScaledSecondDyadicForceBudget_ne_top (L : ℝ≥0) (M : ℝ) :
    kpzScaledSecondDyadicForceBudget L M ≠ ∞ := by
  unfold kpzScaledSecondDyadicForceBudget
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)

/-- Given the actual top and top-two Gibbs laws, the first force moment on
the macro cap controls the sum of second-rank cell forces at every scale. -/
theorem sum_lintegral_kpzScaledSecondDyadicMidpointForce_cap_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (a : ℝ) {L : ℝ≥0} (hL : 0 < L)
    (n : ℕ) (c : ℝ≥0) (hc : 1 ≤ c) {M : ℝ} (hM : 0 ≤ M)
    (hGibbs : ∀ m, let T : ℝ≥0 := 4*L
      let hT : 0 < T := by unfold T; positivity
      let E := oySpatialTopBlockPrefixExterior m 0 (a-L) T
      let I := oySpatialTopBlockWindow m (a-L) T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 (a-L) hT c)) :
    let C := kpzScaledTentForceCap 0 (a-L) (4*L) M (fun z ↦ z 0) ∩
      kpzScaledTentForceCap 1 (a-L) (4*L) M (fun z ↦ (z 0+z 1)/2)
    (∑ j : Fin (2^n), ∫⁻ p in C, ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce 0 0
      (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n) c p|) ∂μ.toMeasure) ≤
        kpzScaledSecondDyadicForceBudget L M := by
  intro C
  let T : ℝ≥0 := 4*L
  have hT : 0 < T := by unfold T; positivity
  have h₀ := lintegral_kpzScaledTopPairTentForce_cap_le μ (a-L) hT c hc hM (hGibbs 0)
  have h₁ := lintegral_kpzScaledSecondPairTentForce_cap_le μ (a-L) hT c hc hM (hGibbs 1)
  refine (sum_lintegral_kpzScaledDyadicMidpointForce_le_macro μ.toMeasure 0 0 a hL n c C).trans ?_
  unfold kpzScaledSecondDyadicForceBudget
  dsimp only [] at h₀ h₁ ⊢
  exact mul_le_mul' le_rfl (add_le_add
    ((lintegral_mono_set inter_subset_left).trans h₀)
    ((lintegral_mono_set inter_subset_right).trans h₁))

set_option maxHeartbeats 1000000 in
/-- A probability modulus on any physical window, expressed in the unit
coordinate. The only errors are the macro cap, base chord, and summable
midpoint fluctuation and force bounds. -/
theorem measure_kpzScaledSecondDyadic_modulus_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (a : ℝ) {L : ℝ≥0} (hL : 0 < L)
    (c : ℝ≥0) (hc : 1 ≤ c) {M D A : ℝ} (hM : 0 ≤ M) (hD : 0 < D) (hA : 0 ≤ A)
    (hTol : kpzDyadicMidpointTolerance L D ≤ A/4)
    (hGibbs : ∀ m b (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m 0 b T
      let I := oySpatialTopBlockWindow m b T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 b hT c)) :
    let C := kpzScaledTentForceCap 0 (a-L) (4*L) M (fun z ↦ z 0) ∩
      kpzScaledTentForceCap 1 (a-L) (4*L) M (fun z ↦ (z 0+z 1)/2)
    let H := (A+2*(A*((3:ℝ)/4))/(1-(3:ℝ)/4))*(2:ℝ)^(1/4:ℝ)
    μ.toMeasure {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        H*dist s t^(1/4:ℝ) < dist (p 1 (a+(L:ℝ)*s)) (p 1 (a+(L:ℝ)*t))} ≤
      μ.toMeasure Cᶜ+μ.toMeasure {p | A < dist (p 1 (a+L)) (p 1 a)}+
        kpzDyadicMidpointTailMassBudget L (kpzScaledSecondDyadicForceBudget L M) D := by
  intro C H
  let X := ℕ → C(ℝ,ℝ)
  let f (p : X) (s : ℝ) := p 1 (a+(L:ℝ)*s)
  let E : Set X := {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      H*dist s t^(1/4:ℝ) < dist (f p s) (f p t)}
  let B : Set X := {p | A < dist (f p 1) (f p 0)}
  let V (n : ℕ) := kpzScaledDyadicMidpointBad 0 a L D n
  let Q := kpzScaledSecondDyadicForceBudget L M
  have hExterior (n : ℕ) (j : Fin (2^n)) :
      ∃ S : Set (KPZScaledBottomRankExterior 0 0 (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n)),
        MeasurableSet S ∧ C = kpzScaledBottomRankExteriorReadout 0 0
          (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n) ⁻¹' S := by
    obtain ⟨S₀,mS₀,h₀⟩ := exists_kpzScaledTentForceCap_macro_eq_dyadicExterior_preimage 0 0 0 (by decide)
      a L n j.val j.isLt M (fun z ↦ z 0) (continuous_apply 0)
    obtain ⟨S₁,mS₁,h₁⟩ := exists_kpzScaledTentForceCap_macro_eq_dyadicExterior_preimage 1 0 0 (by decide)
      a L n j.val j.isLt M (fun z ↦ (z 0+z 1)/2) (((continuous_apply 0).add (continuous_apply 1)).div_const _)
    refine ⟨S₀ ∩ S₁,mS₀.inter mS₁,?_⟩
    unfold C
    rw [h₀,h₁,preimage_inter]
  have mC : MeasurableSet C := by
    obtain ⟨S,mS,hS⟩ := hExterior 0 ⟨0,by norm_num⟩
    rw [hS]
    exact (measurable_kpzScaledBottomRankExteriorReadout _ _ _ _) mS
  have hV (n : ℕ) : μ.toMeasure (C ∩ V n) ≤
      ENNReal.ofReal ((2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)*((2:ℝ)*(8/9)^8)^n)+
        ENNReal.ofReal (((L:ℝ)/(4*D))*((2:ℝ)/3)^n)*Q :=
    measure_kpzScaledDyadicMidpointBad_inter_le μ 0 0 a hL hD n c C Q
      (fun j ↦ hGibbs 1 _ _ (by positivity)) (hExterior n)
      (sum_lintegral_kpzScaledSecondDyadicMidpointForce_cap_le μ a hL n c hc hM
        (fun m ↦ hGibbs m _ _ (by positivity)))
  have hSum : ∑' n, μ.toMeasure (C ∩ V n) ≤ kpzDyadicMidpointTailMassBudget L Q D :=
    tsum_le_kpzDyadicMidpointTailMassBudget hL hD Q _ hV
  have hR : (3/4:ℝ) ≤ (1/2:ℝ)^(1/4:ℝ) := by
    have hPow : (((1/2:ℝ)^(1/4:ℝ))^(4:ℕ)) = 1/2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ))]
      norm_num
    apply le_of_pow_le_pow_left₀ (n := 4) (by positivity) (by positivity)
    exact (show ((3/4:ℝ)^4) ≤ 1/2 by norm_num).trans_eq hPow.symm
  have hB : kpzDyadicMidpointTolerance L D ≤ A*((3:ℝ)/4-1/2) := by
    linarith only [hTol]
  have hBound := measure_dyadic_modulus_bad_le (μ.toMeasure.restrict C) f
    (fun p ↦ (p 1).continuous.comp (by fun_prop)) hA
    (show 0 < (1/4:ℝ) by norm_num) (show 0 < (3/4:ℝ) by norm_num)
    (show (3/4:ℝ) < 1 by norm_num) hR hB
  have hEvent (n : ℕ) : {p | ∃ k : ℤ, 0 ≤ k ∧ k < ((2^n:ℕ):ℤ) ∧
      kpzDyadicMidpointTolerance L D*((3:ℝ)/4)^n < |dyadicMidpointChordDefect (f p) n k|} ⊆ V n := by
    rintro p ⟨k,hk₀,hk₁,hp⟩
    have hEq : ((k.toNat:ℕ):ℤ) = k := Int.toNat_of_nonneg hk₀
    have hJ : k.toNat < 2^n := by exact_mod_cast (show ((k.toNat:ℕ):ℤ) < ((2^n:ℕ):ℤ) from hEq ▸ hk₁)
    let j : Fin (2^n) := ⟨k.toNat,hJ⟩
    refine ⟨j,?_⟩
    rw [← hEq] at hp
    rwa [abs_dyadicMidpointChordDefect_affine_eq p 1 a L n k.toNat] at hp
  have hRestrict : (μ.toMeasure.restrict C) E ≤ μ.toMeasure B+kpzDyadicMidpointTailMassBudget L Q D := by
    refine hBound.trans (add_le_add ?_ ?_)
    · exact Measure.restrict_le_self B
    · refine (tsum_le_tsum (fun n ↦ ?_)).trans hSum
      rw [Measure.restrict_apply' mC,inter_comm]
      exact measure_mono (inter_subset_inter_right _ (hEvent n))
  have hSub : E ⊆ Cᶜ ∪ (E ∩ C) := by
    intro p hp
    by_cases h : p ∈ C
    · exact Or.inr ⟨hp,h⟩
    · exact Or.inl h
  change μ.toMeasure E ≤ μ.toMeasure Cᶜ+μ.toMeasure {p | A < dist (p 1 (a+L)) (p 1 a)}+
    kpzDyadicMidpointTailMassBudget L Q D
  refine ((measure_mono hSub).trans (measure_union_le ..)).trans ?_
  rw [← Measure.restrict_apply' mC,add_assoc]
  simpa only [B,f,mul_zero,mul_one,add_zero] using add_le_add le_rfl hRestrict

end HalfSpaceKPZ.Polymer
