import AggarwalHuang.TallRectangleInnerExterior

/-!
# Integrating the two conditional comparisons

At fixed ranks the exterior restriction and the Brownian Gibbs
identity give the local profile event of Proposition 16.1.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private theorem tallExterior_compl_subset {X : Type*} {E G P A B : Set X}
    (hG : G ⊆ P) : ((A ∩ B) ∩ P)ᶜ ⊆ (E ∩ G)ᶜ ∪ ((E \ A) ∪ (E \ B)) := by
  intro x hx
  by_cases h : x ∈ E ∩ G
  · by_cases ha : x ∈ A
    · right
      right
      exact ⟨h.1,fun hb => hx ⟨⟨ha,hb⟩,hG h.2⟩⟩
    · exact Or.inr (Or.inl ⟨h.1,ha⟩)
  · exact Or.inl h

/-- The fixed-rank conditional argument in Section 16.3. -/
theorem localAiryProfileGood_of_tallExterior
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {k m M N : ℕ} {B B₀ R C₀ θ ϖ e L : ℝ}
    (hk : 0 < k) (hMk : k ≤ M) (hMm : M ≤ m+1) (hmN : m+1 ≤ N)
    (hB₀ : 1 ≤ B₀) (hR : 0 ≤ R) (hC₀ : 1 < C₀)
    (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hϖ : ϖ ∈ Ioo (0:ℝ) (1/2)) (he : e ≤ θ^4)
    (hLog : (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2)
    (hLogGap : (Real.log (N:ℝ))^25 ≤ (Real.log ((m+1:ℕ):ℝ))^30)
    (hRef : TallConditionalProfileAt k (m+1) (B₀+R) R C₀ θ ϖ)
    (hHigh : μ (boundaryTallRectangleEvent N k 4 B L ∩
      onScaleGapEvent N (onScaleInterval k 4) R)ᶜ ≤ ENNReal.ofReal ϖ)
    (hInner : 0 < μ (boundaryTallRectangleEvent N k 4 B L) →
      μ (boundaryTallRectangleEvent N k 4 B L \ tallInnerLocationEvent k m B₀) ≤ ENNReal.ofReal (ϖ/4))
    (hCouplings : 0 < μ (boundaryTallRectangleEvent N k 4 B L) →
      let a := -2*onScaleTime k
      let b := 2*onScaleTime k
      let E := boundaryTallRectangleEvent N k 4 B L
      ∃ A : Set Ensemble, A ⊆ E ∧ MeasurableSet[exteriorSigma 0 m a b] A ∧
        μ (E \ A) ≤ ENNReal.ofReal (ϖ/4) ∧
        ∀ᵐ X ∂μ.restrict A, TallBlockComparisons k M e (ϖ/4)
          (avoidanceBlockMeasure 1 a b 0 m X)
          (freeOrderedBridgeMeasure (fun i => X i.val a/tallBridgeUnitScale k)
            (fun i => X i.val b/tallBridgeUnitScale k))) :
    LocalAiryProfileGood μ C₀ θ ϖ k := by
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  let δ := ϖ/4
  let E := boundaryTallRectangleEvent N k 4 B L
  let F := onScaleGapEvent N (onScaleInterval k 4) R
  let G := onScaleGapEvent N (onScaleEndpoints k 2) R
  let U := tallInnerLocationEvent k m B₀
  have hkN : k ≤ N := hMk.trans (hMm.trans hmN)
  have hδ : 0 < δ := div_pos hϖ.1 (by norm_num)
  have hGoodE : μ Eᶜ ≤ ENNReal.ofReal ϖ :=
    (measure_mono (compl_subset_compl.mpr inter_subset_left)).trans hHigh
  have hGoodF : μ Fᶜ ≤ ENNReal.ofReal ϖ :=
    (measure_mono (compl_subset_compl.mpr inter_subset_right)).trans hHigh
  have hEM : MeasurableSet E := by
    have hN : (N-1)+1 = N := Nat.sub_add_cancel (hk.trans_le hkN)
    have h := measurableSet_boundaryTallRectangle_exterior (N-1) k (A := 4) (B := B) (L := L) (by norm_num)
    rw [hN] at h
    exact exteriorSigma_le _ _ _ _ _ h
  have hEP : 0 < μ E := by
    by_contra! h
    have hZ : μ E = 0 := nonpos_iff_eq_zero.mp h
    rw [measure_compl hEM (measure_ne_top _ _),measure_univ,hZ,tsub_zero] at hGoodE
    have hlt : ENNReal.ofReal ϖ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (hϖ.2.trans (by norm_num))
    exact hlt.not_ge hGoodE
  have hUPr : μ (E \ U) ≤ ENNReal.ofReal δ := hInner hEP
  obtain ⟨A,hAE,hAM,hAP,hAC⟩ := hCouplings hEP
  let K := (A ∩ U) ∩ G
  have hKM : MeasurableSet[exteriorSigma 0 m a b] K :=
    (hAM.inter (measurableSet_tallInnerLocationEvent k m B₀)).inter
      (measurableSet_tallEndpointGap_exterior N k m R)
  have hKPr : μ Kᶜ ≤ ENNReal.ofReal (3*ϖ/2) := by
    apply (measure_mono (tallExterior_compl_subset (fun _ h => tallEndpointGap_of_fullGap h))).trans
    refine (measure_union_le _ _).trans ((add_le_add hHigh
      ((measure_union_le _ _).trans (add_le_add hAP hUPr))).trans ?_)
    rw [← ENNReal.ofReal_add hδ.le hδ.le,← ENNReal.ofReal_add hϖ.1.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    linarith only []
  have hRank : ⌊θ^3*(k:ℝ)⌋₊ ≤ m+1 := by
    have hθ1 : θ ≤ 1 := hθ.2.le.trans (by norm_num)
    have hY : θ^3 ≤ (1:ℝ) := by simpa using pow_le_pow_left₀ hθ.1.le hθ1 3
    have hFloor := Nat.floor_le (mul_nonneg (pow_nonneg hθ.1.le 3) (Nat.cast_nonneg k))
    apply (Nat.cast_le (α := ℝ)).mp
    exact hFloor.trans ((mul_le_of_le_one_left (Nat.cast_nonneg k) hY).trans
      (by exact_mod_cast hMk.trans hMm))
  have hGapB : μ (extractBlock a b 0 m ⁻¹' tallBlockGapEvent m N θ R)ᶜ ≤ ENNReal.ofReal ϖ :=
    (measure_mono (compl_subset_compl.mpr (fun _ h => extractBlock_mem_tallBlockGapEvent hk
      hmN hθ h))).trans hGoodF
  apply localAiryProfileGood_of_conditional_gapFit hG hk hC₀ hθ hϖ.1.le hRank
    (isClosed_tallBlockGapEvent m N θ R).measurableSet hKM hKPr hGapB
  have hKA : K ⊆ A := fun _ h => h.1.1
  have hComp : ∀ᵐ X ∂μ.restrict K, TallBlockComparisons k M e δ
      (avoidanceBlockMeasure 1 a b 0 m X)
      (freeOrderedBridgeMeasure (fun i => X i.val a/tallBridgeUnitScale k)
        (fun i => X i.val b/tallBridgeUnitScale k)) :=
    (ae_mono (Measure.restrict_mono hKA le_rfl)) hAC
  filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hKM),ae_restrict_of_ae hG.2.1,hComp]
    with X hX hOrder hComp
  let x (i : Fin (m+1)) := X i.val a
  let y (i : Fin (m+1)) := X i.val b
  have hOrd (t : ℝ) : StrictAnti (fun i : Fin (m+1) => X i.val t) :=
    Fin.strictAnti_iff_succ_lt.mpr fun j => hOrder j.val t
  have haEnd : a ∈ onScaleEndpoints k 2 := by change a ∈ ({a,b} : Set ℝ); simp
  have hbEnd : b ∈ onScaleEndpoints k 2 := by change b ∈ ({a,b} : Set ℝ); simp
  have hData (t : ℝ) (ht : t ∈ onScaleEndpoints k 2) :
      TallRectangleEndpointData k (B₀+R) (fun i : Fin (m+1) => X i.val t) := by
    have hGAP : X ∈ onScaleGapEvent N {t} R := by
      intro i j hij hj s hs
      obtain rfl : s = t := mem_singleton_iff.mp hs
      exact hX.2 i j hij hj _ ht
    exact tallRectangleEndpointData_of_GAP_and_location hmN hB₀ hR hLogGap hGAP
      (fun i hi => hX.1.2 i hi t ht)
  obtain ⟨γ,η,A₀,F₀,hγ,hη,hγ₀,hη₀,hA₀,hF₀,hErr,hAbove,hBelow⟩ :=
    lift_tallBlockComparisons hk hComp
  have hB :=
    hRef x y (hOrd a) (hOrd b) (hData a haEnd) (hData b hbEnd)
      hMm hMm hMk (hMm.trans hmN) hLog _ he γ.toMeasure η.toMeasure (hγ.trans hη.symm) hγ₀ hη₀
      A₀ F₀ hA₀ hF₀ hErr hAbove hBelow
  rw [hγ,measure_map_liftTallBlock_extractBlock hk] at hB
  exact hB

end

end AggarwalHuang
