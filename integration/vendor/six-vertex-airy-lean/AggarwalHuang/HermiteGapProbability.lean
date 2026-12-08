import AggarwalHuang.HermiteCorrelationPositivity

/-!
# Finite prelimit gap probabilities

Apply inclusion-exclusion to the finite labels in a region and
identify its factorial moments from the determinant density.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Airy SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def softEdgeRegionCount {T : Finset ℝ} {m n : ℕ} (e : Fin (m+1) ≃ T)
    (A : Set (T × ℝ)) (z : Fin (m+1) → Fin n → ℝ) : ℕ :=
  Nat.card {i : Fin (m+1) × Fin n // (e i.1,z i.1 i.2) ∈ A}

private theorem softEdgeRegionCount_le {T : Finset ℝ} {m n : ℕ} (e : Fin (m+1) ≃ T)
    (A : Set (T × ℝ)) (z : Fin (m+1) → Fin n → ℝ) :
    softEdgeRegionCount e A z ≤ (m+1)*n := by
  classical
  rw [softEdgeRegionCount,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (by simp)

theorem softEdgeTupleMass_region_eq_descFactorial {T : Finset ℝ} {m n : ℕ} (e : Fin (m+1) ≃ T)
    (A : Set (T × ℝ)) (k : ℕ) (z : Fin (m+1) → Fin n → ℝ) :
    softEdgeTupleMass e (regionTupleTest T A k) z =
      (softEdgeRegionCount e A z).descFactorial k := by
  classical
  let L := Fin (m+1) × Fin n
  let S (i : L) := (e i.1,z i.1 i.2) ∈ A
  let P (p : Fin k ↪ L) := ∀ j, S (p j)
  have h (p : Fin k ↪ L) : regionTupleTest T A k (fun i => (e (p i).1,z (p i).1 (p i).2)) =
      if P p then (1:ℝ≥0∞) else 0 := by
    unfold regionTupleTest
    simp [Set.indicator_apply,P,S]
  let E : {p : Fin k ↪ L // P p} ≃ (Fin k ↪ {i : L // S i}) := {
    toFun p := ⟨fun j => ⟨p.val j,p.property j⟩,
      fun a b hab => p.val.injective (congrArg Subtype.val hab)⟩
    invFun q := ⟨q.trans (Function.Embedding.subtype S),fun j => (q j).property⟩
    left_inv p := Subtype.ext (Function.Embedding.ext fun _ => rfl)
    right_inv q := Function.Embedding.ext fun _ => rfl }
  unfold softEdgeTupleMass
  rw [Finset.sum_congr rfl (fun p _ => h p),Finset.sum_boole]
  rw [← Fintype.card_subtype P,Fintype.card_congr E,Fintype.card_embedding_eq,Fintype.card_fin]
  rw [softEdgeRegionCount,Nat.card_eq_fintype_card]

def softEdgeGapEvent {T : Finset ℝ} {m : ℕ} (n : ℕ) (e : Fin (m+1) ≃ T)
    (A : Set (T × ℝ)) : Set (BridgeFamily n) :=
  {p | softEdgeRegionCount e A (observeSoftEdgeDysonList n (fun i => (e i).val) p) = 0}

private theorem measurableSet_softEdgeGapEvent {T : Finset ℝ} {m n : ℕ}
    (e : Fin (m+1) ≃ T) {A : Set (T × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (softEdgeGapEvent n e A) := by
  have hM : Measurable (fun p : BridgeFamily n => softEdgeTupleMass
      e (regionTupleTest T A 1) (observeSoftEdgeDysonList n (fun i => (e i).val) p)) :=
    (measurable_softEdgeTupleMass e (measurable_regionTupleTest T A hA 1)).comp
      (measurable_observeSoftEdgeDysonList _)
  convert hM (measurableSet_singleton (0:ℝ≥0∞)) using 1
  ext p
  simp [softEdgeGapEvent,softEdgeTupleMass_region_eq_descFactorial]

def finiteHermiteRegionIntegral (T : Finset ℝ) (A : Set (T × ℝ)) (n k : ℕ) : ℝ :=
  ∫ z : Fin k → T × ℝ in Set.univ.pi (fun _ : Fin k => A),
    finiteHermiteCorrelationDensity T n k z
      ∂Measure.pi fun _ : Fin k => finiteTimeIntensity T

theorem integral_softEdgeTupleMass_region {T : Finset ℝ} {m n : ℕ}
    (hn : 0 < n) (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    {A : Set (T × ℝ)} (hA : MeasurableSet A) (k : ℕ) :
    let M := fun p : BridgeFamily n => softEdgeTupleMass e (regionTupleTest T A k)
      (observeSoftEdgeDysonList n (fun i => (e i).val) p)
    Integrable (fun p => (M p).toReal) (hermitianBridgeFamilyMeasure n) ∧
    (∫ p, (M p).toReal ∂hermitianBridgeFamilyMeasure n) = finiteHermiteRegionIntegral T A n k := by
  dsimp only
  let M := fun p : BridgeFamily n => softEdgeTupleMass e (regionTupleTest T A k)
    (observeSoftEdgeDysonList n (fun i => (e i).val) p)
  let μ := hermitianBridgeFamilyMeasure n
  have hm : Measurable M := (measurable_softEdgeTupleMass e (measurable_regionTupleTest T A hA k)).comp
    (measurable_observeSoftEdgeDysonList _)
  have hfin : (∫⁻ p, M p ∂μ) < ∞ := by
    have hB (p : BridgeFamily n) :
        M p ≤ (Fintype.card (Fin k ↪ (Fin (m+1) × Fin n)):ℝ≥0∞) := by
      unfold M softEdgeTupleMass
      refine (Finset.sum_le_sum (g := fun _ => (1:ℝ≥0∞)) fun i _ => ?_).trans_eq (by simp)
      let x : Fin k → T × ℝ := fun j =>
        (e (i j).1,observeSoftEdgeDysonList n (fun i => (e i).val) p (i j).1 (i j).2)
      change (Set.univ.pi (fun _ : Fin k => A)).indicator (fun _ => (1:ℝ≥0∞)) x ≤ 1
      by_cases hx : x ∈ Set.univ.pi (fun _ : Fin k => A) <;> simp [hx]
    refine (lintegral_mono hB).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top μ Set.univ)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne,?_⟩
  change (∫ p, (M p).toReal ∂μ) = _
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)]
  have h := lintegral_softEdgeTupleMass_eq_correlation hn e ht (measurable_regionTupleTest T A hA k)
  change (∫⁻ p, M p ∂μ) = _ at h
  rw [h]
  let S := Set.univ.pi (fun _ : Fin k => A)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => hA
  let ν := Measure.pi fun _ : Fin k => finiteTimeIntensity T
  let H (z : Fin k → T × ℝ) := ENNReal.ofReal (finiteHermiteCorrelationDensity T n k z)
  have hH : Measurable H := ENNReal.measurable_ofReal.comp (measurable_finiteHermiteCorrelationDensity T n k)
  have hTest (z : Fin k → T × ℝ) :
      H z*regionTupleTest T A k z = S.indicator H z := by
    change H z*S.indicator (fun _ => 1) z = S.indicator H z
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz,mul_one]
    · simp only [indicator_of_notMem hz,mul_zero]
  change (∫⁻ z, H z*regionTupleTest T A k z ∂ν).toReal = _
  simp_rw [hTest]
  rw [lintegral_indicator hS,← integral_toReal hH.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold finiteHermiteRegionIntegral
  apply integral_congr_ae (ae_of_all _ fun z => ENNReal.toReal_ofReal
    (finiteHermiteCorrelationDensity_nonneg hn e ht z))

private theorem finite_gap_binomial {N L : ℕ} (h : L ≤ N) :
    ∑ k ∈ Finset.range (N+1), (-1:ℝ)^k * ((L.descFactorial k:ℝ)/(k.factorial:ℝ)) =
      if L = 0 then 1 else 0 := by
  have hTerm (k : ℕ) : (L.descFactorial k:ℝ)/(k.factorial:ℝ) = (L.choose k:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    field_simp
  simp_rw [hTerm]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    (fun k _ hk => by rw [Nat.choose_eq_zero_of_lt (by simpa using hk),Nat.cast_zero,mul_zero])]
  calc
    _ = (0:ℝ)^L := by
      simpa only [one_pow,mul_one,neg_add_cancel] using (add_pow (-1:ℝ) 1 L).symm
    _ = _ := by by_cases hL : L = 0 <;> simp [hL]

/-- A gap probability of the actual finite soft-edge process is its
Fredholm inclusion-exclusion series. -/
theorem softEdgeGapProbability_eq_fredholm {T : Finset ℝ} {m n : ℕ} (hn : 0 < n)
    (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    {A : Set (T × ℝ)} (hA : MeasurableSet A) :
    ((hermitianBridgeFamilyMeasure n) (softEdgeGapEvent n e A)).toReal =
      ∑' k : ℕ, (-1:ℝ)^k * (finiteHermiteRegionIntegral T A n k/(k.factorial:ℝ)) := by
  let N := (m+1)*n
  let μ := hermitianBridgeFamilyMeasure n
  let G := softEdgeGapEvent n e A
  let M (k : ℕ) (p : BridgeFamily n) := softEdgeTupleMass e (regionTupleTest T A k)
    (observeSoftEdgeDysonList n (fun i => (e i).val) p)
  let F (k : ℕ) (p : BridgeFamily n) := (-1:ℝ)^k *((M k p).toReal/(k.factorial:ℝ))
  rw [tsum_eq_sum (s := Finset.range (N+1))]
  · have hEval (p : BridgeFamily n) :
        (∑ k ∈ Finset.range (N+1), F k p) = G.indicator (fun _ => (1:ℝ)) p := by
      have h := finite_gap_binomial (softEdgeRegionCount_le e A
        (observeSoftEdgeDysonList n (fun i => (e i).val) p))
      simpa [F,M,G,softEdgeGapEvent,Set.indicator_apply,softEdgeTupleMass_region_eq_descFactorial,
        ENNReal.toReal_natCast] using h
    have hF (k : ℕ) : Integrable (F k) μ :=
      ((integral_softEdgeTupleMass_region hn e ht hA k).1.div_const _).const_mul _
    have hS (k : ℕ) :
        (∫ p, F k p ∂μ) = (-1:ℝ)^k * (finiteHermiteRegionIntegral T A n k/(k.factorial:ℝ)) := by
      change (∫ p, (-1:ℝ)^k *((M k p).toReal/(k.factorial:ℝ)) ∂μ) = _
      rw [integral_const_mul,integral_div,(integral_softEdgeTupleMass_region hn e ht hA k).2]
    simp_rw [← hS]
    rw [← integral_finsetSum _ (fun k _ => hF k)]
    simp_rw [hEval]
    rw [integral_indicator (measurableSet_softEdgeGapEvent e hA),setIntegral_const]
    simp [measureReal_def,μ]
  · intro k hk
    have hN : N < k := by simpa using hk
    have hF : finiteHermiteRegionIntegral T A n k = 0 := by
      rw [← (integral_softEdgeTupleMass_region hn e ht hA k).2]
      change (∫ p, (M k p).toReal ∂μ) = 0
      have hZero (p : BridgeFamily n) : M k p = 0 := by
        unfold M
        rw [softEdgeTupleMass_region_eq_descFactorial,Nat.descFactorial_eq_zero_iff_lt.mpr
          ((softEdgeRegionCount_le e A _).trans_lt hN),Nat.cast_zero]
      simp_rw [hZero,ENNReal.toReal_zero,integral_zero]
    rw [hF,zero_div,mul_zero]

end

end AggarwalHuang
