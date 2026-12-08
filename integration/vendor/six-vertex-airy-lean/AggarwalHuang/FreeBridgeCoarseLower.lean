import AggarwalHuang.FreeBridgeCoarseLowerRank
import AggarwalHuang.TallPreliminaryFailureRate

/-!
# The all-rank lower height estimate of Lemma 4.35

The actual bottom-path error decays exponentially in the particle count.
The shifted Airy error has Gaussian logarithmic decay. Both survive the
finite union over ranks with a common Gaussian logarithmic estimate.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def freeBridgeCoarseLowerBand (A B T M : ℝ) (m : ℕ) : Set (Block m) :=
  {p | ∀ (i : Fin (m+1)) (t : UnitTime),
    coarseLowerReferenceProfile A B T M (m+1) i.val (physicalTime 0 T t) ≤ Real.sqrt T*p i t}

theorem isClosed_freeBridgeCoarseLowerBand (A B T M : ℝ) (m : ℕ) :
    IsClosed (freeBridgeCoarseLowerBand A B T M m) := by
  have hEq : freeBridgeCoarseLowerBand A B T M m=
      ⋂ (i : Fin (m+1)) (t : UnitTime),{p : Block m |
        coarseLowerReferenceProfile A B T M (m+1) i.val (physicalTime 0 T t) ≤ Real.sqrt T*p i t} := by
    ext p
    simp only [freeBridgeCoarseLowerBand,mem_setOf_eq,mem_iInter]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)

/-- The lower height bound with the exact parabolic profile and the
constant `2 A²+B+3`, using the proved actual Airy realization. -/
theorem exists_freeBridgeCoarseLower_cutoff_of_Airy {Q : ProbabilityMeasure Ensemble}
    (hQ : Airy.IsStationaryAiryLaw (Q : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((Q : Measure Ensemble).map scaledParabolicAiry))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℕ,4 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+2 → ∀ T : ℝ,0 < T → T ≤ A*((m+2:ℕ):ℝ)^(1/3:ℝ) → ∀ M : ℝ,
      ∀ {x y : Fin (m+2) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i : Fin (m+2),-B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x i ∧
        -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y i) →
      freeOrderedBridgeMeasure x y (freeBridgeCoarseLowerBand A B T M (m+1))ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+2))^2)) := by
  obtain ⟨K₁,hK₁,C₀,C₁,c,hC₀,hC₁,hc,hRank⟩ :=
    exists_freeBridgeCoarseLowerRank_cutoff_of_Airy hQ hG hA hB
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp (eventually_rankExp_le_logSquare hc)
  have hLogAt : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K₃,hK₃⟩ := eventually_atTop.mp (hLogAt.eventually_ge_atTop (2/c))
  let K := max K₁ (max K₂ K₃)
  have hOne : K₁ ≤ K := le_max_left _ _
  have hTwo : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hThree : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let C := C₀+2*C₁
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨K,hK₁.trans hOne,C,c/2,hC,by positivity,?_⟩
  intro m hm T hT hTn M x y hx hy hEndpoints
  let n := m+2
  let F := freeBridgeCoarseLowerCrossing A B T M m
  have hRankExp := hK₂ n (hTwo.trans hm) n le_rfl
  have hEach (i : Fin (m+2)) :
      freeOrderedBridgeMeasure x y (F i) ≤ ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
    have h := hRank m (hOne.trans hm) T hT hTn M hx hy hEndpoints i
    have hBottom : ENNReal.ofReal (C₀*Real.exp (-(1/5:ℝ)*(n:ℝ))) ≤
        ENNReal.ofReal (C₀*Real.exp (-c*(Real.log n)^2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRankExp hC₀.le)
    have hBound := h.trans (add_le_add_left hBottom _)
    have hEq : ENNReal.ofReal (C₀*Real.exp (-c*(Real.log n)^2))+
        2*ENNReal.ofReal (C₁*Real.exp (-c*(Real.log n)^2))=
        ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [C]
      ring
    exact hBound.trans_eq (by simpa only [n,Nat.cast_add,Nat.cast_ofNat] using hEq)
  have hUnion : (freeBridgeCoarseLowerBand A B T M (m+1))ᶜ=⋃ i : Fin (m+2),F i := by
    ext p
    simp only [freeBridgeCoarseLowerBand,freeBridgeCoarseLowerCrossing,F,mem_compl_iff,
      mem_setOf_eq,not_forall,not_le,mem_iUnion]
  rw [hUnion]
  have hSum : freeOrderedBridgeMeasure x y (⋃ i,F i) ≤
      ENNReal.ofReal ((n:ℝ)*(C*Real.exp (-c*(Real.log n)^2))) := by
    refine (measure_iUnion_le F).trans ((ENNReal.tsum_le_tsum hEach).trans_eq ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine hSum.trans (ENNReal.ofReal_le_ofReal ?_)
  suffices hFinal : (n:ℝ)*(C*Real.exp (-c*(Real.log n)^2)) ≤ C*Real.exp (-(c/2)*(Real.log n)^2) by
    simpa only [n,Nat.cast_add,Nat.cast_ofNat] using hFinal
  have hnP : 0 < (n:ℝ) := by dsimp only [n]; positivity
  have hLog : 2/c ≤ Real.log (n:ℝ) := hK₃ n (hThree.trans hm)
  have hLogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg
    (by dsimp only [n]; exact_mod_cast (show 1 ≤ m+2 by omega))
  have hTwoLog : 2 ≤ c*Real.log (n:ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hLog
  have hExponent : Real.log (n:ℝ)-c*(Real.log n)^2 ≤ -(c/2)*(Real.log n)^2 := by
    have hProduct := mul_le_mul_of_nonneg_right hTwoLog hLogN
    nlinarith only [hProduct]
  calc
    _ = C*Real.exp (Real.log (n:ℝ)-c*(Real.log n)^2) := by
      rw [Real.exp_sub,Real.exp_log hnP,
        show -c*(Real.log n)^2=-(c*(Real.log n)^2) by ring,Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) hC.le

/-- The independent construction of the actual Airy law discharges
the reference premises in the finite bridge lower estimate. -/
theorem exists_freeBridgeCoarseLower_cutoff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℕ,4 ≤ K ∧ ∃ C c : ℝ,0 < C ∧ 0 < c ∧
      ∀ m : ℕ,K ≤ m+2 → ∀ T : ℝ,0 < T → T ≤ A*((m+2:ℕ):ℝ)^(1/3:ℝ) → ∀ M : ℝ,
      ∀ {x y : Fin (m+2) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i : Fin (m+2),-B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*x i ∧
        -B*((i.val:ℝ)+1)^(2/3:ℝ)-M ≤ Real.sqrt T*y i) →
      freeOrderedBridgeMeasure x y (freeBridgeCoarseLowerBand A B T M (m+1))ᶜ ≤
        ENNReal.ofReal (C*Real.exp (-c*(Real.log (m+2))^2)) := by
  obtain ⟨Q,hQ,hG⟩ := exists_stationaryAiryLaw_with_brownianGibbs_of_HermiteEdge
  exact exists_freeBridgeCoarseLower_cutoff_of_Airy hQ hG hA hB

end
end AggarwalHuang
