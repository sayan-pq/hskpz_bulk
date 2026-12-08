import AggarwalHuang.TallAirySupersolution
import AggarwalHuang.TallReferencePathComparison
import AggarwalHuang.TallRectangleLowerLocation

/-!
# Upper inner endpoint estimates

The Airy supersolution dominates BTR on the two outer endpoints and
the lower wall. Conditional monotonicity and the reference band then
give the required upper bound at the two inner endpoints.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def tallSupersolutionExterior (k m : ℕ) (B : ℝ) : Set Ensemble :=
  {Y | (∀ i < m+1, ∀ t ∈ onScaleEndpoints k 4,
      B*onScaleTime k^2-B⁻¹*onScaleRankHeight i ≤ Y i t) ∧
    (∀ t ∈ onScaleInterval k 4,
      B*onScaleTime k^2-B⁻¹*onScaleRankHeight (m+1) ≤ Y (m+1) t)}

private theorem measurableSet_tallSupersolutionExterior (k m : ℕ) (B : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-4*onScaleTime k) (4*onScaleTime k)]
      (tallSupersolutionExterior k m B) := by
  let a := -4*onScaleTime k
  let b := 4*onScaleTime k
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
  let S (i : ℕ) := B*onScaleTime k^2-B⁻¹*onScaleRankHeight i
  let E (i : Fin (m+1)) :=
    {Y : Ensemble | S i.val ≤ Y i.val a} ∩ {Y : Ensemble | S i.val ≤ Y i.val b}
  let W := {Y : Ensemble | ∀ t ∈ onScaleInterval k 4, S (m+1) ≤ Y (m+1) t}
  have hA (i : ℕ) : Measurable (fun X : Ensemble => X i a) :=
    measurable_eval_exterior 0 m i a b a (fun h => lt_irrefl _ h.2.1)
  have hB (i : ℕ) : Measurable (fun X : Ensemble => X i b) :=
    measurable_eval_exterior 0 m i a b b (fun h => lt_irrefl _ h.2.2)
  have hE (i : Fin (m+1)) : MeasurableSet (E i) :=
    (measurableSet_le measurable_const (hA i)).inter (measurableSet_le measurable_const (hB i))
  have hW : MeasurableSet W := by
    have hMW (t : ℝ) : Measurable (fun X : Ensemble => X (m+1) t) :=
      measurable_eval_exterior 0 m (m+1) a b t (fun h => by have hh := h.1.2; omega)
    simpa only [W,sub_nonpos] using
      measurableSet_forall_continuous_nonpos_on (onScaleInterval k 4)
        (fun (X : Ensemble) t => S (m+1)-X (m+1) t)
        (fun X => continuous_const.sub (X (m+1)).continuous)
        (fun t => measurable_const.sub (hMW t))
  have he : tallSupersolutionExterior k m B = (⋂ i : Fin (m+1), E i) ∩ W := by
    ext X
    simp only [tallSupersolutionExterior,mem_inter_iff,mem_setOf_eq,mem_iInter,W]
    have hT (i : ℕ) : (∀ t ∈ onScaleEndpoints k 4, S i ≤ X i t) ↔
        S i ≤ X i a ∧ S i ≤ X i b := by
      change (∀ t ∈ ({a,b} : Set ℝ), _) ↔ _
      simp
    exact and_congr_left fun _ => ⟨fun h i => (hT i).mp (h i i.isLt),
      fun h i hi => (hT i).mpr (h ⟨i,hi⟩)⟩
  rw [he]
  exact (MeasurableSet.iInter hE).inter hW

private theorem physicalTime_mem_onScaleInterval (k : ℕ) (t : UnitTime) :
    physicalTime (-4*onScaleTime k) (4*onScaleTime k) t ∈ onScaleInterval k 4 := by
  let T := onScaleTime k
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change -4*T ≤ -4*T+(4*T-(-4*T))*(t:ℝ) ∧
    -4*T+(4*T-(-4*T))*(t:ℝ) ≤ 4*T
  constructor
  · nlinarith only [mul_nonneg hT t.2.1]
  · nlinarith only [mul_nonneg hT (sub_nonneg.mpr t.2.2)]

private theorem onScaleEndpoints_subset_interval (k : ℕ) :
    onScaleEndpoints k 4 ⊆ onScaleInterval k 4 := by
  intro t ht
  have hT : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases (show t = -4*onScaleTime k ∨ t = 4*onScaleTime k from by
    simpa only [onScaleEndpoints,mem_insert_iff,mem_singleton_iff] using ht) with rfl | rfl
  · exact ⟨le_rfl,by linarith⟩
  · exact ⟨by linarith,le_rfl⟩

private theorem tallSupersolutionExterior_of_band {Y : Ensemble} {k m : ℕ} {B : ℝ}
    (h : Y ∈ tallAirySupersolutionBand (m+2) k B) :
    Y ∈ tallSupersolutionExterior k m B := by
  refine ⟨fun i hi t ht => (h i (by omega) t (onScaleEndpoints_subset_interval k ht)).1,?_⟩
  exact fun t ht => (h (m+1) (by omega) t ht).1

private theorem tallBridgeExteriorLE_of_BTR {X Y : Ensemble} {k m : ℕ} {B L : ℝ}
    (hX : X ∈ boundaryTallRectangleEvent (m+1) k 4 B L)
    (hY : Y ∈ tallSupersolutionExterior k m B) :
    TallBridgeExteriorLE (-4*onScaleTime k) (4*onScaleTime k) m X Y := by
  refine ⟨?_,?_⟩
  · intro i hi
    have ha : -4*onScaleTime k ∈ onScaleEndpoints k 4 := by simp [onScaleEndpoints]
    have hb : 4*onScaleTime k ∈ onScaleEndpoints k 4 := by simp [onScaleEndpoints]
    exact ⟨(hX.1 i hi _ ha).2.trans (hY.1 i hi _ ha),
      (hX.1 i hi _ hb).2.trans (hY.1 i hi _ hb)⟩
  · intro t
    have ht := physicalTime_mem_onScaleInterval k t
    exact (hX.2.1 _ ht).2.trans (hY.2 _ ht)

/-- The upper half of the inner endpoint location event. -/
def tallInnerUpperLocationEvent (k n : ℕ) (B : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ t ∈ onScaleEndpoints k 2,
    X i t ≤ B*onScaleTime k^2-B⁻¹*onScaleRankHeight i}

private theorem eventually_innerUpper_budget (P : ℕ) {C δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      C/(k:ℝ)^3 ≤ 1/2 ∧ 2*((P*k:ℕ):ℝ)*(2*(C/(k:ℝ)^3)) ≤ δ := by
  have hInv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hOne : Tendsto (fun k : ℕ => C/(k:ℝ)^3) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv,← inv_pow]
    simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] using (hInv.pow 3).const_mul C
  have hTwo : Tendsto (fun k : ℕ => (4*(P:ℝ)*C)*(k:ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hInv.pow 2).const_mul (4*(P:ℝ)*C)
  filter_upwards [hOne.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hTwo.eventually_le_const hδ,eventually_gt_atTop (0:ℕ)] with k h₁ h₂ hk
  refine ⟨h₁,?_⟩
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  convert h₂ using 1
  push_cast
  field_simp
  ring

theorem eventually_tallInnerUpperLocationEstimate
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {P : ℕ} (hP : 0 < P) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ,
      μ (boundaryTallRectangleEvent (P*k) k 4 B L \
        tallInnerUpperLocationEvent k (P*k) (192*B^3)) ≤ ENNReal.ofReal δ := by
  obtain ⟨C,hC,hSup⟩ := eventually_tallAirySupersolution hA hAG P hB
  filter_upwards [hSup,eventually_innerUpper_budget (C := C) P hδ,eventually_gt_atTop (0:ℕ)]
    with k hSup hBudget hk L
  obtain ⟨ν,hν,hBand⟩ := hSup
  let N := P*k
  let m := N-1
  let T := onScaleTime k
  let a := -4*T
  let b := 4*T
  let a' := -2*T
  let b' := 2*T
  let H := tallAirySupersolutionBand (N+1) k B
  let D := tallSupersolutionExterior k m B
  let E := boundaryTallRectangleEvent N k 4 B L
  let ε := C/(k:ℝ)^3
  let z (i : ℕ) := 192*B^3*T^2-(192*B^3)⁻¹*onScaleRankHeight i
  have hε0 : 0 ≤ ε := by unfold ε; positivity
  have hN : 0 < N := Nat.mul_pos hP hk
  have hm : m+1=N := Nat.sub_add_cancel hN
  have hT : 0 < T := onScaleTime_pos hk
  have hab : a < b := by dsimp [a,b]; linarith only [hT]
  have hEM : MeasurableSet[exteriorSigma 0 m a b] E := by
    dsimp only [E]
    rw [← hm]
    exact measurableSet_boundaryTallRectangle_exterior m k (by norm_num)
  have hDM : MeasurableSet[exteriorSigma 0 m a b] D := measurableSet_tallSupersolutionExterior k m B
  have hDglob : MeasurableSet D := exteriorSigma_le _ _ _ _ _ hDM
  have hDom : ∀ X ∈ E, ∀ Y ∈ D, TallBridgeExteriorLE a b m X Y := by
    intro X hX Y hY
    change X ∈ boundaryTallRectangleEvent N k 4 B L at hX
    rw [← hm] at hX
    exact tallBridgeExteriorLE_of_BTR hX hY
  have hDprob : (1:ℝ≥0∞)/2 ≤ (ν : Measure Ensemble) D := by
    have hS : H ⊆ D := by
      intro Y hY
      change Y ∈ tallAirySupersolutionBand (N+1) k B at hY
      rw [← hm,show m+1+1=m+2 by omega] at hY
      exact tallSupersolutionExterior_of_band hY
    have hP : (ν : Measure Ensemble) Dᶜ ≤ ENNReal.ofReal (1/2) :=
      (measure_mono (compl_subset_compl.mpr hS)).trans (hBand.trans (ENNReal.ofReal_le_ofReal hBudget.1))
    have hP' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)/2)] at hP'
    have hR : (ν : Measure Ensemble).real Dᶜ = 1-(ν : Measure Ensemble).real D :=
      by simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
        (measureReal_compl (μ := (ν : Measure Ensemble)) hDglob)
    have hD' : (1:ℝ)/2 ≤ (ν : Measure Ensemble).real D := by
      rw [← measureReal_def,hR] at hP'
      linarith only [hP']
    have h := ENNReal.ofReal_le_ofReal hD'
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at h
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hB₃ : 1 ≤ B^3 := one_le_pow₀ hB
  have hBR : B ≤ 192*B^3 := (le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)).trans
    (by linarith only [hB₃])
  have hInv : (192*B^3)⁻¹ ≤ B⁻¹ := inv_anti₀ hB0 hBR
  have hRef (i : Fin (m+1)) (t : UnitTime) :
      (ν : Measure Ensemble) {Y | z i.val ≤ Y i.val (physicalTime a b t)} ≤ ENNReal.ofReal ε := by
    refine (measure_mono ?_).trans hBand
    intro Y hY hG
    have hi : i.val < N+1 := i.isLt.trans_le (hm.le.trans (Nat.le_succ _))
    have hV := (hG i.val hi _ (physicalTime_mem_onScaleInterval k t)).2
    have hz : 147*B^3*T^2-B⁻¹*onScaleRankHeight i.val < z i.val := by
      have hr : 0 ≤ onScaleRankHeight i.val := by unfold onScaleRankHeight; positivity
      have hProd := mul_le_mul_of_nonneg_right hInv hr
      have hGap : 0 < 45*B^3*T^2 := by positivity
      dsimp only [z]
      linarith only [hProd,hGap]
    exact hz.not_ge (le_trans hY hV)
  let Z (i : Fin (m+1)) (t : ℝ) := E ∩ {X | z i.val < X i.val t}
  have hEach (i : Fin (m+1)) (t : UnitTime) :
      μ (Z i (physicalTime a b t)) ≤ ENNReal.ofReal (2*ε) := by
    have hSub : Z i (physicalTime a b t) ⊆ E ∩ {X | z i.val ≤ X i.val (physicalTime a b t)} := by
      intro X h
      exact ⟨h.1,(show z i.val < X i.val (physicalTime a b t) from h.2).le⟩
    refine (measure_mono hSub).trans ?_
    refine (gibbs_restricted_upperTail_le_reference hG hν hab m hEM hDM hDprob hDom i t (z i.val)).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (hRef i t) 2
  let v : UnitTime := ⟨1/4,by norm_num⟩
  let w : UnitTime := ⟨3/4,by norm_num⟩
  have hv : physicalTime a b v = a' := by simp [a,b,v,a']; ring
  have hw : physicalTime a b w = b' := by simp [a,b,w,b']; ring
  have hV (i : Fin (m+1)) : μ (Z i a') ≤ ENNReal.ofReal (2*ε) := hv ▸ hEach i v
  have hW (i : Fin (m+1)) : μ (Z i b') ≤ ENNReal.ofReal (2*ε) := hw ▸ hEach i w
  have hSub : E \ tallInnerUpperLocationEvent k N (192*B^3) ⊆
      (⋃ i, Z i a') ∪ ⋃ i, Z i b' := by
    rintro X ⟨hX,hBad⟩
    change ¬ ∀ i < N, ∀ t ∈ onScaleEndpoints k 2, X i t ≤ z i at hBad
    push_neg at hBad
    obtain ⟨i,hi,t,ht,hZ⟩ := hBad
    have hi' : i < m+1 := hi.trans_eq hm.symm
    have ht' : t = a' ∨ t = b' := by simpa only [onScaleEndpoints,mem_insert_iff,mem_singleton_iff] using ht
    rcases ht' with rfl | rfl
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hi'⟩,hX,hZ⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hi'⟩,hX,hZ⟩)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun i _ => hV i))
    ((measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun i _ => hW i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hm,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert hBudget.2 using 1
  ring

/-- The upper location bound along the complete outer resampling interval. -/
def tallPathUpperLocationEvent (k n : ℕ) (B : ℝ) : Set Ensemble :=
  {X | ∀ i < n, ∀ t ∈ onScaleInterval k 4,
    X i t ≤ B*onScaleTime k^2-B⁻¹*onScaleRankHeight i}

theorem eventually_tallPathUpperLocationEstimate
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ c > 0, ∀ (P : ℕ), 0 < P → ∀ B ≥ 1,
      ∀ᶠ k : ℕ in atTop, ∀ L : ℝ,
        μ (boundaryTallRectangleEvent (P*k) k 4 B L \
          tallPathUpperLocationEvent k (P*k) (192*B^3)) ≤
            ENNReal.ofReal (2*Real.exp (-c*(Real.log (k:ℝ))^2)) := by
  obtain ⟨c,hc,hSup⟩ := eventually_tallAirySupersolution_exponential hA hAG
  refine ⟨c,hc,?_⟩
  intro P hP B hB
  have hLog : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSq := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hLog
  have hRate : Tendsto (fun k : ℕ => Real.exp (-c*(Real.log (k:ℝ))^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hSq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  filter_upwards [hSup P hB,hRate.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop (0:ℕ)] with k hSup hBudget hk L
  obtain ⟨ν,hν,hBand⟩ := hSup
  let N := P*k
  let m := N-1
  let T := onScaleTime k
  let a := -4*T
  let b := 4*T
  let H := tallAirySupersolutionBand (N+1) k B
  let D := tallSupersolutionExterior k m B
  let E := boundaryTallRectangleEvent N k 4 B L
  let ε := Real.exp (-c*(Real.log (k:ℝ))^2)
  let z (i : ℕ) := 192*B^3*T^2-(192*B^3)⁻¹*onScaleRankHeight i
  let F : Set (Block m) := {p | ∃ (i : Fin (m+1)) (t : UnitTime), z i.val < p i t}
  have hN : 0 < N := Nat.mul_pos hP hk
  have hm : m+1=N := Nat.sub_add_cancel hN
  have hT : 0 < T := onScaleTime_pos hk
  have hab : a < b := by dsimp only [a,b]; linarith only [hT]
  have hEM : MeasurableSet[exteriorSigma 0 m a b] E := by
    dsimp only [E]
    rw [← hm]
    exact measurableSet_boundaryTallRectangle_exterior m k (by norm_num)
  have hDM : MeasurableSet[exteriorSigma 0 m a b] D := measurableSet_tallSupersolutionExterior k m B
  have hDom : ∀ X ∈ E, ∀ Y ∈ D, TallBridgeExteriorLE a b m X Y := by
    intro X hX Y hY
    change X ∈ boundaryTallRectangleEvent N k 4 B L at hX
    rw [← hm] at hX
    exact tallBridgeExteriorLE_of_BTR hX hY
  have hDprob : (1:ℝ≥0∞)/2 ≤ (ν : Measure Ensemble) D := by
    have hS : H ⊆ D := by
      intro Y hY
      change Y ∈ tallAirySupersolutionBand (N+1) k B at hY
      rw [← hm,show m+1+1=m+2 by omega] at hY
      exact tallSupersolutionExterior_of_band hY
    have hP₀ : (ν : Measure Ensemble) Dᶜ ≤ ENNReal.ofReal (1/2) :=
      (measure_mono (compl_subset_compl.mpr hS)).trans (hBand.trans (ENNReal.ofReal_le_ofReal hBudget))
    rw [prob_compl_eq_one_sub (exteriorSigma_le _ _ _ _ _ hDM),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at hP₀
    have hD₁ := tsub_le_iff_right.mp hP₀
    have h := tsub_le_iff_right.mpr (by simpa only [add_comm] using hD₁ :
      (1:ℝ≥0∞) ≤ (ν : Measure Ensemble) D + 1/2)
    simpa only [one_div,ENNReal.one_sub_inv_two] using h
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    have hEq : F = ⋃ i : Fin (m+1), ⋃ t : UnitTime, {p : Block m | z i.val < p i t} := by
      ext p
      simp only [F,mem_setOf_eq,mem_iUnion]
    rw [hEq]
    exact isOpen_iUnion fun i => isOpen_iUnion fun t =>
      isOpen_lt continuous_const ((continuous_eval_const t).comp (continuous_apply i))
  have hInc : ∀ ⦃p q : Block m⦄, (∀ i t, p i t ≤ q i t) → p ∈ F → q ∈ F := by
    rintro p q h ⟨i,t,hp⟩
    exact ⟨i,t,hp.trans_le (h i t)⟩
  have hRef : (ν : Measure Ensemble) (extractBlock a b 0 m ⁻¹' F) ≤ ENNReal.ofReal ε := by
    refine (measure_mono ?_ : (ν : Measure Ensemble) (extractBlock a b 0 m ⁻¹' F) ≤ _).trans hBand
    rintro Y ⟨i,t,hY⟩ hG
    have hi : i.val < N+1 := i.isLt.trans_le (hm.le.trans (Nat.le_succ _))
    have hV := (hG i.val hi _ (physicalTime_mem_onScaleInterval k t)).2
    have hBR : B ≤ 192*B^3 := (le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)).trans
      (by linarith only [one_le_pow₀ (n := 3) hB])
    have hInv : (192*B^3)⁻¹ ≤ B⁻¹ := inv_anti₀ (zero_lt_one.trans_le hB) hBR
    have hz : 147*B^3*T^2-B⁻¹*onScaleRankHeight i.val ≤ z i.val := by
      have hr : 0 ≤ onScaleRankHeight i.val := by unfold onScaleRankHeight; positivity
      have hProd := mul_le_mul_of_nonneg_right hInv hr
      have hGap : 0 ≤ 45*B^3*T^2 := by positivity
      dsimp only [z]
      linarith only [hProd,hGap]
    simp only [extractBlock,zero_add,ContinuousMap.comp_apply] at hY
    exact hY.not_ge (hV.trans hz)
  have hSub : E \ tallPathUpperLocationEvent k N (192*B^3) ⊆
      E ∩ extractBlock a b 0 m ⁻¹' F := by
    rintro X ⟨hX,hBad⟩
    change ¬ ∀ i < N, ∀ s ∈ onScaleInterval k 4, X i s ≤ z i at hBad
    push_neg at hBad
    obtain ⟨i,hi,s,hs,hZ⟩ := hBad
    let u := unitTimeOfInterval a b hab ⟨s,hs⟩
    refine ⟨hX,⟨⟨i,hi.trans_eq hm.symm⟩,u,?_⟩⟩
    have hTime : physicalTime a b u = s := by
      rw [physicalTime_apply,unitTimeOfInterval_val,div_eq_mul_inv,
        ← mul_assoc,mul_comm (b-a) (s-a),mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'),mul_one,
        add_sub_cancel]
    simpa only [extractBlock,zero_add,ContinuousMap.comp_apply,hTime] using hZ
  refine (measure_mono hSub).trans ((gibbs_restricted_increasing_le_reference
    hG hν hab m hEM hDM hDprob hDom hF hInc).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hRef _

end

end AggarwalHuang
