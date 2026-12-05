module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianStationaryScaling
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetColumnEnvelope
public import HalfSpaceKPZ.Polymer.LandscapeWholeLineRewards
public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Brownian stationary variational laws of actual unit-sheet limits -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def brownianProfileAbove (a K : ℝ) : Set C(ℝ,ℝ) :=
  {f | ∃ x : ℝ, K+a*x^2 < f x}

private theorem measurableSet_brownianProfileAbove (a K : ℝ) : MeasurableSet (brownianProfileAbove a K) := by
  apply IsOpen.measurableSet
  have h : brownianProfileAbove a K = ⋃ x : ℝ, {f : C(ℝ,ℝ) | K+a*x^2 < f x} := by
    ext f
    rw [mem_iUnion]
    rfl
  rw [h]
  exact isOpen_iUnion fun x ↦ isOpen_lt continuous_const (continuous_eval_const x)

private theorem exists_measure_brownianProfileAbove_le
    (b : ℝ) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ, (brownianPathPairLaw.map (landscapeBrownianStartPath b)) (brownianProfileAbove a K) ≤ ε := by
  let ν := brownianPathPairLaw.map (landscapeBrownianStartPath b)
  let E (k : ℕ) := brownianProfileAbove a k
  have hE : Antitone E := by
    rintro i j hij f ⟨x,hx⟩
    exact ⟨x,(add_le_add (show (i:ℝ) ≤ j by exact_mod_cast hij) (le_refl (a*x^2))).trans_lt hx⟩
  have mE (k : ℕ) := (measurableSet_brownianProfileAbove a k).nullMeasurableSet (μ := ν)
  have hZero : ν (⋂ k, E k) = 0 := by
    rw [show ν = brownianPathPairLaw.map (landscapeBrownianStartPath b) from rfl,
      Measure.map_apply (measurable_landscapeBrownianStartPath b)
        (MeasurableSet.iInter fun k : ℕ ↦ measurableSet_brownianProfileAbove a k)]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_landscapeBrownianStart_bddAbove_quadratic b ha] with p hp hP
    obtain ⟨K,hK⟩ := hp
    obtain ⟨k,hk⟩ := exists_nat_ge K
    obtain ⟨x,hx⟩ := mem_iInter.mp hP k
    exact hx.not_ge ((hK x).trans (add_le_add hk le_rfl))
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_landscapeBrownianStartPath b).aemeasurable).mpr inferInstance
  have hInf : (⨅ k, ν (E k)) < ε := by
    rw [← hE.measure_iInter mE ⟨0,measure_ne_top _ _⟩,hZero]
    exact hε
  obtain ⟨k,hk⟩ := iInf_lt_iff.mp hInf
  exact ⟨k,hk.le⟩

/-- Convergence of the Brownian-start whole-line rewards can retain a
continuous mark of the same Brownian input. -/
theorem tendstoInDistribution_landscapeBrownianWholeLineRewards_marked
    {ι : Type*} [Fintype ι] (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (b : ℝ) (y : ι → ℝ) (mark : C(ℝ,ℝ) → ℝ) (cMark : Continuous mark)
    {μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hμ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ)) :
    TendstoInDistribution (fun n p ↦ (mark p.1,
      landscapeWholeLineLogRewards (landscapeSHEInverseTemperature (T n)) y p))
      atTop (fun p ↦ (mark p.1,landscapeWholeLineMaxRewards y p))
      (fun n ↦ (brownianPathPairLaw.map (landscapeBrownianStartPath b)).prod (whiteNoiseLaw.map (Y n)))
      ((brownianPathPairLaw.map (landscapeBrownianStartPath b)).prod μ.toMeasure) := by
  classical
  let J := landscapeBrownianStartPath b
  let ν := (brownianPathPairLaw.map J).toProbabilityMeasure
  let μs (n : ℕ) := (whiteNoiseLaw.map (Y n)).toProbabilityMeasure
  let β (n : ℕ) := landscapeSHEInverseTemperature (T n)
  let a : ℝ := 1/8
  have ha : 0 < a := by unfold a; positivity
  have hβ := tendsto_landscapeSHEInverseTemperature.comp hScale
  change TendstoInDistribution (fun n p ↦ (mark p.1,landscapeWholeLineLogRewards (β n) y p)) atTop
    (fun p ↦ (mark p.1,landscapeWholeLineMaxRewards y p))
    (fun n ↦ (ν.prod (μs n)).toMeasure) (ν.prod μ).toMeasure
  apply tendstoInDistribution_landscapeWholeLineRewards_marked hβ y mark cMark ν hμ ha
  · intro ε hε
    let d := ε/2/((Fintype.card ι:ℕ):ℝ≥0∞)
    have hd : 0 < d := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by simp)
    obtain ⟨B,hB⟩ := exists_measure_brownianProfileAbove_le b ha (ENNReal.half_pos hε.ne')
    have hCol (i : ι) := eventually_measure_landscapeUnitSheetColumnAbove_le F mF hLaw T hT hScale Y mY hY (y i) hd
    choose K hK using hCol
    let K₀ := ∑ i : ι, |K i|
    have hK₀ (i : ι) : K i ≤ K₀ :=
      (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (K j)) (Finset.mem_univ i))
    refine ⟨B+K₀,?_⟩
    filter_upwards [eventually_all.mpr hK] with n hKₙ
    let E : Set (C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) := Prod.fst ⁻¹' brownianProfileAbove a B
    let Q (i : ι) : Set (C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) := Prod.snd ⁻¹' landscapeUnitSheetColumnAbove (y i) (K i)
    have hSub : {p | ∃ i x, B+K₀-a*x^2 < landscapeInitialRewardSlice (y i) p x} ⊆
        E ∪ ⋃ i, Q i := by
      rintro p ⟨i,x,hx⟩
      by_contra h
      have h₁ : p.1 x ≤ B+a*x^2 := le_of_not_gt fun hp ↦ h (Or.inl ⟨x,hp⟩)
      have h₂ : p.2 (x,y i)+x^2/4 ≤ K i :=
        le_of_not_gt fun hp ↦ h (Or.inr (mem_iUnion.mpr ⟨i,x,hp⟩))
      rw [landscapeInitialRewardSlice_apply] at hx
      unfold a at *
      linarith only [hx,h₁,h₂,hK₀ i]
    have hE : (ν.prod (μs n)).toMeasure E ≤ ε/2 := by
      change (ν.toMeasure.prod (μs n).toMeasure) (Prod.fst ⁻¹' _) ≤ _
      rw [← Measure.map_apply measurable_fst (measurableSet_brownianProfileAbove a B),Measure.map_fst_prod]
      simp only [measure_univ,one_smul]
      change (brownianPathPairLaw.map J) (brownianProfileAbove a B) ≤ ε/2
      exact hB
    have hQ (i : ι) : (ν.prod (μs n)).toMeasure (Q i) ≤ d := by
      change (ν.toMeasure.prod (μs n).toMeasure) (Prod.snd ⁻¹' _) ≤ _
      rw [← Measure.map_apply measurable_snd (isOpen_landscapeUnitSheetColumnAbove (y i) (K i)).measurableSet,
        Measure.map_snd_prod]
      simp only [measure_univ,one_smul]
      change (whiteNoiseLaw.map (Y n)) (landscapeUnitSheetColumnAbove (y i) (K i)) ≤ d
      exact hKₙ i
    refine ((measure_mono hSub).trans (measure_union_le _ _)).trans
      ((add_le_add hE ((measure_iUnion_le _).trans (tsum_le_tsum hQ))).trans ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    by_cases hI : Fintype.card ι = 0
    · simp [hI,ENNReal.half_le_self]
    · rw [show d * (↑(Fintype.card ι):ℝ≥0∞) = ε/2 from
        ENNReal.div_mul_cancel (by exact_mod_cast hI) (by simp),ENNReal.add_halves]
  · have hB : ∀ᵐ p ∂ν.toMeasure, ∃ K : ℝ, ∀ x, p x ≤ K+a*x^2 := by
      let H : Set C(ℝ,ℝ) := {p | ∃ K : ℝ, ∀ x, p x ≤ K+a*x^2}
      have hAll : MeasurableSet H := by
        have he : H =
            ⋃ k : ℕ, (brownianProfileAbove a k)ᶜ := by
          ext p
          simp only [mem_iUnion,mem_compl_iff,mem_ofPred_eq,H,brownianProfileAbove,not_exists,not_lt]
          refine ⟨fun ⟨K,hK⟩ ↦ ?_,fun ⟨k,hk⟩ ↦ ⟨k,hk⟩⟩
          obtain ⟨k,hk⟩ := exists_nat_ge K
          exact ⟨k,fun x ↦ (hK x).trans (add_le_add hk le_rfl)⟩
        rw [he]
        exact MeasurableSet.iUnion fun k ↦ (measurableSet_brownianProfileAbove a k).compl
      change ∀ᵐ p ∂brownianPathPairLaw.map J, p ∈ H
      rw [ae_map_iff (p := fun p : C(ℝ,ℝ) ↦ p ∈ H)
        (measurable_landscapeBrownianStartPath b).aemeasurable hAll]
      exact ae_landscapeBrownianStart_bddAbove_quadratic b ha
    have hCol (i : ι) := ae_landscapeUnitSheetColumn_quadratic_of_tendsto
      F mF hLaw T hT hScale Y mY hY μ hμ (y i)
    have hF : ∀ᵐ p ∂(ν.prod μ).toMeasure, ∃ K : ℝ, ∀ x, p.1 x ≤ K+a*x^2 :=
      (Measure.quasiMeasurePreserving_fst (μ := ν.toMeasure) (ν := μ.toMeasure)).ae hB
    have hS : ∀ᵐ p ∂(ν.prod μ).toMeasure, ∀ i, ∃ K : ℝ, ∀ x, p.2 (x,y i) ≤ K-x^2/4 :=
      (Measure.quasiMeasurePreserving_snd (μ := ν.toMeasure) (ν := μ.toMeasure)).ae (ae_all_iff.mpr hCol)
    filter_upwards [hF,hS] with p hp hq i
    obtain ⟨B,hB⟩ := hp
    obtain ⟨K,hK⟩ := hq i
    refine ⟨B+K,fun x ↦ ?_⟩
    rw [landscapeInitialRewardSlice_apply]
    unfold a at *
    linarith only [hB x,hK x]

/-- Every actual unit-sheet cluster preserves the drifted variance-two
Brownian law under whole-line maximum evolution followed by centering at zero. -/
theorem map_landscapeBrownianWholeLineMaxRewards_centered_eq
    {ι : Type*} [Fintype ι] (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (b : ℝ) (y : ι → ℝ) {μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    (hμ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ)) :
    ((brownianPathPairLaw.map (landscapeBrownianStartPath b)).prod μ.toMeasure).map
      (fun p i ↦ landscapeWholeLineMaxRewards y p i -
        landscapeWholeLineMaxRewards (fun _ : Unit ↦ 0) p ()) =
      brownianPathPairLaw.map (fun p i ↦ landscapeBrownianStart b p (y i)) := by
  let I := Unit ⊕ ι
  let w : I → ℝ := Sum.elim (fun _ ↦ 0) y
  let A (v : I → ℝ) (i : ι) := v (.inr i)-v (.inl ())
  let J := landscapeBrownianStartPath b
  let ρ (n : ℕ) := (brownianPathPairLaw.map J).prod (whiteNoiseLaw.map (Y n))
  let ρ₀ := (brownianPathPairLaw.map J).prod μ.toMeasure
  let β (n : ℕ) := landscapeSHEInverseTemperature (T n)
  let R (p : BrownianPathPair) (i : ι) := landscapeBrownianStart b p (y i)
  have cA : Continuous A := continuous_pi fun i ↦
    (continuous_apply (Sum.inr i : I)).sub (continuous_apply (Sum.inl () : I))
  have mR : Measurable R := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (y i)).comp (measurable_landscapeBrownianStartPath b)
  let ν := (brownianPathPairLaw.map R).toProbabilityMeasure
  have hLim := (tendstoInDistribution_landscapeBrownianWholeLineRewards_marked F mF
    (fullSHEAiryCrossoverLaw F) T hT hScale Y mY hY b w (fun _ ↦ 0) continuous_const hμ).continuous_comp
      (cA.comp continuous_snd)
  have hSame (n : ℕ) : (ρ n).map (A ∘ landscapeWholeLineLogRewards (β n) w) = ν.toMeasure := by
    let E : BrownianPathPair × (NoiseTests → ℝ) → C(ℝ,ℝ) × C(ℝ × ℝ,ℝ) := Prod.map J (Y n)
    have mE : Measurable E := (measurable_landscapeBrownianStartPath b).prodMap (mY n)
    have hE : (brownianPathPairLaw.prod whiteNoiseLaw).map E = ρ n :=
      (Measure.map_prod_map _ _ (measurable_landscapeBrownianStartPath b) (mY n)).symm
    rw [← hE,Measure.map_map (cA.measurable.comp (measurable_landscapeWholeLineLogRewards _ _)) mE]
    have he : (A ∘ landscapeWholeLineLogRewards (β n) w) ∘ E =ᵐ[brownianPathPairLaw.prod whiteNoiseLaw]
        fun p i ↦ landscapeBrownianStartHeight F (hT n) b (y i) p -
          landscapeBrownianStartHeight F (hT n) b 0 p := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hY n)] with p hp
      have hApply (x z : ℝ) : (E p).2 (x,z) =
          landscapeSHEHeight F (hT n) ⟨((x,0),(z,1)),mem_univ _,mem_univ _,zero_lt_one⟩ p.2 := hp (x,z)
      funext i
      simp only [A,β,w,E,Function.comp_apply,landscapeWholeLineLogRewards,Sum.elim_inl,Sum.elim_inr,
        landscapeInitialRewardSlice_apply,landscapeBrownianStartHeight,hApply]
      rfl
    rw [Measure.map_congr he]
    exact map_landscapeBrownianStartHeight_centered F mF (hT n) b y
  have hConst : Tendsto
      (fun n ↦ ((ρ n).map (A ∘ landscapeWholeLineLogRewards (β n) w)).toProbabilityMeasure)
        atTop (𝓝 ν) :=
    tendsto_const_nhds.congr fun n ↦ ProbabilityMeasure.toMeasure_injective (hSame n).symm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hLim.tendsto hConst)

end HalfSpaceKPZ.Polymer
