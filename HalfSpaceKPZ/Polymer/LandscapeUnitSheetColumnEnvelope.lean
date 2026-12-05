module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetTightness
public import HalfSpaceKPZ.Polymer.LandscapeParabolicTails
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Uniform whole-column Gaussian envelopes for actual unit sheets -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Failure of the quadratic upper envelope on a whole source column. -/
@[expose] def landscapeUnitSheetColumnAbove (y K : ℝ) : Set C(ℝ × ℝ,ℝ) :=
  {L | ∃ x : ℝ, K < L (x,y)+x^2/4}

theorem isOpen_landscapeUnitSheetColumnAbove (y K : ℝ) :
    IsOpen (landscapeUnitSheetColumnAbove y K) := by
  have h : landscapeUnitSheetColumnAbove y K =
      ⋃ x : ℝ, {L : C(ℝ × ℝ,ℝ) | K < L (x,y)+x^2/4} := by
    ext L
    rw [mem_iUnion]
    rfl
  rw [h]
  exact isOpen_iUnion fun x ↦ isOpen_lt continuous_const ((continuous_eval_const (x,y)).add continuous_const)

/-- The unit-sheet kernel has a quadratic upper envelope in the source
coordinate, uniformly in probability as duration diverges. -/
theorem eventually_measure_landscapeUnitSheetColumnAbove_le
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (y : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ n in atTop,
      (whiteNoiseLaw.map (Y n)) (landscapeUnitSheetColumnAbove y K) ≤ ε := by
  let a : Fin 4 → ℝ := ![0,0,y,1]
  let w : Fin 4 → ℝ := ![1,0,0,0]
  have hw (i : Fin 4) : 0 ≤ w i ∧ w i ≤ 1 := by fin_cases i <;> norm_num [w]
  have hsep : a 1+w 1 < a 3 := by norm_num [a,w]
  obtain ⟨B,hB,C,hC,hTail⟩ := exists_landscapeParabolicSHEHeight_box_exp_tail_of_crossoverLaw
    F mF hLaw a w hw hsep
  have hLarge : ∀ᶠ n in atTop, 1 ≤ T n ∧ 4 ≤ (T n*(a 3-(a 1+w 1))/2)^(1/3:ℝ) :=
    eventually_landscapeScale_large hScale (sub_pos.mpr hsep)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hTail
  have hSmall : Tendsto (fun M : ℕ ↦ 4*C*(1/2:ℝ≥0∞)^M) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1/2:ℝ≥0∞) < 1 by norm_num)
    have hc : 4*C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hC
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hc)
  obtain ⟨M,hmM,hM⟩ := ((eventually_ge_atTop m).and (hSmall.eventually_le_const hε)).exists
  let K := B*((M:ℝ)+1)+B+B^2+y^2
  refine ⟨K,?_⟩
  filter_upwards [hLarge] with n hn
  let j (u : ℕ ⊕ ℕ) : ℝ := Sum.elim (fun m : ℕ ↦ m) (fun m : ℕ ↦ -((m:ℝ)+1)) u
  let depth (u : ℕ ⊕ ℕ) : ℕ := Sum.elim id id u
  let E (u : ℕ ⊕ ℕ) : Set C(ℝ × ℝ,ℝ) :=
    {L | ∃ s ∈ Icc (j u) (j u+1), B*((M:ℝ)+depth u+1) < |L (s,y)+(y-s)^2|}
  have mE (u : ℕ ⊕ ℕ) : MeasurableSet (E u) := by
    apply IsOpen.measurableSet
    have hEq : E u = ⋃ s : Icc (j u) (j u+1),
      {L : C(ℝ × ℝ,ℝ) | B*((M:ℝ)+depth u+1) < |L (s.val,y)+(y-s.val)^2|} := by
      ext L
      rw [mem_iUnion]
      exact ⟨fun ⟨s,hs,h⟩ ↦ ⟨⟨s,hs⟩,h⟩,fun ⟨s,h⟩ ↦ ⟨s.val,s.property,h⟩⟩
    rw [hEq]
    exact isOpen_iUnion fun s ↦ isOpen_lt continuous_const
      ((continuous_eval_const (s.val,y)).add continuous_const).abs
  have hE (u : ℕ ⊕ ℕ) : (whiteNoiseLaw.map (Y n)) (E u) ≤ C*(1/2:ℝ≥0∞)^(M+depth u) := by
    obtain ⟨η,hη,hEE⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear F (hT n)
      (-(j u)) (j u)
    rw [Measure.map_apply (mY n) (mE u),← hη.measure_preimage ((mE u).preimage (mY n)).nullMeasurableSet]
    let P := landscapeEndpointBox a w hw hsep
    have hSub : ∀ᵐ ω ∂whiteNoiseLaw,
      ω ∈ η ⁻¹' Y n ⁻¹' E u → ∃ q : UnitCube (Fin 4),
        B*(((M+depth u:ℕ):ℝ)+1) < |landscapeParabolicSHEHeight F (hT n) (P q) ω| := by
      filter_upwards [hEE,hη.quasiMeasurePreserving.ae (hY n)] with ω hEEω hYω h
      obtain ⟨s,hs,hL⟩ := h
      let q : UnitCube (Fin 4) := ![⟨s-j u,by constructor <;> linarith [hs.1,hs.2]⟩,0,0,0]
      refine ⟨q,?_⟩
      have hPt : spatialAffineSHEEndpoint 1 (-(j u)) (j u) (P q) =
          (⟨((s,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩ : SHEEndpointDomain univ) := by
        apply Subtype.ext
        simp [P,landscapeEndpointBox,spatialAffineSHEEndpoint,spatialAffineOnTime,a,w,q]
      rw [← hEEω (P q),hPt,landscapeParabolicSHEHeight,← hYω (s,y)]
      simpa only [landscapeParabolicCost,Nat.cast_add,sub_zero,div_one] using hL
    exact (measure_mono_ae (t := {ω | ∃ q : UnitCube (Fin 4),
      B*(((M+depth u:ℕ):ℝ)+1) < |landscapeParabolicSHEHeight F (hT n) (P q) ω|}) hSub).trans
      (hm _ (hmM.trans (Nat.le_add_right _ _)) (hT n) hn.1 hn.2)
  have hCover : landscapeUnitSheetColumnAbove y K ⊆ ⋃ u : ℕ ⊕ ℕ, E u := by
    rintro L ⟨s,hs⟩
    let k := ⌊|s|⌋₊
    let u : ℕ ⊕ ℕ := if 0 ≤ s then .inl k else .inr k
    have hk₁ : (k:ℝ) ≤ |s| := Nat.floor_le (abs_nonneg _)
    have hk₂ : |s| < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk : depth u = k := by by_cases hp : 0 ≤ s <;> simp [depth,u,hp]
    have hsCell : s ∈ Icc (j u) (j u+1) := by
      by_cases hp : 0 ≤ s
      · rw [abs_of_nonneg hp] at hk₁ hk₂
        simpa [j,u,hp] using And.intro hk₁ hk₂.le
      · rw [abs_of_neg (lt_of_not_ge hp)] at hk₁ hk₂
        simp only [j,u,hp,ite_false,Sum.elim_inr,mem_Icc]
        constructor <;> linarith
    refine mem_iUnion.mpr ⟨u,s,hsCell,?_⟩
    rw [hk]
    apply lt_of_lt_of_le _ (le_abs_self _)
    have hPoly : B*|s|+s^2/4 ≤ B+B^2+y^2+(y-s)^2 := by
      have hS := sq_abs s
      nlinarith only [sq_nonneg (|s|/2-B),sq_nonneg (y-s/2),hS,hB.le]
    have hK : B*((M:ℝ)+(k:ℝ)+1) ≤ K+(y-s)^2-s^2/4 := by
      unfold K
      linarith only [hPoly,mul_le_mul_of_nonneg_left hk₁ hB.le]
    exact hK.trans_lt (by linarith only [hs])
  let L := ⋃ k : ℕ, E (.inl k)
  let R := ⋃ k : ℕ, E (.inr k)
  have hLR : (⋃ u : ℕ ⊕ ℕ, E u) = L ∪ R := by
    ext f
    simp only [mem_iUnion,mem_union,L,R]
    constructor
    · rintro ⟨u,hu⟩
      cases u with
      | inl k => exact Or.inl ⟨k,hu⟩
      | inr k => exact Or.inr ⟨k,hu⟩
    · rintro (⟨k,hk⟩ | ⟨k,hk⟩)
      · exact ⟨.inl k,hk⟩
      · exact ⟨.inr k,hk⟩
  rw [hLR] at hCover
  have hG : ∑' i : ℕ, C*(1/2:ℝ≥0∞)^(M+i) = 2*C*(1/2:ℝ≥0∞)^M := by
    simp only [pow_add,← mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    norm_num
    ac_rfl
  have hL : (whiteNoiseLaw.map (Y n)) L ≤ 2*C*(1/2:ℝ≥0∞)^M :=
    (measure_iUnion_le _).trans ((tsum_le_tsum fun k ↦ hE (.inl k)).trans_eq hG)
  have hR : (whiteNoiseLaw.map (Y n)) R ≤ 2*C*(1/2:ℝ≥0∞)^M :=
    (measure_iUnion_le _).trans ((tsum_le_tsum fun k ↦ hE (.inr k)).trans_eq hG)
  refine ((measure_mono hCover).trans (measure_union_le _ _)).trans ((add_le_add hL hR).trans ?_)
  have hFour : 2*C*(1/2:ℝ≥0∞)^M+2*C*(1/2:ℝ≥0∞)^M = 4*C*(1/2:ℝ≥0∞)^M := by ring
  exact hFour.trans_le hM

private theorem ae_bddColumn_of_measure_landscapeUnitSheetColumnAbove
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (y : ℝ)
    (hU : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ,
      μ.toMeasure (landscapeUnitSheetColumnAbove y K) ≤ ε) :
    ∀ᵐ f ∂μ.toMeasure, ∃ K : ℝ, ∀ x, f (x,y) ≤ K-x^2/4 := by
  let A := {f : C(ℝ × ℝ,ℝ) | ¬ ∃ K : ℝ, ∀ x, f (x,y) ≤ K-x^2/4}
  have hSmall (d : ℝ≥0∞) (hd : 0 < d) : μ.toMeasure A ≤ d := by
    obtain ⟨K,hK⟩ := hU d hd
    refine (measure_mono (t := landscapeUnitSheetColumnAbove y K) ?_).trans hK
    intro f hf
    by_contra hn
    apply hf
    refine ⟨K,fun x ↦ ?_⟩
    have h : f (x,y)+x^2/4 ≤ K := le_of_not_gt (fun hx ↦ hn ⟨x,hx⟩)
    linarith only [h]
  have hZ : μ.toMeasure A = 0 := by
    apply le_antisymm _ bot_le
    apply le_of_forall_pos_le_add
    intro d hd
    simpa only [bot_eq_zero,zero_add] using hSmall d hd
  rw [ae_iff]
  exact hZ

/-- Each fixed source column of a compact-open cluster retains an almost-sure
quadratic upper bound. -/
theorem ae_landscapeUnitSheetColumn_quadratic_of_tendsto
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hμ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 μ)) (y : ℝ) :
    ∀ᵐ f ∂μ.toMeasure, ∃ K : ℝ, ∀ x, f (x,y) ≤ K-x^2/4 := by
  apply ae_bddColumn_of_measure_landscapeUnitSheetColumnAbove
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_measure_landscapeUnitSheetColumnAbove_le F mF hLaw T hT hScale Y mY hY y hε
  refine ⟨K,?_⟩
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (isOpen_landscapeUnitSheetColumnAbove y K)).trans (liminf_le_of_frequently_le' hK.frequently)

end HalfSpaceKPZ.Polymer
