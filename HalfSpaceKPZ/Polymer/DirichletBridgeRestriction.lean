module

public import HalfSpaceKPZ.Polymer.QuenchedBrownianBridge
public import HalfSpaceKPZ.Polymer.PolymerOrder
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Dirichlet restriction of the quenched polymer bridge -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- A half-line SHE kernel restricted to strictly positive positions and extended by zero. -/
@[expose] def killedSpaceTimeKernel
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T}
    (D : ContinuousSHEVersion H (Ici 0))
    (ω : NoiseTests → ℝ) (a b : SpaceTime) : ℝ≥0∞ :=
  if h : 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 then
    ENNReal.ofReal (D.kernel ⟨(a,b),h.1.le,h.2.1.le,h.2.2⟩ ω)
  else 0

theorem measurable_killedSpaceTimeKernel
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T}
    (D : ContinuousSHEVersion H (Ici 0))
    (hD : Measurable (Function.uncurry D.kernel)) :
    Measurable (fun q : (NoiseTests → ℝ) × (SpaceTime × SpaceTime) ↦
      killedSpaceTimeKernel D q.1 q.2.1 q.2.2) := by
  let S := {q : (NoiseTests → ℝ) × (SpaceTime × SpaceTime) |
    0 < q.2.1.1 ∧ 0 < q.2.2.1 ∧ q.2.1.2 < q.2.2.2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd.fst.fst).inter
    ((measurableSet_lt measurable_const measurable_snd.snd.fst).inter
      (measurableSet_lt measurable_snd.fst.snd measurable_snd.snd.snd))
  let e (q : S) : SHEEndpointDomain (Ici (0:ℝ)) :=
    ⟨q.val.2, q.property.1.le, q.property.2.1.le, q.property.2.2⟩
  have he : Measurable e := (measurable_snd.comp measurable_subtypeVal).subtype_mk
  exact Measurable.dite ((hD.comp (he.prodMk (measurable_fst.comp measurable_subtypeVal))).ennreal_ofReal)
    measurable_const hS

theorem killedSpaceTimeKernel_ne_top
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T}
    (D : ContinuousSHEVersion H (Ici 0))
    (ω : NoiseTests → ℝ) (a b : SpaceTime) : killedSpaceTimeKernel D ω a b ≠ ⊤ := by
  unfold killedSpaceTimeKernel
  split <;> simp

private theorem ae_killedSpaceTimeKernel_composes_of
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T}
    (D : ContinuousSHEVersion H (Ici 0))
    (hcomp : ∀ᵐ ω ∂whiteNoiseLaw, ∀ (a b : SpaceTime) (r : ℝ) (ha : 0 < a.1) (hb : 0 < b.1)
      (har : a.2 < r) (hrb : r < b.2),
      (∫ w : ℝ, if hw : 0 < w then
        D.kernel ⟨(a,(w,r)),ha.le,hw.le,har⟩ ω * D.kernel ⟨((w,r),b),hw.le,hb.le,hrb⟩ ω
        else 0) = D.kernel ⟨(a,b),ha.le,hb.le,har.trans hrb⟩ ω)
    (hpos : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e : SHEEndpointDomain (Ici 0),
      0 < e.val.1.1 → 0 < e.val.2.1 → 0 < D.kernel e ω) :
    ∀ᵐ ω ∂whiteNoiseLaw, ComposesInSpace (killedSpaceTimeKernel D ω) ∧
      ∀ (a b : SpaceTime), 0 < a.1 → 0 < b.1 → a.2 < b.2 → killedSpaceTimeKernel D ω a b ≠ 0 := by
  filter_upwards [hcomp,hpos] with ω hC hP
  refine ⟨?_,?_⟩
  · intro a b r har hrb
    by_cases ha : 0 < a.1
    · by_cases hb : 0 < b.1
      · let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha.le,hb.le,har.trans hrb⟩
        let f (w : ℝ) := if hw : 0 < w then
          D.kernel ⟨(a,(w,r)),ha.le,hw.le,har⟩ ω * D.kernel ⟨((w,r),b),hw.le,hb.le,hrb⟩ ω
          else 0
        have hEq : (∫ w, f w) = D.kernel e ω := hC a b r ha hb har hrb
        have hi : Integrable f := by
          by_contra h
          rw [integral_undef h] at hEq
          exact (hP e ha hb).ne' hEq.symm
        have h₀ (w : ℝ) : 0 ≤ f w := by
          by_cases hw : 0 < w
          · simp only [f, dite_eq_left hw]
            exact mul_nonneg (hP _ ha hw).le (hP _ hw hb).le
          · simp [f, hw]
        have he : killedSpaceTimeKernel D ω a b = ENNReal.ofReal (D.kernel e ω) := by
          rw [killedSpaceTimeKernel, dite_eq_left (show 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 from
            ⟨ha,hb,har.trans hrb⟩)]
        rw [he, ← hEq, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)]
        apply lintegral_congr
        intro w
        by_cases hw : 0 < w
        · simp only [f, killedSpaceTimeKernel, dite_eq_left hw, dite_eq_left (show 0 < a.1 ∧ 0 < w ∧ a.2 < r from ⟨ha,hw,har⟩),
            dite_eq_left (show 0 < w ∧ 0 < b.1 ∧ r < b.2 from ⟨hw,hb,hrb⟩)]
          exact (ENNReal.ofReal_mul (hP _ ha hw).le).symm
        · simp [f, killedSpaceTimeKernel, ha, hb, hw]
      · simp [killedSpaceTimeKernel, hb, and_false]
    · simp [killedSpaceTimeKernel, ha]
  · intro a b ha hb hab
    rw [killedSpaceTimeKernel, dite_eq_left (show 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 from ⟨ha,hb,hab⟩)]
    exact (ENNReal.ofReal_pos.mpr (hP _ ha hb)).ne'

/-- The common-noise Dirichlet kernel composes on the full line after its zero extension. -/
theorem ae_killedSpaceTimeKernel_composes
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ComposesInSpace (killedSpaceTimeKernel D ω) ∧
      ∀ (a b : SpaceTime), 0 < a.1 → 0 < b.1 → a.2 < b.2 → killedSpaceTimeKernel D ω a b ≠ 0 :=
  ae_killedSpaceTimeKernel_composes_of D D.ae_compose_dirichlet_interior D.ae_pos_dirichlet

/-- Robin composition after extension by zero outside the positive half-line. -/
theorem ae_robinSpaceTimeKernel_composes (α : ℝ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ComposesInSpace (killedSpaceTimeKernel R ω) ∧
      ∀ (a b : SpaceTime), 0 < a.1 → 0 < b.1 → a.2 < b.2 → killedSpaceTimeKernel R ω a b ≠ 0 :=
  ae_killedSpaceTimeKernel_composes_of R (R.ae_compose_robin_interior α)
    ((ContinuousSHEVersion.ae_pos_robin α R).mono fun _ h e _ _ ↦ h e)

private theorem bridgeChain_mono {K L : SpaceTime → SpaceTime → ℝ≥0∞}
    (hKL : ∀ a b, K a b ≤ L a b) (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime) :
    bridgeChain K n a b z ≤ bridgeChain L n a b z := by
  induction n generalizing a with
  | zero => exact hKL a b
  | succ n ih =>
    rw [bridgeChain, bridgeChain]
    exact mul_le_mul' (hKL a (z 0)) (ih (z 0) (z ∘ Fin.succ))

private theorem killedBridgeChain_eq_zero_of_fail
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) (ω : NoiseTests → ℝ)
    (n : ℕ) (a b : SpaceTime) (z : Fin n → SpaceTime) (h : ∃ i, (z i).1 ≤ 0) :
    bridgeChain (killedSpaceTimeKernel D ω) n a b z = 0 := by
  induction n generalizing a with
  | zero => obtain ⟨i,_⟩ := h; exact i.elim0
  | succ n ih =>
    obtain ⟨i,hi⟩ := h
    induction i using Fin.cases with
    | zero => simp [bridgeChain, killedSpaceTimeKernel, not_lt.mpr hi, and_false]
    | succ i =>
      rw [bridgeChain, ih (z 0) (z ∘ Fin.succ) ⟨i,hi⟩, mul_zero]

private theorem mul_inhomogeneousBridgeSkeletonLaw_eq
    {K : SpaceTime → SpaceTime → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) (h0 : K a b ≠ 0) (hTop : K a b ≠ ⊤)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    K a b * inhomogeneousBridgeSkeletonLaw K a b τ A =
      ∫⁻ z in A, bridgeChain K n a b (fun i ↦ (z i,τ i)) := by
  rw [inhomogeneousBridgeSkeletonLaw, withDensity_apply _ hA,
    ← lintegral_const_mul _ (measurable_inhomogeneousBridgeDensity_section hK a b τ)]
  exact lintegral_congr fun z ↦ by
    rw [inhomogeneousBridgeDensity, mul_comm, ENNReal.div_mul_cancel h0 hTop]

/-- Each finite nonnegative-coordinate restriction of the quenched bridge
has unnormalized mass at least the Dirichlet endpoint kernel. -/
theorem ae_killedSpaceTimeKernel_le_bridgeCylinder
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hD : Measurable (Function.uncurry D.kernel))
    (hF : Measurable (Function.uncurry F.kernel)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ {n : ℕ} (a b : SpaceTime), 0 < a.1 → 0 < b.1 → a.2 < b.2 →
      ∀ (τ : Fin n → ℝ), StrictMono τ → (∀ i, τ i ∈ Ioo a.2 b.2) →
      killedSpaceTimeKernel D ω a b ≤ quenchedSpaceTimeKernel F ω a b *
        quenchedBridgeSkeletonLaw F ω a b τ {z | ∀ i, 0 ≤ z i} := by
  obtain ⟨R⟩ := nonempty_continuousSHEVersion_robin 0
  filter_upwards [ae_killedSpaceTimeKernel_composes D, ae_quenchedSpaceTimeKernel_composes F,
    Polymer.ae_continuousSHEVersion_order (show (0:ℝ) ≤ 0 from le_rfl) D F R R]
    with ω hDi hFu hO n a b ha hb hab τ hτ hbetween
  let A : Set (Fin n → ℝ) := {z | ∀ i, 0 ≤ z i}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {z : Fin n → ℝ | 0 ≤ z i} by ext z; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  let K := killedSpaceTimeKernel D ω
  let L := quenchedSpaceTimeKernel F ω
  have hKm : Measurable (Function.uncurry K) :=
    (measurable_killedSpaceTimeKernel D hD).comp (measurable_const.prodMk measurable_id)
  have hLm : Measurable (Function.uncurry L) :=
    (measurable_quenchedSpaceTimeKernel F hF).comp (measurable_const.prodMk measurable_id)
  have hKL (a b : SpaceTime) : K a b ≤ L a b := by
    classical
    by_cases h : 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2
    · let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),h.1.le,h.2.1.le,h.2.2⟩
      simp only [K, L, killedSpaceTimeKernel, quenchedSpaceTimeKernel, dite_eq_left h,
        dite_eq_left h.2.2]
      simpa [Polymer.fullSHEEndpointOfHalfLine,e] using ENNReal.ofReal_le_ofReal (hO e).2.1
    · simp [K, killedSpaceTimeKernel, h]
  have h0 : K a b ≠ 0 := hDi.2 a b ha hb hab
  have hTop : K a b ≠ ⊤ := killedSpaceTimeKernel_ne_top D ω a b
  let _ := isProbabilityMeasure_inhomogeneousBridgeSkeletonLaw hDi.1 hKm a b τ hτ hbetween h0 hTop
  change K a b ≤ L a b * inhomogeneousBridgeSkeletonLaw L a b τ A
  rw [mul_inhomogeneousBridgeSkeletonLaw_eq hLm a b τ (hFu.2 a b hab)
    (quenchedSpaceTimeKernel_ne_top F ω a b) A hA]
  calc
    K a b = K a b * inhomogeneousBridgeSkeletonLaw K a b τ univ := by rw [measure_univ, mul_one]
    _ = ∫⁻ z : Fin n → ℝ, bridgeChain K n a b (fun i ↦ (z i,τ i)) := by
      rw [mul_inhomogeneousBridgeSkeletonLaw_eq hKm a b τ h0 hTop univ MeasurableSet.univ,
        Measure.restrict_univ]
    _ = ∫⁻ z in A, bridgeChain K n a b (fun i ↦ (z i,τ i)) := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        change ¬ (∀ i, 0 ≤ z i) at hz
        push Not at hz
        obtain ⟨i,hi⟩ := hz
        exact killedBridgeChain_eq_zero_of_fail D ω n a b _ ⟨i,hi.le⟩
    _ ≤ _ := lintegral_mono fun z ↦ bridgeChain_mono hKL n a b (fun i ↦ (z i,τ i))

/-- The event that a continuous path stays at or above a given level. -/
@[expose] def bridgeAboveLevel (a b : SpaceTime) (c : ℝ) : Set C(Icc a.2 b.2, ℝ) :=
  {f | ∀ t, c ≤ f t}

private theorem bridgeAboveLevel_dense {a b : SpaceTime} {c : ℝ}
    {u : ℕ → Icc a.2 b.2} (hu : DenseRange u) :
    bridgeAboveLevel a b c = ⋂ i, {f : C(Icc a.2 b.2, ℝ) | c ≤ f (u i)} := by
  ext f
  simp only [bridgeAboveLevel, mem_ofPred_eq, mem_iInter]
  refine ⟨fun h i ↦ h _, fun h t ↦ ?_⟩
  have hc : IsClosed {t : Icc a.2 b.2 | c ≤ f t} := isClosed_le continuous_const f.continuous
  have hh : closure (range u) ⊆ {t : Icc a.2 b.2 | c ≤ f t} :=
    closure_minimal (range_subset_iff.mpr h) hc
  exact hh (hu t)

theorem measurableSet_bridgeAboveLevel (a b : SpaceTime) (c : ℝ) :
    MeasurableSet (bridgeAboveLevel a b c) := by
  by_cases h : Nonempty (Icc a.2 b.2)
  · let _ := h
    rw [bridgeAboveLevel_dense (TopologicalSpace.denseRange_denseSeq (Icc a.2 b.2))]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  · have he : bridgeAboveLevel a b c = univ := by
      ext f
      simp only [bridgeAboveLevel, mem_ofPred_eq, mem_univ, iff_true]
      exact fun t ↦ (h ⟨t⟩).elim
    rw [he]
    exact MeasurableSet.univ

/-- Taking a countable dense time grid in the cylinder comparison gives the
upper bound by the unnormalized quenched mass of nonnegative paths. -/
theorem ae_killedSpaceTimeKernel_le_quenchedBridgeAboveZero
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hD : Measurable (Function.uncurry D.kernel))
    (hF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ)) :
    ∀ᵐ ω ∂whiteNoiseLaw, killedSpaceTimeKernel D ω a b ≤
      quenchedSpaceTimeKernel F ω a b * P ω (bridgeAboveLevel a b 0) := by
  classical
  let I := Ioo a.2 b.2
  let _ : Nonempty I := ⟨⟨(a.2+b.2)/2, by constructor <;> linarith⟩⟩
  let v := TopologicalSpace.denseSeq I
  let u : ℕ → Icc a.2 b.2 := bridgeInteriorTime ∘ v
  have hu : DenseRange u := (denseRange_bridgeInteriorTime hab).comp
    (TopologicalSpace.denseRange_denseSeq I) (continuous_subtypeVal.subtype_mk _)
  let J (n : ℕ) := (Finset.range n).image v
  let τ (n : ℕ) (i : Fin (J n).card) : I := ((J n).orderIsoOfFin rfl i).val
  have hτ (n : ℕ) : StrictMono (τ n) := ((J n).orderIsoOfFin rfl).strictMono
  let A (n : ℕ) : Set C(Icc a.2 b.2, ℝ) := ⋂ i, {f | 0 ≤ f (bridgeInteriorTime (τ n i))}
  have hA (n : ℕ) : MeasurableSet (A n) := MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  have hchar (n : ℕ) (f : C(Icc a.2 b.2, ℝ)) :
      f ∈ A n ↔ ∀ j < n, 0 ≤ f (u j) := by
    simp only [A, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h j hj
      have hj' : v j ∈ J n := Finset.mem_image_of_mem v (Finset.mem_range.mpr hj)
      obtain ⟨i,hi⟩ := ((J n).orderIsoOfFin rfl).surjective ⟨v j,hj'⟩
      have he : bridgeInteriorTime (τ n i) = u j :=
        congrArg (fun w : J n ↦ bridgeInteriorTime w.val) hi
      rw [← he]
      exact h i
    · intro h i
      have hi : τ n i ∈ J n := ((J n).orderIsoOfFin rfl i).property
      obtain ⟨j,hj,hEq⟩ := Finset.mem_image.mp hi
      have h' := h j (Finset.mem_range.mp hj)
      simpa only [u, Function.comp_apply, hEq] using h'
  have hAnti : Antitone A := fun _ _ h f hf ↦
    (hchar _ f).mpr fun j hj ↦ (hchar _ f).mp hf j (hj.trans_le h)
  have hInter : bridgeAboveLevel a b 0 = ⋂ n, A n := by
    rw [bridgeAboveLevel_dense hu]
    ext f
    simp_rw [mem_iInter, hchar, mem_ofPred_eq]
    exact ⟨fun h _ j _ ↦ h j, fun h j ↦ h (j+1) j (Nat.lt_succ_self j)⟩
  filter_upwards [ae_killedSpaceTimeKernel_le_bridgeCylinder D F hD hF,
    ae_quenchedSpaceTimeKernel_composes F, ae_all_iff.mpr fun n ↦ hP (τ n) (hτ n)]
    with ω hDle hFpos hPω
  have hfin : ∃ n, P ω (A n) ≠ ⊤ := ⟨0, measure_ne_top _ _⟩
  rw [hInter, hAnti.measure_iInter (fun n ↦ (hA n).nullMeasurableSet) hfin,
    ENNReal.mul_iInf_of_ne (hFpos.2 a b hab) (quenchedSpaceTimeKernel_ne_top F ω a b)]
  apply le_iInf
  intro n
  let r (f : C(Icc a.2 b.2, ℝ)) (i : Fin (J n).card) := f (bridgeInteriorTime (τ n i))
  have hr : Measurable r := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  let S : Set (Fin (J n).card → ℝ) := {z | ∀ i, 0 ≤ z i}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {z : Fin (J n).card → ℝ | 0 ≤ z i} by ext z; simp [S]]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (measurable_pi_apply _)
  have he : A n = r ⁻¹' S := by ext f; simp [A,S,r]
  rw [he, ← Measure.map_apply hr hS, hPω n]
  exact hDle a b ha hb hab (Subtype.val ∘ τ n) (fun _ _ h ↦ hτ n h) (fun i ↦ (τ n i).property)

/-- The closed-interval Brownian bridge satisfies the reflection formula
for the event that its minimum is at or above a specified level. -/
theorem brownianClosedBridgeLaw_aboveLevel (a b : SpaceTime) (hab : a.2 < b.2) (c : ℝ) :
    brownianClosedBridgeLaw a b (bridgeAboveLevel a b c) =
      if c < min a.1 b.1 then
        1 - ENNReal.ofReal (Real.exp (-2*(a.1-c)*(b.1-c)/(b.2-a.2))) else 0 := by
  let T := (b.2-a.2).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  have hT : (T : ℝ) = b.2-a.2 := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  rw [brownianClosedBridgeLaw, Measure.map_apply (measurable_brownianClosedBridge a b)
    (measurableSet_bridgeAboveLevel a b c)]
  have hA : brownianClosedBridge a b ⁻¹' bridgeAboveLevel a b c =
      {p | ∀ t ≤ T, c ≤ brownianBridgePath T a.1 b.1 p t} := by
    ext p
    change (∀ t : Icc a.2 b.2, c ≤ brownianBridgePath T a.1 b.1 p (t.val-a.2).toNNReal) ↔ _
    constructor
    · intro h t htle
      have htle' : (t : ℝ) ≤ (T : ℝ) := htle
      let u : Icc a.2 b.2 := ⟨a.2+(t : ℝ), by
        constructor
        · exact le_add_of_nonneg_right t.coe_nonneg
        · linarith only [hT, htle']⟩
      convert h u using 2
      dsimp [u]
      rw [add_sub_cancel_left, Real.toNNReal_coe]
    · intro h t
      apply h
      change ((t.val-a.2).toNNReal : ℝ) ≤ (T : ℝ)
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr t.property.1), hT]
      exact sub_le_sub_right t.property.2 _
  rw [hA]
  simpa [scaledBrownianBridgePath, hT] using
    (measure_scaledBrownianBridgePath_ge (σ := 1) (x := a.1) (y := b.1) (by norm_num) ht c)

/-- The event that a continuous bridge is strictly above the wall throughout the interval. -/
@[expose] def bridgeStrictlyPositive (a b : SpaceTime) : Set C(Icc a.2 b.2, ℝ) :=
  {f | ∀ t, 0 < f t}

private theorem bridgeStrictlyPositive_eq_iUnion (a b : SpaceTime) (hab : a.2 < b.2) :
    bridgeStrictlyPositive a b = ⋃ n : ℕ, bridgeAboveLevel a b (1/(n+1)) := by
  ext f
  simp only [bridgeStrictlyPositive, mem_iUnion, bridgeAboveLevel, mem_ofPred_eq]
  constructor
  · intro h
    let v : Icc a.2 b.2 := ⟨a.2,le_rfl,hab.le⟩
    obtain ⟨t,_,ht⟩ := (isCompact_univ : IsCompact (univ : Set (Icc a.2 b.2))).exists_isMinOn
      ⟨v,mem_univ _⟩ f.continuous.continuousOn
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (h t)
    exact ⟨n,fun u ↦ hn.le.trans (ht (mem_univ u))⟩
  · rintro ⟨n,hn⟩ u
    exact (show 0 < (1:ℝ)/(n+1) by positivity).trans_le (hn u)

theorem measurableSet_bridgeStrictlyPositive (a b : SpaceTime) (hab : a.2 < b.2) :
    MeasurableSet (bridgeStrictlyPositive a b) := by
  rw [bridgeStrictlyPositive_eq_iUnion a b hab]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_bridgeAboveLevel a b _

/-- For positive endpoints the Brownian bridge minimum has no atom at zero. -/
theorem brownianClosedBridgeLaw_strictlyPositive_eq_nonnegative (a b : SpaceTime)
    (hab : a.2 < b.2) (ha : 0 < a.1) (hb : 0 < b.1) :
    brownianClosedBridgeLaw a b (bridgeStrictlyPositive a b) =
      brownianClosedBridgeLaw a b (bridgeAboveLevel a b 0) := by
  let f (n : ℕ) : ℝ := 1/(n+1)
  let A (n : ℕ) := bridgeAboveLevel a b (f n)
  have hf : Tendsto f atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Monotone A := by
    intro n m h z hz u
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast h
    exact (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) (by linarith)).trans (hz u)
  have hUn := tendsto_measure_iUnion_atTop (μ := brownianClosedBridgeLaw a b) hA
  let q (c : ℝ) := 1 - ENNReal.ofReal (Real.exp (-2*(a.1-c)*(b.1-c)/(b.2-a.2)))
  have hq : Continuous q := (ENNReal.continuous_sub_left (by simp : (1:ℝ≥0∞) ≠ ⊤)).comp
    (ENNReal.continuous_ofReal.comp (by fun_prop))
  have hq0 : Tendsto (q ∘ f) atTop (𝓝 (q 0)) := (hq.tendsto 0).comp hf
  have he : (fun n ↦ brownianClosedBridgeLaw a b (A n)) =ᶠ[atTop] q ∘ f := by
    filter_upwards [hf.eventually (eventually_lt_nhds (lt_min ha hb))] with n hn
    exact (brownianClosedBridgeLaw_aboveLevel a b hab (f n)).trans (ite_eq_left hn)
  have hL := tendsto_nhds_unique hUn (hq0.congr' he.symm)
  rw [bridgeStrictlyPositive_eq_iUnion a b hab]
  change brownianClosedBridgeLaw a b (⋃ n, A n) = _
  rw [hL, brownianClosedBridgeLaw_aboveLevel a b hab 0, ite_eq_left (lt_min ha hb)]

private theorem lintegral_killedSpaceTimeKernel
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2) :
    (∫⁻ ω, killedSpaceTimeKernel D ω a b ∂whiteNoiseLaw) =
      ENNReal.ofReal (dirichletHeatKernel (b.2-a.2).toNNReal a.1.toNNReal b.1.toNNReal) := by
  let e : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨(a,b),ha.le,hb.le,hab⟩
  let X := sheChaosKernel (dirichletSHEKernelBound (b.2-a.2)) hab
  have hEq : ⇑X =ᵐ[whiteNoiseLaw] D.kernel e := D.ae_eq e
  have hP : ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ X ω := by
    filter_upwards [hEq, D.ae_pos_dirichlet] with ω hω hD
    exact hω ▸ (hD e ha hb).le
  have hInt : Integrable X whiteNoiseLaw := (Lp.memLp X).integrable (by norm_num)
  have hE : (fun ω ↦ killedSpaceTimeKernel D ω a b) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ ENNReal.ofReal (X ω)) := hEq.symm.mono fun ω hω ↦ by
    change killedSpaceTimeKernel D ω a b = ENNReal.ofReal (X ω)
    rw [killedSpaceTimeKernel, dite_eq_left (show 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 from ⟨ha,hb,hab⟩)]
    exact congrArg ENNReal.ofReal hω
  rw [lintegral_congr_ae hE, ← ofReal_integral_eq_lintegral_ofReal hInt hP]
  rw [show (∫ ω, X ω ∂whiteNoiseLaw) = _ from integral_sheChaosKernel _ _]
  simp [halfLineChainKernel, ha.le, hb.le]

private theorem heatBridgeSpaceTimeKernel_mul_aboveZero (a b : SpaceTime)
    (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2) :
    heatBridgeSpaceTimeKernel a b * brownianClosedBridgeLaw a b (bridgeAboveLevel a b 0) =
      ENNReal.ofReal (dirichletHeatKernel (b.2-a.2).toNNReal a.1.toNNReal b.1.toNNReal) := by
  let T := (b.2-a.2).toNNReal
  have hT : (T : ℝ) = b.2-a.2 := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  have ht : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  let c := Real.exp (-2*a.1*b.1/(b.2-a.2))
  have hc : heatKernel T (b.1+a.1) = c * heatKernel T (b.1-a.1) := by
    let v := 2*a.1/(T : ℝ)
    have hv : v*(T : ℝ) = 2*a.1 := div_mul_cancel₀ _ (NNReal.coe_pos.mpr ht).ne'
    have hSh := heatKernel_add_drift ht.ne' (b.1-a.1) v
    rw [hv, show b.1-a.1+2*a.1 = b.1+a.1 by ring] at hSh
    have he : -v*(b.1-a.1)-v^2*(T : ℝ)/2 = -2*a.1*b.1/(b.2-a.2) := by
      dsimp [v]
      rw [← hT]
      field_simp
      ring
    rw [he] at hSh
    exact hSh
  rw [brownianClosedBridgeLaw_aboveLevel a b hab 0, ite_eq_left (lt_min ha hb)]
  simp only [sub_zero]
  change ENNReal.ofReal (heatKernel T (b.1-a.1)) * (1 - ENNReal.ofReal c) = _
  rw [ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top), mul_one,
    ← ENNReal.ofReal_mul (heatKernel_nonneg _ _), ← ENNReal.ofReal_sub _ (mul_nonneg
      (heatKernel_nonneg _ _) (Real.exp_pos _).le), mul_comm (heatKernel T (b.1-a.1)) c, ← hc]
  simp [dirichletHeatKernel, T, ha.le, hb.le, add_comm]

private theorem lintegral_bridgeWeightedMass_eq
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hF : Measurable (Function.uncurry F.kernel)) (a b : SpaceTime)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ))
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (A : Set C(Icc a.2 b.2, ℝ)) (hA : MeasurableSet A) :
    (∫⁻ ω, quenchedSpaceTimeKernel F ω a b * P ω A ∂whiteNoiseLaw) =
      heatBridgeSpaceTimeKernel a b * brownianClosedBridgeLaw a b A := by
  have hm : Measurable (fun ω ↦ quenchedSpaceTimeKernel F ω a b) :=
    (measurable_quenchedSpaceTimeKernel F hF).comp
      (measurable_id.prodMk (measurable_const (a := (a,b))))
  have hP : Measurable (fun ω ↦ P ω A) := (Measure.measurable_coe hA).comp P.measurable
  have h := congrArg (fun μ : Measure C(Icc a.2 b.2, ℝ) ↦ μ A) hLaw
  change ((bridgeWeightedNoise F a b).bind P) A = _ at h
  rw [Measure.bind_apply hA P.measurable.aemeasurable,
    bridgeWeightedNoise, lintegral_withDensity_eq_lintegral_mul whiteNoiseLaw hm hP] at h
  exact h

/-- Lemma 4.3, equation (4.7). The Dirichlet kernel is exactly the free
endpoint partition times the quenched probability of a strictly positive path. -/
theorem ae_killedSpaceTimeKernel_eq_quenchedBridgeStrictlyPositive
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hD : Measurable (Function.uncurry D.kernel))
    (hF : Measurable (Function.uncurry F.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ)) :
    ∀ᵐ ω ∂whiteNoiseLaw, killedSpaceTimeKernel D ω a b =
      quenchedSpaceTimeKernel F ω a b * P ω (bridgeStrictlyPositive a b) := by
  let K (ω : NoiseTests → ℝ) := killedSpaceTimeKernel D ω a b
  let g (A : Set C(Icc a.2 b.2, ℝ)) (ω : NoiseTests → ℝ) :=
    quenchedSpaceTimeKernel F ω a b * P ω A
  let A := bridgeStrictlyPositive a b
  let B := bridgeAboveLevel a b 0
  have hAm : MeasurableSet A := measurableSet_bridgeStrictlyPositive a b hab
  have hBm : MeasurableSet B := measurableSet_bridgeAboveLevel a b 0
  have hg (S : Set C(Icc a.2 b.2, ℝ)) (hS : MeasurableSet S) : Measurable (g S) :=
    ((measurable_quenchedSpaceTimeKernel F hF).comp
      (measurable_id.prodMk (measurable_const (a := (a,b))))).mul
        ((Measure.measurable_coe hS).comp P.measurable)
  have hK := lintegral_killedSpaceTimeKernel D a b ha hb hab
  have hB : ∫⁻ ω, g B ω ∂whiteNoiseLaw = ∫⁻ ω, K ω ∂whiteNoiseLaw :=
    (lintegral_bridgeWeightedMass_eq F hF a b P hLaw B hBm).trans
      ((heatBridgeSpaceTimeKernel_mul_aboveZero a b ha hb hab).trans hK.symm)
  have hA : ∫⁻ ω, g A ω ∂whiteNoiseLaw = ∫⁻ ω, K ω ∂whiteNoiseLaw := by
    rw [lintegral_bridgeWeightedMass_eq F hF a b P hLaw A hAm,
      brownianClosedBridgeLaw_strictlyPositive_eq_nonnegative a b hab ha hb,
      heatBridgeSpaceTimeKernel_mul_aboveZero a b ha hb hab, hK]
  have hFinit : (∫⁻ ω, K ω ∂whiteNoiseLaw) ≠ ⊤ := hK.trans_ne ENNReal.ofReal_ne_top
  have hKB : K =ᵐ[whiteNoiseLaw] g B :=
    ae_eq_of_ae_le_of_lintegral_le
      (ae_killedSpaceTimeKernel_le_quenchedBridgeAboveZero D F hD hF a b ha hb hab P hP)
      hFinit (hg B hBm).aemeasurable hB.le
  have hAB : g A =ᵐ[whiteNoiseLaw] g B := by
    apply ae_eq_of_ae_le_of_lintegral_le _ (hA.trans_ne hFinit) (hg B hBm).aemeasurable
      (hB.trans hA.symm).le
    exact ae_of_all _ fun ω ↦ mul_le_mul' le_rfl (measure_mono fun p hp t ↦ (hp t).le)
  exact hKB.trans hAB.symm

end HalfSpaceKPZ
