import AggarwalHuang.MidpointEndpointPrefix
import AggarwalHuang.WeakClosedCouplings

/-!
# Removing auxiliary upper and lower walls from Gaussian midpoint laws
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

theorem tendsto_probCond_of_monotone {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : ℕ → Set X} (hA : ∀ j, MeasurableSet (A j)) (hMono : Monotone A)
    (hPos : ∀ j, 0 < μ (A j)) :
    Tendsto (fun j => (⟨μ[|A j], cond_isProbabilityMeasure (hPos j).ne'⟩ : ProbabilityMeasure X))
      atTop (nhds (X := ProbabilityMeasure X)
        ⟨μ[|⋃ j, A j], cond_isProbabilityMeasure (ne_of_gt ((hPos 0).trans_le
          (measure_mono (subset_iUnion A 0))))⟩) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let B := ⋃ j, A j
  have hInt (g : X → ℝ) (hg : Integrable g μ) :
      Tendsto (fun j => ∫ x in A j, g x ∂μ) atTop (𝓝 (∫ x in B, g x ∂μ)) :=
    tendsto_setIntegral_of_monotone hA hMono hg.integrableOn
  have hBP : 0 < μ B := (hPos 0).trans_le (measure_mono (subset_iUnion A 0))
  have hD : (∫ _ in B, (1 : ℝ) ∂μ) ≠ 0 := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos hBP.ne' (measure_ne_top _ _)).ne'
  have hCond (S : Set X) (g : X → ℝ) :
      ∫ x, g x ∂(μ[|S]) = (∫ x in S, g x ∂μ) / (∫ _ in S, (1 : ℝ) ∂μ) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one, div_eq_inv_mul]
  change Tendsto (fun j => ∫ x, f x ∂(μ[|A j])) atTop (𝓝 (∫ x, f x ∂(μ[|B])))
  simp_rw [hCond]
  exact (hInt f (BoundedContinuousFunction.integrable μ f)).div (hInt _ (integrable_const _)) hD

/-- The ordered midpoint constraints with an optional lower wall and an
absent upper wall. -/
def lowerMidpointRegion {n : ℕ} (l : Option ℝ) : Set (Fin n → ℝ) :=
  {x | StrictAnti x ∧ ∀ a ∈ l, ∀ j, a < x j}

def lowerMidpointLaw {n : ℕ} (m : Fin n → ℝ) (v : NNReal) (l : Option ℝ) :
    Measure (Fin n → ℝ) :=
  (independentMidpointLaw m v)[|lowerMidpointRegion l]

private def lowerCutoff (l : Option ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  l.getD (u-1-j)

private theorem iUnion_orderedMidpointRegion_cutoffs {n : ℕ} (l : Option ℝ) (u : ℝ) :
    (⋃ j : ℕ, orderedMidpointRegion (n := n) (lowerCutoff l j u) (u+j)) =
      lowerMidpointRegion l := by
  ext x
  constructor
  · rintro ⟨s,hS,hxs⟩
    rcases hS with ⟨j,rfl⟩
    refine ⟨hxs.1,fun a ha i => ?_⟩
    cases l with
    | none => simp at ha
    | some l =>
      have he : l = a := by simpa using ha
      subst a
      exact (hxs.2 i).1
  · intro hx
    have h : ∃ j : ℕ, ∀ i : Fin n, u-1-(j : ℝ) < x i ∧ x i < u+j := by
      have hCast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      obtain ⟨j,hj⟩ := (eventually_all.mpr (fun i : Fin n =>
        (hCast.eventually_gt_atTop (max (u-1-x i) (x i-u))).mono fun j hj =>
          show u-1-(j:ℝ) < x i ∧ x i < u+j from
            ⟨by linarith only [(le_max_left _ _).trans_lt hj],
             by linarith only [(le_max_right _ _).trans_lt hj]⟩)).exists
      exact ⟨j,hj⟩
    obtain ⟨j,hj⟩ := h
    refine mem_iUnion.mpr ⟨j,hx.1,fun i => ⟨?_,(hj i).2⟩⟩
    cases l with
    | none => exact (hj i).1
    | some l => exact hx.2 l (by simp) i

theorem measurableSet_lowerMidpointRegion {n : ℕ} (l : Option ℝ) :
    MeasurableSet (lowerMidpointRegion (n := n) l) := by
  rw [← iUnion_orderedMidpointRegion_cutoffs l 0]
  exact MeasurableSet.iUnion fun j => measurableSet_orderedMidpointRegion _ _

theorem lowerMidpointLaw_isProbability {n : ℕ} (m : Fin n → ℝ) {v : NNReal}
    (hv : v ≠ 0) (l : Option ℝ) : IsProbabilityMeasure (lowerMidpointLaw m v l) := by
  let u := l.getD 0 + 1
  have hW : lowerCutoff l 0 u < u := by cases l <;> simp [lowerCutoff,u]
  apply cond_isProbabilityMeasure
  exact ((independentMidpointLaw_orderedMidpointRegion_pos m hv hW).trans_le
    (measure_mono (by
      rw [← iUnion_orderedMidpointRegion_cutoffs l u]
      simpa only [Nat.cast_zero, add_zero] using
        subset_iUnion (fun j : ℕ => orderedMidpointRegion (n := n) (lowerCutoff l j u) (u+j)) 0))).ne'

private theorem tendsto_orderedMidpointLaw_cutoffs {n : ℕ} (m : Fin n → ℝ) {v : NNReal}
    (hv : v ≠ 0) (l : Option ℝ) (u : ℝ) (hW : ∀ a ∈ l, a < u)
    (c : ℝ) (hc : 0 ≤ c) (b : ℝ) (hb : b ≤ u) :
    Tendsto (fun j : ℕ => (⟨orderedMidpointLaw m v (lowerCutoff l j b) (u+c+j),
      orderedMidpointLaw_isProbability m hv (show lowerCutoff l j b < u+c+j from by
        cases l with
        | none => dsimp [lowerCutoff]; linarith
        | some a =>
          have h := hW a (by simp)
          change a < u+c+j
          linarith)⟩ : ProbabilityMeasure (Fin n → ℝ))) atTop
      (nhds (X := ProbabilityMeasure (Fin n → ℝ))
        ⟨lowerMidpointLaw m v l, lowerMidpointLaw_isProbability m hv l⟩) := by
  let A (j : ℕ) := orderedMidpointRegion (n := n) (lowerCutoff l j b) (u+c+j)
  have hMono : Monotone A := by
    intro j k hj x hx
    have h : (j : ℝ) ≤ k := by exact_mod_cast hj
    refine ⟨hx.1,fun i => ⟨?_,(hx.2 i).2.trans_le (by linarith)⟩⟩
    apply lt_of_le_of_lt _ (hx.2 i).1
    cases l with
    | none => dsimp [lowerCutoff]; linarith
    | some _ => exact le_rfl
  have hP (j : ℕ) : 0 < independentMidpointLaw m v (A j) := by
    apply independentMidpointLaw_orderedMidpointRegion_pos m hv
    have hj := Nat.cast_nonneg (α := ℝ) j
    cases l with
    | none => dsimp [lowerCutoff]; linarith
    | some a =>
      have h := hW a (by simp)
      change a < u+c+j
      linarith
  have hUnion : (⋃ j, A j) = lowerMidpointRegion l := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      refine ⟨hj.1,fun a ha i => ?_⟩
      cases l with
      | none => simp at ha
      | some l =>
        have he : l = a := by simpa using ha
        subst a
        exact (hj.2 i).1
    · rw [← iUnion_orderedMidpointRegion_cutoffs l b]
      intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j,hj.1,fun i => ⟨(hj.2 i).1,(hj.2 i).2.trans_le (by linarith)⟩⟩
  have h := tendsto_probCond_of_monotone (μ := independentMidpointLaw m v)
    (A := A) (fun _ => measurableSet_orderedMidpointRegion _ _) hMono hP
  have he :
      (⟨(independentMidpointLaw m v)[|⋃ j, A j],
        cond_isProbabilityMeasure (ne_of_gt ((hP 0).trans_le
          (measure_mono (subset_iUnion A 0))))⟩ : ProbabilityMeasure (Fin n → ℝ)) =
      ⟨lowerMidpointLaw m v l, lowerMidpointLaw_isProbability m hv l⟩ := by
    apply Subtype.ext
    change (independentMidpointLaw m v)[|⋃ j, A j] = lowerMidpointLaw m v l
    rw [hUnion]
    rfl
  rw [he] at h
  exact h

/-- When both Gaussian midpoint laws have the same lower wall, a
prefix increase of the means widens every gap and raises the bottom
height. The statement also allows no lower wall in either law. -/
theorem exists_lowerMidpointPrefix_displacementCoupling {p q : ℕ}
    (m m' : Fin (p+1+q) → ℝ) (hm : StrictAnti m) {v : NNReal} (hv : v ≠ 0)
    (l : Option ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hM : ∀ i, m i ≤ m' i ∧ m' i ≤ m i+d)
    (hAbove : ∀ i, m' (midpointAboveIndex p q i) = m (midpointAboveIndex p q i)+d)
    (hBelow : ∀ i, m' (midpointBelowIndex p q i) = m (midpointBelowIndex p q i)) :
    ∃ ξ : Measure ((Fin (p+1+q) → ℝ) × (Fin (p+1+q) → ℝ)),
      ξ.fst = lowerMidpointLaw m v l ∧ ξ.snd = lowerMidpointLaw m' v l ∧
      ∀ᵐ z ∂ξ, midpointDisplacementOrder 0 0 0 d z.1 z.2 := by
  let u := l.getD 0 + 1
  have hW : ∀ a ∈ l, a < u := by
    intro a ha
    cases l with
    | none => simp at ha
    | some l =>
      have he : l = a := by simpa using ha
      subst a
      simp [u]
  have hWs (j : ℕ) : lowerCutoff l j u < u+j := by
    have hj := Nat.cast_nonneg (α := ℝ) j
    cases l with
    | none => dsimp [lowerCutoff]; linarith
    | some a =>
      have h := hW a (by simp)
      change a < u+j
      linarith
  have hStep (j : ℕ) := exists_midpointPrefix_displacementCoupling m m' hm hv hd
    (hWs j) hM hAbove hBelow
  choose ξ hL hR hGap using hStep
  have hξ (j : ℕ) : IsProbabilityMeasure (ξ j) := by
    constructor
    rw [← show (ξ j).fst univ = ξ j univ by
      rw [Measure.fst_apply MeasurableSet.univ, preimage_univ],hL]
    letI := orderedMidpointLaw_isProbability m hv (hWs j)
    exact measure_univ
  let κ (j : ℕ) : ProbabilityMeasure ((Fin (p+1+q) → ℝ) × (Fin (p+1+q) → ℝ)) :=
    ⟨ξ j,hξ j⟩
  have hLT := tendsto_orderedMidpointLaw_cutoffs m hv l u hW 0 le_rfl u le_rfl
  have hRT := tendsto_orderedMidpointLaw_cutoffs m' hv l u hW d hd u le_rfl
  have hLT' : Tendsto (fun j => (κ j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure (Fin (p+1+q) → ℝ))
        ⟨lowerMidpointLaw m v l, lowerMidpointLaw_isProbability m hv l⟩) := by
    apply hLT.congr
    intro j
    apply Subtype.ext
    simpa only [κ, ProbabilityMeasure.toMeasure_map, Measure.fst, add_zero] using! (hL j).symm
  have hRT' : Tendsto (fun j => (κ j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure (Fin (p+1+q) → ℝ))
        ⟨lowerMidpointLaw m' v l, lowerMidpointLaw_isProbability m' hv l⟩) := by
    apply hRT.congr
    intro j
    apply Subtype.ext
    change orderedMidpointLaw m' v (lowerCutoff l j u) (u+d+(j : ℝ)) = (ξ j).snd
    rw [add_right_comm u d (j : ℝ)]
    exact (hR j).symm
  let S := {z : (Fin (p+1+q) → ℝ) × (Fin (p+1+q) → ℝ) |
    midpointDisplacementOrder 0 0 0 d z.1 z.2}
  have hC : IsClosed S := isClosed_midpointDisplacementOrder 0 0 0 d
  have hEv (j : ℕ) : ∀ᵐ z ∂(κ j : Measure _), z ∈ S := by
    filter_upwards [hGap j] with z hz
    change midpointDisplacementOrder 0 0 0 d z.1 z.2
    refine ⟨hz.1,fun i => ⟨?_,?_⟩⟩
    · linarith only [(hz.2 i).1]
    · linarith only [(hz.2 i).2]
  obtain ⟨ρ,hρL,hρR,hρ⟩ := exists_coupling_of_weak_marginals κ hLT' hRT'
    (fun _ : Unit => S) (fun _ => hC) (fun _ => Eventually.of_forall hEv)
  exact ⟨ρ,congrArg Subtype.val hρL,congrArg Subtype.val hρR,hρ ()⟩

private theorem midpointDisplacementOrder_compose {n : ℕ} {D E : ℝ}
    {x y z : Fin n → ℝ}
    (h₁ : midpointDisplacementOrder 0 0 0 D x y)
    (h₂ : midpointDisplacementOrder 0 0 0 E y z) :
    midpointDisplacementOrder 0 0 0 (D+E) x z := by
  constructor
  · intro i j hij
    linarith only [h₁.1 hij,h₂.1 hij]
  · intro i
    exact ⟨by linarith only [(h₁.2 i).1,(h₂.2 i).1], by linarith only [(h₁.2 i).2,(h₂.2 i).2]⟩

private theorem finite_midpointCoupling_of_fst {n : ℕ}
    (κ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (h : κ.fst = μ) : IsFiniteMeasure κ := by
  constructor
  rw [← show κ.fst univ = κ univ by rw [Measure.fst_apply MeasurableSet.univ, preimage_univ],h]
  exact measure_lt_top _ _

private theorem exists_midpointDiagonal_displacementCoupling {n : ℕ}
    (μ : Measure (Fin n → ℝ)) :
    ∃ ξ : Measure ((Fin n → ℝ) × (Fin n → ℝ)), ξ.fst = μ ∧ ξ.snd = μ ∧
      ∀ᵐ z ∂ξ, midpointDisplacementOrder 0 0 0 0 z.1 z.2 := by
  let F (x : Fin n → ℝ) := (x,x)
  have hF : Measurable F := measurable_id.prodMk measurable_id
  refine ⟨μ.map F, ?_,?_,?_⟩
  · unfold Measure.fst
    rw [Measure.map_map measurable_fst hF]
    exact Measure.map_id
  · unfold Measure.snd
    rw [Measure.map_map measurable_snd hF]
    exact Measure.map_id
  · apply (ae_map_iff hF.aemeasurable (measurableSet_midpointDisplacementOrder 0 0 0 0)).mpr
    exact ae_of_all _ fun x => by simp [F, midpointDisplacementOrder, Antitone]

/-- The elementary comparison with the same lower wall in the original
index type, under a nonnegative translation of precisely one prefix. -/
theorem exists_lowerMidpoint_translatePrefix_displacementCoupling {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictAnti x) {v : NNReal} (hv : v ≠ 0)
    (l : Option ℝ) (j : Fin m) {d : ℝ} (hd : 0 ≤ d) :
    ∃ ξ : Measure ((Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)),
      ξ.fst = lowerMidpointLaw x v l ∧
      ξ.snd = lowerMidpointLaw (translateEndpointPrefix x j d) v l ∧
      ∀ᵐ z ∂ξ, midpointDisplacementOrder 0 0 0 d z.1 z.2 := by
  generalize hj : j.val = p
  have hp : p < m := hj ▸ j.isLt
  obtain ⟨q, hq⟩ : ∃ q : ℕ, m = p+1+q := ⟨m-(p+1), by omega⟩
  let e : Fin (p+1+(q+1)) ≃ Fin (m+1) := finCongr (by omega)
  let y := translateEndpointPrefix x j d
  have ex : StrictAnti (x ∘ e) := fun i k h => hx (show e i < e k from h)
  have hBounds (i : Fin (p+1+(q+1))) : (x ∘ e) i ≤ (y ∘ e) i ∧ (y ∘ e) i ≤ (x ∘ e) i + d := by
    change x (e i) ≤ y (e i) ∧ y (e i) ≤ x (e i)+d
    dsimp [y, translateEndpointPrefix]
    split <;> constructor <;> linarith
  have hA (i : Fin p) :
      (y ∘ e) (midpointAboveIndex p (q+1) i) = (x ∘ e) (midpointAboveIndex p (q+1) i)+d := by
    change (if i.val ≤ j.val then _ else _) = _
    exact if_pos (by omega)
  have hB (i : Fin (q+1)) :
      (y ∘ e) (midpointBelowIndex p (q+1) i) = (x ∘ e) (midpointBelowIndex p (q+1) i) := by
    change (if p+1+i.val ≤ j.val then _ else _) = _
    exact if_neg (by omega)
  obtain ⟨ξ,hL,hR,hOrd⟩ := exists_lowerMidpointPrefix_displacementCoupling
    (x ∘ e) (y ∘ e) ex hv l hd hBounds hA hB
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1) => ℝ) e
  have hE (z : Fin (p+1+(q+1)) → ℝ) (i : Fin (m+1)) : E z i = z (e.symm i) := by
    simpa only [Equiv.apply_symm_apply] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m+1) => ℝ) e z (e.symm i)
  have hLaw (x : Fin (m+1) → ℝ) : (lowerMidpointLaw (x ∘ e) v l).map E = lowerMidpointLaw x v l := by
    have hp : (independentMidpointLaw (x ∘ e) v).map E = independentMidpointLaw x v :=
      (measurePreserving_piCongrLeft (fun i => gaussianReal (x i) v) e).map_eq
    have hSet : E ⁻¹' lowerMidpointRegion l = lowerMidpointRegion l := by
      ext z
      change (StrictAnti (E z) ∧ ∀ a ∈ l, ∀ j, a < E z j) ↔
        StrictAnti z ∧ ∀ a ∈ l, ∀ j, a < z j
      simp_rw [hE]
      constructor
      · rintro ⟨h,g⟩
        constructor
        · intro i j hij
          simpa only [hE, Equiv.symm_apply_apply] using h (show e i < e j from hij)
        · intro a ha j
          simpa only [Equiv.symm_apply_apply] using g a ha (e j)
      · exact fun h => ⟨fun i j hij => h.1 (show e.symm i < e.symm j from hij),
          fun a ha i => h.2 a ha (e.symm i)⟩
    have hMeas (k : ℕ) : MeasurableSet (lowerMidpointRegion (n := k) l) := by
      rw [← iUnion_orderedMidpointRegion_cutoffs l 0]
      exact MeasurableSet.iUnion fun j => measurableSet_orderedMidpointRegion _ _
    unfold lowerMidpointLaw
    rw [← hp]
    ext s hs
    rw [Measure.map_apply E.measurable hs, cond_apply' (E.measurable hs), cond_apply' hs,
      Measure.map_apply E.measurable (hMeas _), Measure.map_apply E.measurable ((hMeas _).inter hs),
      preimage_inter,hSet]
  let F := Prod.map E E
  have hF : Measurable F := E.measurable.prodMap E.measurable
  refine ⟨ξ.map F, ?_,?_,?_⟩
  · unfold Measure.fst
    rw [Measure.map_map measurable_fst hF]
    change ξ.map (E ∘ Prod.fst) = _
    rw [← Measure.map_map E.measurable measurable_fst, ← Measure.fst,hL,hLaw]
  · unfold Measure.snd
    rw [Measure.map_map measurable_snd hF]
    change ξ.map (E ∘ Prod.snd) = _
    rw [← Measure.map_map E.measurable measurable_snd, ← Measure.snd,hR,hLaw]
  · apply (ae_map_iff hF.aemeasurable (measurableSet_midpointDisplacementOrder 0 0 0 d)).mpr
    filter_upwards [hOrd] with z hz
    change midpointDisplacementOrder 0 0 0 d (E z.1) (E z.2)
    constructor
    · intro i j hij
      simp only [hE]
      exact hz.1 (show e.symm i ≤ e.symm j from hij)
    · intro i
      simpa only [hE] using hz.2 (e.symm i)

/-- Lemma 5.13 after aligning the endpoint bottoms and using a common
lower wall. The midpoint means have larger gaps and the same bottom, so
successive prefix shifts produce the requested comparison. -/
theorem exists_lowerMidpoint_of_endpointGaps_displacementCoupling {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) {v : NNReal} (hv : v ≠ 0)
    (l : Option ℝ) (hLast : x (Fin.last m) = y (Fin.last m))
    (hG : ∀ j, endpointGap x j ≤ endpointGap y j) :
    ∃ D : ℝ, ∃ ξ : Measure ((Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)),
      ξ.fst = lowerMidpointLaw x v l ∧ ξ.snd = lowerMidpointLaw y v l ∧
      ∀ᵐ z ∂ξ, midpointDisplacementOrder 0 0 0 D z.1 z.2 := by
  obtain ⟨z,hZ0,hZm,hZStep,hZmLe⟩ := exists_endpoint_prefix_chain hLast hG
  have hAnti (n : ℕ) : StrictAnti (z n) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    have hPos : 0 < endpointGap x i := sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := i)))
    exact sub_pos.mp (hPos.trans_le (hZmLe n i).1)
  have hChain (n : ℕ) (hn : n ≤ m) :
      ∃ D : ℝ, ∃ ξ : Measure ((Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)),
        ξ.fst = lowerMidpointLaw x v l ∧ ξ.snd = lowerMidpointLaw (z n) v l ∧
        ∀ᵐ q ∂ξ, midpointDisplacementOrder 0 0 0 D q.1 q.2 := by
    induction n with
    | zero =>
      rw [hZ0]
      exact ⟨0, exists_midpointDiagonal_displacementCoupling _⟩
    | succ n ih =>
      obtain ⟨D,ξ,hL,hR,hξ⟩ := ih (by omega)
      let j : Fin m := ⟨n, by omega⟩
      let E := endpointGap y j - endpointGap x j
      obtain ⟨ζ,hL',hR',hζ⟩ :=
        exists_lowerMidpoint_translatePrefix_displacementCoupling (z n) (hAnti n) hv l j
          (sub_nonneg.mpr (hG j))
      have hZ : z (n+1) = translateEndpointPrefix (z n) j E := hZStep j
      letI := lowerMidpointLaw_isProbability x hv l
      letI := lowerMidpointLaw_isProbability (z n) hv l
      letI : IsFiniteMeasure ξ := finite_midpointCoupling_of_fst _ _ hL
      letI : IsFiniteMeasure ζ := finite_midpointCoupling_of_fst _ _ hL'
      obtain ⟨π,hπ₁,hπ₂,hπ⟩ := exists_composed_coupling (hR.trans hL'.symm) hξ hζ
        (measurableSet_midpointDisplacementOrder 0 0 0 (D+E))
        (fun _ _ _ h₁ h₂ => midpointDisplacementOrder_compose h₁ h₂)
      exact ⟨D+E,π,hπ₁.trans hL,hπ₂.trans (hR'.trans (congrArg (fun w => lowerMidpointLaw w v l) hZ).symm),hπ⟩
  simpa only [hZm] using hChain m le_rfl


/-- Lowering the floor while retaining the Gaussian means widens the
gaps. The bottom clearance is preserved in the same order while
both floors are finite. -/
theorem exists_lowerMidpoint_lowerWallCoupling {n : ℕ} (m : Fin (n+1) → ℝ)
    (hm : StrictAnti m) {v : NNReal} (hv : v ≠ 0)
    (l l' : Option ℝ) (hl : ∀ a ∈ l', ∃ b ∈ l, a ≤ b) :
    ∃ ξ : Measure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      ξ.fst = lowerMidpointLaw m v l ∧ ξ.snd = lowerMidpointLaw m v l' ∧
      ∀ᵐ z ∂ξ, Antitone (fun i => z.2 i-z.1 i) ∧
        ∀ a ∈ l, ∀ b ∈ l', z.1 (Fin.last n)-a ≤ z.2 (Fin.last n)-b := by
  let b := min (l.getD 0) (l'.getD 0)
  let u := max (l.getD 0) (l'.getD 0)+1
  have hb : b ≤ u := by
    dsimp [b,u]
    exact ((min_le_left (l.getD 0) (l'.getD 0)).trans
      (le_max_left (l.getD 0) (l'.getD 0))).trans (le_add_of_nonneg_right zero_le_one)
  have hW (L : Option ℝ) (hL : L.getD 0 ≤ max (l.getD 0) (l'.getD 0)) :
      ∀ a ∈ L, a < u := by
    intro a ha
    cases L with
    | none => simp at ha
    | some c =>
      have he : c = a := by simpa using ha
      subst a
      change c ≤ max (l.getD 0) (l'.getD 0) at hL
      dsimp [u]
      linarith only [hL]
  have hL := hW l (le_max_left _ _)
  have hR := hW l' (le_max_right _ _)
  have hCut (L : Option ℝ) (hL : ∀ a ∈ L, a < u) (j : ℕ) :
      lowerCutoff L j b < u+j := by
    have hj := Nat.cast_nonneg (α := ℝ) j
    cases L with
    | none => dsimp [lowerCutoff]; linarith only [hj,hb]
    | some c =>
      have hc := hL c (by simp)
      change c < u+j
      linarith only [hc,hj]
  have hWall (j : ℕ) : lowerCutoff l' j b ≤ lowerCutoff l j b := by
    cases l with
    | none =>
      cases l' with
      | none => exact le_rfl
      | some c =>
        obtain ⟨a,ha,_⟩ := hl c (by simp)
        simp at ha
    | some a =>
      cases l' with
      | none =>
        have hj := Nat.cast_nonneg (α := ℝ) j
        have hba : b ≤ a := min_le_left _ _
        change b-1-(j : ℝ) ≤ a
        linarith only [hj,hba]
      | some c =>
        obtain ⟨x,hx,hcx⟩ := hl c (by simp)
        have he : a = x := by simpa using hx
        subst x
        exact hcx
  have hG (j : ℕ) :=
    exists_midpointLowerWallCoupling m hm hv (hWall j) (hCut l hL j)
  choose ξ hξL hξR hξG using hG
  have hξP (j : ℕ) : IsProbabilityMeasure (ξ j) := by
    constructor
    rw [← show (ξ j).fst univ = ξ j univ by
      rw [Measure.fst_apply MeasurableSet.univ, preimage_univ],hξL]
    letI := orderedMidpointLaw_isProbability m hv (hCut l hL j)
    exact measure_univ
  let κ (j : ℕ) : ProbabilityMeasure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := ⟨ξ j,hξP j⟩
  have hT₁ : Tendsto (fun j => (κ j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure (Fin (n+1) → ℝ))
        ⟨lowerMidpointLaw m v l,lowerMidpointLaw_isProbability m hv l⟩) := by
    apply (tendsto_orderedMidpointLaw_cutoffs m hv l u hL 0 le_rfl b hb).congr
    intro j
    exact Subtype.ext (by simpa only [κ, ProbabilityMeasure.toMeasure_map, Measure.fst, add_zero] using! (hξL j).symm)
  have hT₂ : Tendsto (fun j => (κ j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure (Fin (n+1) → ℝ))
        ⟨lowerMidpointLaw m v l',lowerMidpointLaw_isProbability m hv l'⟩) := by
    apply (tendsto_orderedMidpointLaw_cutoffs m hv l' u hR 0 le_rfl b hb).congr
    intro j
    exact Subtype.ext (by simpa only [κ, ProbabilityMeasure.toMeasure_map, Measure.snd, add_zero] using! (hξR j).symm)
  let S := {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | Antitone (fun i => z.2 i-z.1 i) ∧
     ∀ a ∈ l, ∀ b ∈ l', z.1 (Fin.last n)-a ≤ z.2 (Fin.last n)-b}
  have hC : IsClosed S := by
    dsimp [S]
    simp only [Antitone,setOf_forall,setOf_and]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  have hEv (j : ℕ) : ∀ᵐ z ∂(κ j : Measure _), z ∈ S := by
    filter_upwards [hξG j] with z hz
    refine ⟨((midpointDisplacementOrder_iff _ _ _ _ _ _).mpr hz).1, fun a ha c hc => ?_⟩
    have ha' : lowerCutoff l j b = a := by
      cases l with
      | none => simp at ha
      | some l => exact Option.mem_some.mp ha
    have hc' : lowerCutoff l' j b = c := by
      cases l' with
      | none => simp at hc
      | some l => exact Option.mem_some.mp hc
    simpa only [ha',hc'] using hz.1
  obtain ⟨ρ,hρL,hρR,hρ⟩ := exists_coupling_of_weak_marginals κ hT₁ hT₂
    (fun _ : Unit => S) (fun _ => hC) (fun _ => Eventually.of_forall hEv)
  refine ⟨ρ,congrArg Subtype.val hρL,congrArg Subtype.val hρR,?_⟩
  filter_upwards [hρ ()] with z hz
  exact hz


/-- Translating all midpoint means and the floor translates the sample
and preserves every internal gap. -/
theorem lowerMidpointLaw_map_add_const {n : ℕ} (m : Fin n → ℝ) (v : NNReal)
    (l : Option ℝ) (d : ℝ) :
    (lowerMidpointLaw m v l).map (fun x i => x i+d) =
      lowerMidpointLaw (fun i => m i+d) v (l.map (·+d)) := by
  let F (x : Fin n → ℝ) (i : Fin n) := x i+d
  have hF : Measurable F := Measurable.of_eval fun i =>
    (show Measurable (fun x : Fin n → ℝ => x i) from measurable_pi_apply i).add_const d
  have hμ : (independentMidpointLaw m v).map F =
      independentMidpointLaw (fun i => m i+d) v := by
    unfold independentMidpointLaw
    change (Measure.pi (fun i => gaussianReal (m i) v)).map
      (fun (x : Fin n → ℝ) i => x i+d) = _
    have hm (i : Fin n) : AEMeasurable (fun x : ℝ => x+d) (gaussianReal (m i) v) :=
      (measurable_id.add_const d).aemeasurable
    rw [Measure.pi_map_pi hm]
    simp only [gaussianReal_map_add_const]
  have hSet : F ⁻¹' lowerMidpointRegion (l.map (·+d)) = lowerMidpointRegion l := by
    ext x
    change (StrictAnti (F x) ∧ ∀ a ∈ l.map (·+d), ∀ i, a < F x i) ↔
      StrictAnti x ∧ ∀ a ∈ l, ∀ i, a < x i
    have hA : StrictAnti (F x) ↔ StrictAnti x := by
      constructor <;> intro h i j hij
      · exact (add_lt_add_iff_right d).mp (h hij)
      · exact add_lt_add_left (h hij) d
    rw [hA]
    cases l with
    | none => simp
    | some a => simp [F]
  unfold lowerMidpointLaw
  rw [← hμ]
  ext s hs
  rw [Measure.map_apply hF hs, cond_apply' (hF hs), cond_apply' hs,
    Measure.map_apply hF (measurableSet_lowerMidpointRegion _),
    Measure.map_apply hF ((measurableSet_lowerMidpointRegion _).inter hs),
    preimage_inter, hSet]

/-- One-wall Gaussian midpoint comparison with distinct means and floors.
The bottom comparison is expressed relative to the two floors. When the
right floor is missing, only the internal gaps are compared. -/
theorem exists_lowerMidpoint_gapCoupling {n : ℕ} {m m' : Fin (n+1) → ℝ}
    (hm : StrictAnti m) (hm' : StrictAnti m') {v : NNReal} (hv : v ≠ 0)
    (l l' : Option ℝ) (hG : ∀ i, endpointGap m i ≤ endpointGap m' i)
    (hFloor : ∀ b ∈ l', ∃ a ∈ l, m (Fin.last n)-a ≤ m' (Fin.last n)-b) :
    ∃ ξ : Measure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      ξ.fst = lowerMidpointLaw m v l ∧ ξ.snd = lowerMidpointLaw m' v l' ∧
      ∀ᵐ z ∂ξ, Antitone (fun i => z.2 i-z.1 i) ∧
        ∀ a ∈ l, ∀ b ∈ l', z.1 (Fin.last n)-a ≤ z.2 (Fin.last n)-b := by
  let d := m' (Fin.last n)-m (Fin.last n)
  let m₀ := fun i => m' i-d
  let l₀ := l'.map (·-d)
  have hLast : m (Fin.last n) = m₀ (Fin.last n) := by dsimp [m₀,d]; ring
  have hG₀ (i : Fin n) : endpointGap m i ≤ endpointGap m₀ i := by
    have hEq : endpointGap m₀ i = endpointGap m' i := by simp [endpointGap,m₀]
    rw [hEq]
    exact hG i
  have hAnti₀ : StrictAnti m₀ := fun _ _ h => sub_lt_sub_right (hm' h) d
  have hFloor₀ : ∀ b ∈ l₀, ∃ a ∈ l, b ≤ a := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ : ∃ c ∈ l', c-d = b := by
      cases l' with
      | none => simp [l₀] at hb
      | some c =>
        have he : c-d = b := by simpa [l₀] using hb
        exact ⟨c,by simp,he⟩
    obtain ⟨a,ha,h⟩ := hFloor c hc
    exact ⟨a,ha,by dsimp [d]; linarith only [h]⟩
  obtain ⟨D,ξ,hξL,hξR,hξ⟩ :=
    exists_lowerMidpoint_of_endpointGaps_displacementCoupling hm hv l hLast hG₀
  obtain ⟨ζ,hζL,hζR,hζ⟩ := exists_lowerMidpoint_lowerWallCoupling m₀ hAnti₀ hv l l₀ hFloor₀
  letI := lowerMidpointLaw_isProbability m hv l
  letI := lowerMidpointLaw_isProbability m₀ hv l
  letI : IsFiniteMeasure ξ := finite_midpointCoupling_of_fst _ _ hξL
  letI : IsFiniteMeasure ζ := finite_midpointCoupling_of_fst _ _ hζL
  let R (x y : Fin (n+1) → ℝ) : Prop := Antitone (fun i => y i-x i) ∧
    ∀ a ∈ l, ∀ b ∈ l₀, x (Fin.last n)-a ≤ y (Fin.last n)-b
  have hRM : MeasurableSet {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | R z.1 z.2} := by
    apply IsClosed.measurableSet
    simp only [R, Antitone, setOf_forall, setOf_and]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_composed_coupling
    (R := midpointDisplacementOrder 0 0 0 D) (S := R) (T := R)
    (hξR.trans hζL.symm) hξ hζ hRM
    (fun x y z h₁ h₂ => by
      refine ⟨fun i j hij => ?_,fun a ha b hb => ?_⟩
      · linarith only [h₁.1 hij,h₂.1 hij]
      · linarith only [(h₁.2 (Fin.last n)).1,h₂.2 a ha b hb])
  let F (x : Fin (n+1) → ℝ) (i : Fin (n+1)) := x i+d
  have hF : Measurable F := Measurable.of_eval fun i =>
    (show Measurable (fun x : Fin (n+1) → ℝ => x i) from measurable_pi_apply i).add_const d
  let G := Prod.map (id : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ)) F
  have hG : Measurable G := measurable_id.prodMap hF
  refine ⟨π.map G,?_,?_,?_⟩
  · unfold Measure.fst
    rw [Measure.map_map measurable_fst hG]
    exact hπL.trans hξL
  · unfold Measure.snd
    rw [Measure.map_map measurable_snd hG]
    change π.map (F ∘ Prod.snd) = _
    rw [← Measure.map_map hF measurable_snd, ← Measure.snd,hπR,hζR, lowerMidpointLaw_map_add_const]
    congr 1
    · funext i
      exact sub_add_cancel _ _
    · cases l' <;> simp [l₀]
  · have hMeas : MeasurableSet {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) |
        Antitone (fun i => z.2 i-z.1 i) ∧
        ∀ a ∈ l, ∀ b ∈ l', z.1 (Fin.last n)-a ≤ z.2 (Fin.last n)-b} := by
      apply IsClosed.measurableSet
      simp only [Antitone, setOf_forall, setOf_and]
      exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun a => isClosed_iInter fun _ =>
          isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
    apply (ae_map_iff hG.aemeasurable hMeas).mpr
    filter_upwards [hπ] with z hz
    refine ⟨fun i j hij => ?_,fun a ha b hb => ?_⟩
    · change z.2 j+d-z.1 j ≤ z.2 i+d-z.1 i
      linarith only [hz.1 hij]
    · have hb₀ : b-d ∈ l₀ := by
        cases l' with
        | none => simp at hb
        | some c =>
          have he : c = b := by simpa using hb
          simp [l₀,he]
      change z.1 (Fin.last n)-a ≤ z.2 (Fin.last n)+d-b
      linarith only [hz.2 a ha (b-d) hb₀]


end
end AggarwalHuang
