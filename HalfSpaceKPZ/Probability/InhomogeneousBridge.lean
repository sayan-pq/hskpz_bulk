module

public import HalfSpaceKPZ.Probability.BridgePathLaw
import Mathlib.Order.Preorder.Finite

/-! # Finite bridge laws for time-inhomogeneous kernels

Composition across any deterministic cut gives consistency of the finite
bridge laws. The kernels may depend on both absolute times. -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Composition of nonnegative space-time kernels across any intermediate time. -/
@[expose] def ComposesInSpace (K : SpaceTime → SpaceTime → ℝ≥0∞) : Prop :=
  ∀ (a b : SpaceTime) (r : ℝ), a.2 < r → r < b.2 →
    (∫⁻ w, K a (w,r) * K (w,r) b) = K a b

/-- Product of the kernels along a list of intermediate space-time positions. -/
@[expose] def bridgeChain (K : SpaceTime → SpaceTime → ℝ≥0∞) :
    (n : ℕ) → SpaceTime → SpaceTime → (Fin n → SpaceTime) → ℝ≥0∞
  | 0, a, b, _ => K a b
  | n+1, a, b, z => K a (z 0) * bridgeChain K n (z 0) b (z ∘ Fin.succ)

theorem measurable_bridgeChain
    {Ω : Type*} [MeasurableSpace Ω] {K : Ω → SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (fun q : Ω × (SpaceTime × SpaceTime) ↦ K q.1 q.2.1 q.2.2)) (n : ℕ) :
    Measurable (fun q : Ω × (SpaceTime × (SpaceTime × (Fin n → SpaceTime))) ↦
      bridgeChain (K q.1) n q.2.1 q.2.2.1 q.2.2.2) := by
  induction n with
  | zero =>
    exact hK.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  | succ n ih =>
    have hZ (i : Fin (n+1)) : Measurable
        (fun q : Ω × (SpaceTime × (SpaceTime × (Fin (n+1) → SpaceTime))) ↦ q.2.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd.snd
    exact (hK.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk (hZ 0)))).mul
      (ih.comp (measurable_fst.prodMk ((hZ 0).prodMk (measurable_snd.snd.fst.prodMk
        (Measurable.of_eval fun j ↦ hZ j.succ)))))

/-- The normalized density of the intermediate positions in a bridge. -/
@[expose] def inhomogeneousBridgeDensity (K : SpaceTime → SpaceTime → ℝ≥0∞)
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) (z : Fin n → ℝ) : ℝ≥0∞ :=
  bridgeChain K n a b (fun i ↦ (z i, τ i)) / K a b

/-- The law of the intermediate positions in a bridge. -/
@[expose] def inhomogeneousBridgeSkeletonLaw (K : SpaceTime → SpaceTime → ℝ≥0∞)
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (inhomogeneousBridgeDensity K a b τ)

theorem measurable_inhomogeneousBridgeDensity
    {Ω : Type*} [MeasurableSpace Ω] {K : Ω → SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (fun q : Ω × (SpaceTime × SpaceTime) ↦ K q.1 q.2.1 q.2.2))
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) :
    Measurable (fun q : Ω × (Fin n → ℝ) ↦ inhomogeneousBridgeDensity (K q.1) a b τ q.2) := by
  exact ((measurable_bridgeChain hK n).comp (measurable_fst.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))))).div
    (hK.comp (measurable_fst.prodMk (measurable_const (a := (a,b)))))

theorem measurable_inhomogeneousBridgeDensity_section
    {K : SpaceTime → SpaceTime → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) :
    Measurable (inhomogeneousBridgeDensity K a b τ) :=
  (measurable_inhomogeneousBridgeDensity (Ω := Unit) (K := fun _ ↦ K)
    (hK.comp measurable_snd) a b τ).comp ((measurable_const (a := ())).prodMk measurable_id)

/-- Integrating an inserted intermediate position removes that point from
the bridge density. The time coordinates in the enlarged chain are fixed. -/
theorem lintegral_bridgeChain_insertNth
    {K : SpaceTime → SpaceTime → ℝ≥0∞} (hp : ComposesInSpace K)
    (hK : Measurable (Function.uncurry K))
    (n : ℕ) (a b : SpaceTime) (r : ℝ) (i : Fin (n+1)) (z : Fin n → SpaceTime)
    (hOrder : StrictMono (fun j ↦ (@Fin.insertNth n (fun _ ↦ SpaceTime) i (0,r) z j).2))
    (hTime : ∀ j, (@Fin.insertNth n (fun _ ↦ SpaceTime) i (0,r) z j).2 ∈ Ioo a.2 b.2) :
    (∫⁻ w, bridgeChain K (n+1) a b (Fin.insertNth i (w,r) z)) = bridgeChain K n a b z := by
  induction n generalizing a with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hr : r ∈ Ioo a.2 b.2 := by simpa only [Fin.insertNth_zero', Fin.cons_zero] using hTime 0
    simpa only [Fin.insertNth_zero', bridgeChain, Fin.cons_zero] using hp a b r hr.1 hr.2
  | succ n ih =>
    revert hOrder hTime
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> intro hOrder hTime
    · have hOrder' : StrictMono (fun j ↦ (@Fin.cons (n+1) (fun _ ↦ SpaceTime) (0,r) z j).2) := by
        simpa only [Fin.insertNth_zero'] using hOrder
      have hr : r ∈ Ioo a.2 b.2 := by simpa only [Fin.insertNth_zero', Fin.cons_zero] using hTime 0
      have h0 : r < (z 0).2 := by simpa only [Fin.cons_zero, Fin.cons_succ] using hOrder' (Fin.succ_pos 0)
      have hz : (z 0).2 ∈ Ioo a.2 b.2 := by
        simpa only [Fin.insertNth_zero', Fin.cons_succ] using hTime (Fin.succ 0)
      have hz' : (z 0).2 ∈ Ioo r b.2 := ⟨h0,hz.2⟩
      let L := bridgeChain K n (z 0) b (z ∘ Fin.succ)
      have hF (w : ℝ) : bridgeChain K (n+2) a b (Fin.insertNth 0 (w,r) z) =
          (K a (w,r) * K (w,r) (z 0)) * L := by
        have ht : Fin.cons (w,r) z ∘ Fin.succ = z := funext fun i ↦ Fin.cons_succ _ _ _
        simp only [Fin.insertNth_zero', bridgeChain, Fin.cons_zero, ht, L, mul_assoc]
      simp_rw [hF]
      have hM : Measurable (fun w : ℝ ↦ K a (w,r) * K (w,r) (z 0)) :=
        (hK.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).mul
          (hK.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
      rw [lintegral_mul_const _ hM, hp a (z 0) r hr.1 h0]
      rfl
    · let v := z 0
      let Z := z ∘ Fin.succ
      have hz : z = Fin.cons v Z := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rfl
        · change Z j = _
          exact (@Fin.cons_succ n (fun _ ↦ SpaceTime) v Z j).symm
      have hF (w : ℝ) : Fin.insertNth j.succ (w,r) z =
          @Fin.cons (n+1) (fun _ ↦ SpaceTime) v (@Fin.insertNth n (fun _ ↦ SpaceTime) j (w,r) Z) := by
        rw [congrArg (@Fin.insertNth (n+1) (fun _ ↦ SpaceTime) j.succ (w,r)) hz,
          Fin.insertNth_succ_cons]
      have hv : v.2 ∈ Ioo a.2 b.2 := by
        have h := hTime 0
        rwa [hF 0, Fin.cons_zero] at h
      have hTailOrder : StrictMono (fun k ↦ (@Fin.insertNth n (fun _ ↦ SpaceTime) j (0,r) Z k).2) := by
        intro k l hkl
        simpa only [hF 0, Fin.cons_succ] using hOrder (Fin.succ_lt_succ_iff.mpr hkl)
      have hTailTime (k : Fin (n+1)) : (@Fin.insertNth n (fun _ ↦ SpaceTime) j (0,r) Z k).2 ∈ Ioo v.2 b.2 := by
        have h := hTime k.succ
        rw [hF 0, Fin.cons_succ] at h
        have h' : v.2 < (@Fin.insertNth n (fun _ ↦ SpaceTime) j (0,r) Z k).2 := by
          simpa only [hF 0, Fin.cons_zero, Fin.cons_succ] using hOrder (Fin.succ_pos k)
        exact ⟨h',h.2⟩
      have hJ := ih v j Z hTailOrder hTailTime
      have hE (w : ℝ) : bridgeChain K (n+2) a b (Fin.insertNth j.succ (w,r) z) =
          K a v * bridgeChain K (n+1) v b (Fin.insertNth j (w,r) Z) := by
        have ht : Fin.cons v (Fin.insertNth j (w,r) Z) ∘ Fin.succ = Fin.insertNth j (w,r) Z :=
          funext fun k ↦ Fin.cons_succ _ _ _
        rw [hF, bridgeChain, Fin.cons_zero, ht]
      simp_rw [hE]
      have hM : Measurable (fun w : ℝ ↦ bridgeChain K (n+1) v b (Fin.insertNth j (w,r) Z)) := by
        suffices h : Measurable (fun w : ℝ ↦
            ((), v, b, @Fin.insertNth n (fun _ ↦ SpaceTime) j (w,r) Z)) from
          (measurable_bridgeChain (Ω := Unit) (K := fun _ ↦ K) (hK.comp measurable_snd) _).comp h
        apply measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk _))
        apply Measurable.of_eval
        intro k
        refine Fin.succAboveCases j ?_ (fun l ↦ ?_) k
        · have h0 (w : ℝ) :
              @Fin.insertNth n (fun _ ↦ SpaceTime) j (w,r) Z j = (w,r) :=
            Fin.insertNth_apply_same _ _ _
          simp only [h0]
          change Measurable (fun w : ℝ ↦ (w,r) : ℝ → ℝ × ℝ)
          exact measurable_id.prodMk measurable_const
        · have h0 (w : ℝ) :
              @Fin.insertNth n (fun _ ↦ SpaceTime) j (w,r) Z (j.succAbove l) = Z l :=
            Fin.insertNth_apply_succAbove _ _ _ _
          simpa only [h0] using (measurable_const (a := Z l))
      rw [lintegral_const_mul _ hM, hJ]
      rfl

/-- The normalized bridge laws are consistent under deletion of a single
observation time. -/
theorem map_inhomogeneousBridgeSkeletonLaw_delete {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K))
    (n : ℕ) (a b : SpaceTime) (τ : Fin (n+1) → ℝ)
    (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2)
    (i : Fin (n+1)) :
    (inhomogeneousBridgeSkeletonLaw K a b τ).map (fun x ↦ x ∘ i.succAbove) =
      inhomogeneousBridgeSkeletonLaw K a b (τ ∘ i.succAbove) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i).symm e
  let R (z : Fin (n+1) → ℝ) : Fin n → ℝ := z ∘ i.succAbove
  have hR : Measurable R := Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
  let F := inhomogeneousBridgeDensity K a b τ
  have hF := measurable_inhomogeneousBridgeDensity_section hK a b τ
  have hPair (w : ℝ) (x : Fin n → ℝ) : (fun j ↦ (e.symm (w,x) j,τ j)) =
      @Fin.insertNth n (fun _ ↦ SpaceTime) i (w,τ i) (fun j ↦ (x j,τ (i.succAbove j))) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
    · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
  have hDrop (x : Fin n → ℝ) : (∫⁻ w, F (e.symm (w,x))) =
      inhomogeneousBridgeDensity K a b (τ ∘ i.succAbove) x := by
    simp only [F, inhomogeneousBridgeDensity, div_eq_mul_inv]
    simp_rw [hPair]
    have hTimes (j : Fin (n+1)) :
        (@Fin.insertNth n (fun _ ↦ SpaceTime) i (0,τ i) (fun k ↦ (x k,τ (i.succAbove k))) j).2 = τ j :=
      (congrArg (fun a : Fin (n+1) → SpaceTime ↦ (a j).2) (hPair 0 x)).symm
    have h := lintegral_bridgeChain_insertNth hp hK n a b (τ i) i (fun k ↦ (x k,τ (i.succAbove k)))
      (fun k l hkl ↦ by simpa only [hTimes] using hτ hkl) (fun j ↦ (hTimes j).symm ▸ hbetween j)
    have hm : Measurable (fun w : ℝ ↦ bridgeChain K (n+1) a b
        (Fin.insertNth i (w,τ i) (fun k ↦ (x k,τ (i.succAbove k))))) := by
      simp_rw [← hPair]
      exact ((measurable_bridgeChain (Ω := Unit) (K := fun _ ↦ K) (hK.comp measurable_snd) _).comp
        ((measurable_const (a := ())).prodMk (measurable_const.prodMk (measurable_const.prodMk
          (Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp
            (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).prodMk
            measurable_const)))))
    rw [lintegral_mul_const _ hm, h]
    rfl
  apply Measure.ext
  intro V hV
  rw [Measure.map_apply hR hV, inhomogeneousBridgeSkeletonLaw, inhomogeneousBridgeSkeletonLaw,
    withDensity_apply _ (hV.preimage hR), withDensity_apply _ hV]
  change (∫⁻ z in R ⁻¹' V, F z) = _
  rw [← lintegral_indicator (hV.preimage hR), ← he.lintegral_comp_emb e.symm.measurableEmbedding]
  let G (q : ℝ × (Fin n → ℝ)) := if q.2 ∈ V then F (e.symm q) else 0
  have hG : Measurable G := ((hF.comp e.symm.measurable)).ite
    (hV.preimage measurable_snd) measurable_const
  have hEq : ((R ⁻¹' V).indicator (fun z ↦ F z)) ∘ e.symm = G := by
    funext q
    have h : R (e.symm q) = q.2 := by
      funext j
      simp only [e,R,Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply,Fin.insertNth_apply_succAbove]
    change (R ⁻¹' V).indicator (fun z ↦ F z) (e.symm q) = G q
    by_cases hq : q.2 ∈ V
    · rw [indicator_of_mem (show e.symm q ∈ R ⁻¹' V by change R (e.symm q) ∈ V; rwa [h])]
      exact (ite_eq_left hq).symm
    · rw [indicator_of_notMem (show e.symm q ∉ R ⁻¹' V by change R (e.symm q) ∉ V; rwa [h])]
      exact (ite_eq_right hq).symm
  change lintegral ((volume : Measure ℝ).prod volume)
    (((R ⁻¹' V).indicator (fun z ↦ F z)) ∘ e.symm) = _
  rw [hEq, lintegral_prod_symm' G hG, ← lintegral_indicator hV]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ V
  · simp only [G, ite_eq_left hx, indicator_of_mem hx, hDrop]
  · simp only [G, ite_eq_right hx, indicator_of_notMem hx, lintegral_zero]

/-- Consistency for an arbitrary ordered subsequence of the finitely many
observation times follows by successive deletions. -/
theorem map_inhomogeneousBridgeSkeletonLaw_restrict {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K))
    {m n : ℕ} (a b : SpaceTime) 
    (τ : Fin n → ℝ) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2)
    (k : Fin m → Fin n) (hk : StrictMono k) :
    (inhomogeneousBridgeSkeletonLaw K a b τ).map (fun z ↦ z ∘ k) =
      inhomogeneousBridgeSkeletonLaw K a b (τ ∘ k) := by
  classical
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k hk.injective)
    subst m
    have hId := hk.eq_id
    rw [hId, Function.comp_id]
    exact Measure.map_id
  | succ n ih =>
    by_cases hSame : m = n+1
    · subst m
      rw [hk.eq_id, Function.comp_id]
      exact Measure.map_id
    · have hk' : ¬ Function.Surjective k := by
        intro hs
        apply hSame
        exact le_antisymm (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k hk.injective)
          (by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective k hs)
      have hExist : ∃ i, ∀ j, k j ≠ i := by
        by_contra! hs
        exact hk' hs
      obtain ⟨i,hi⟩ := hExist
      choose l hl using fun j ↦ Fin.exists_succAbove_eq (hi j)
      have hlm : StrictMono l := fun j v hv ↦ (Fin.strictMono_succAbove i).lt_iff_lt.mp (by
        rw [hl j,hl v]
        exact hk hv)
      have hkl : i.succAbove ∘ l = k := funext hl
      have h₁ := map_inhomogeneousBridgeSkeletonLaw_delete hp hK n a b τ hτ hbetween i
      have h₂ := ih (τ ∘ i.succAbove) (hτ.comp (Fin.strictMono_succAbove i))
        (fun j ↦ hbetween (i.succAbove j)) l hlm
      have hR₁ : Measurable (fun z : Fin (n+1) → ℝ ↦ z ∘ i.succAbove) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
      have hR₂ : Measurable (fun z : Fin n → ℝ ↦ z ∘ l) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (l j)
      rw [← h₁, Measure.map_map hR₂ hR₁] at h₂
      simpa only [Function.comp_def, hl] using h₂


/-- The bridge density integrates to one when the endpoint kernel is positive and finite. -/
theorem isProbabilityMeasure_inhomogeneousBridgeSkeletonLaw
    {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K))
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) (hτ : StrictMono τ)
    (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2) (h₀ : K a b ≠ 0) (hTop : K a b ≠ ⊤) :
    IsProbabilityMeasure (inhomogeneousBridgeSkeletonLaw K a b τ) := by
  let k : Fin 0 → Fin n := Fin.elim0
  have hk : StrictMono k := fun i ↦ i.elim0
  have h := congrArg (fun μ : Measure (Fin 0 → ℝ) ↦ μ univ)
    (map_inhomogeneousBridgeSkeletonLaw_restrict hp hK a b τ hτ hbetween k hk)
  rw [Measure.map_apply (Measurable.of_eval fun j : Fin 0 ↦ j.elim0)
      MeasurableSet.univ, preimage_univ] at h
  refine ⟨h.trans ?_⟩
  rw [inhomogeneousBridgeSkeletonLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp [inhomogeneousBridgeDensity, bridgeChain, ENNReal.div_self h₀ hTop]
  change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
  exact Measure.pi_empty_univ _

variable {I : Type*} [LinearOrder I]

@[expose] def inhomogeneousBridgeCoordinates (J : Finset I) : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) (J.orderIsoOfFin rfl).toEquiv

/-- A heat-kernel bridge law on a finite set of dated coordinates. -/
@[expose] def inhomogeneousBridgeFiniteLaw (K : SpaceTime → SpaceTime → ℝ≥0∞) (a b : SpaceTime) (time : I → ℝ)
    (J : Finset I) : Measure (J → ℝ) :=
  (inhomogeneousBridgeSkeletonLaw K a b (fun j ↦ time (J.orderIsoOfFin rfl j).val)).map (inhomogeneousBridgeCoordinates J)

theorem isProbabilityMeasure_inhomogeneousBridgeFiniteLaw {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K)) (a b : SpaceTime)
    (h₀ : K a b ≠ 0) (hTop : K a b ≠ ⊤) (time : I → ℝ) (htime : StrictMono time)
    (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) (J : Finset I) :
    IsProbabilityMeasure (inhomogeneousBridgeFiniteLaw K a b time J) := by
  let t (j : Fin J.card) := time (J.orderIsoOfFin rfl j).val
  let _ : IsProbabilityMeasure (inhomogeneousBridgeSkeletonLaw K a b t) :=
    isProbabilityMeasure_inhomogeneousBridgeSkeletonLaw hp hK a b t
      (htime.comp (J.orderIsoOfFin rfl).strictMono) (fun j ↦ hbetween _) h₀ hTop
  constructor
  change ((inhomogeneousBridgeSkeletonLaw K a b t).map (inhomogeneousBridgeCoordinates J)) univ = 1
  rw [Measure.map_apply (inhomogeneousBridgeCoordinates J).measurable MeasurableSet.univ, preimage_univ, measure_univ]

/-- The bridge laws on finite sets of dates form a projective family. -/
theorem isProjectiveMeasureFamily_inhomogeneousBridgeFiniteLaw {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K))
    (a b : SpaceTime)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) :
    IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) (inhomogeneousBridgeFiniteLaw K a b time) := by
  intro U V hVU
  let eU : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let eV : Fin V.card ≃o V := V.orderIsoOfFin rfl
  let i (v : V) : U := ⟨v.val,hVU v.property⟩
  let k (j : Fin V.card) := eU.symm (i (eV j))
  have hi : StrictMono i := fun _ _ h ↦ h
  have hk : StrictMono k := eU.symm.strictMono.comp (hi.comp eV.strictMono)
  let τ (j : Fin U.card) := time (eU j).val
  have hτ : StrictMono τ := htime.comp eU.strictMono
  have ht : (fun j : Fin V.card ↦ time (eV j).val) = τ ∘ k := by
    funext j
    exact congrArg (fun u : U ↦ time u.val) (eU.apply_symm_apply (i (eV j))).symm
  have hmap := map_inhomogeneousBridgeSkeletonLaw_restrict hp hK a b τ hτ (fun j ↦ hbetween _) k hk
  let f (z : Fin U.card → ℝ) : Fin V.card → ℝ := z ∘ k
  have hf : Measurable f := Measurable.of_eval fun j ↦ measurable_pi_apply (k j)
  have heq : (inhomogeneousBridgeCoordinates V) ∘ f = (Finset.restrict₂ (π := fun _ : I ↦ ℝ) hVU) ∘ (inhomogeneousBridgeCoordinates U) := by
    funext z v
    obtain ⟨j,rfl⟩ := eV.surjective v
    have hV (z : Fin V.card → ℝ) :
        inhomogeneousBridgeCoordinates V z (eV j) = z j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : V ↦ ℝ) (eV.toEquiv) z j
    have hU : inhomogeneousBridgeCoordinates U z (eU (k j)) = z (k j) :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : U ↦ ℝ) (eU.toEquiv) z (k j)
    have hh : eU (k j) = i (eV j) := eU.apply_symm_apply _
    change inhomogeneousBridgeCoordinates V (f z) (eV j) = inhomogeneousBridgeCoordinates U z (i (eV j))
    rw [hV, ← hh, hU]
    rfl
  change (inhomogeneousBridgeSkeletonLaw K a b (fun j ↦ time (eV j).val)).map (inhomogeneousBridgeCoordinates V) =
    ((inhomogeneousBridgeSkeletonLaw K a b τ).map (inhomogeneousBridgeCoordinates U)).map (Finset.restrict₂ (π := fun _ : I ↦ ℝ) hVU)
  have hR : Measurable (Finset.restrict₂ (π := fun _ : I ↦ ℝ) hVU) := Finset.measurable_restrict₂ hVU
  rw [ht, ← hmap, Measure.map_map (inhomogeneousBridgeCoordinates V).measurable hf,
    Measure.map_map hR (inhomogeneousBridgeCoordinates U).measurable, heq]

/-- The finite-time bridge laws extend to a probability measure on paths
indexed by the observation dates, with the prescribed finite marginals. -/
theorem exists_projectiveLimit_inhomogeneousBridgeFiniteLaw {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K))
    (a b : SpaceTime) (h₀ : K a b ≠ 0) (hTop : K a b ≠ ⊤)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) :
    ∃ P : Measure (I → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : I ↦ ℝ) P (inhomogeneousBridgeFiniteLaw K a b time) := by
  let _ (J : Finset I) : IsProbabilityMeasure (inhomogeneousBridgeFiniteLaw K a b time J) :=
    isProbabilityMeasure_inhomogeneousBridgeFiniteLaw hp hK a b h₀ hTop time htime hbetween J
  have h := isProjectiveMeasureFamily_inhomogeneousBridgeFiniteLaw hp hK a b time htime hbetween
  exact ⟨projectiveLimit (inhomogeneousBridgeFiniteLaw K a b time) h,inferInstance,isProjectiveLimit_projectiveLimit h⟩

private theorem map_inhomogeneousBridgeFiniteLaw_orderIso (K : SpaceTime → SpaceTime → ℝ≥0∞) (a b : SpaceTime)
    (time : I → ℝ) (J : Finset I) {n : ℕ} (e : Fin n ≃o J) :
    (inhomogeneousBridgeFiniteLaw K a b time J).map (fun z j ↦ z (e j)) =
      inhomogeneousBridgeSkeletonLaw K a b (fun j ↦ time (e j).val) := by
  have hn : n = J.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e.toEquiv
  subst n
  let e' : Fin J.card ≃o J := J.orderIsoOfFin rfl
  have hE : e = e' := by
    have h := (e'.symm.strictMono.comp e.strictMono).eq_id
    apply DFunLike.ext
    intro j
    exact (e'.apply_symm_apply (e j)).symm.trans (congrArg e' (congrFun h j))
  subst e
  rw [inhomogeneousBridgeFiniteLaw, Measure.map_map (Measurable.of_eval fun j ↦ measurable_pi_apply (e' j))
    (inhomogeneousBridgeCoordinates J).measurable]
  have heq : (fun z : J → ℝ ↦ fun j ↦ z (e' j)) ∘ inhomogeneousBridgeCoordinates J = id := by
    funext z j
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) e'.toEquiv z j
  rw [heq, Measure.map_id]

/-- Any finite ordered list of positions of the bridge path has exactly the
normalized heat-chain density in those coordinates. -/
theorem map_inhomogeneousBridgePathLaw_coordinates {K : SpaceTime → SpaceTime → ℝ≥0∞} (a b : SpaceTime) (time : I → ℝ)
    {P : Measure (I → ℝ)} (hP : IsProjectiveLimit (α := fun _ : I ↦ ℝ) P (inhomogeneousBridgeFiniteLaw K a b time))
    {n : ℕ} (σ : Fin n → I) (hσ : StrictMono σ) :
    P.map (fun x ↦ x ∘ σ) = inhomogeneousBridgeSkeletonLaw K a b (time ∘ σ) := by
  classical
  let J := Finset.univ.image σ
  let g (j : Fin n) : J := ⟨σ j,Finset.mem_image_of_mem σ (Finset.mem_univ j)⟩
  have hg : StrictMono g := fun _ _ h ↦ hσ h
  have hs : Function.Surjective g := by
    intro v
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp v.property
    exact ⟨j,Subtype.ext hj⟩
  let e : Fin n ≃o J := ⟨Equiv.ofBijective g ⟨hg.injective,hs⟩, fun {_ _} ↦ hg.le_iff_le⟩
  have h := map_inhomogeneousBridgeFiniteLaw_orderIso K a b time J e
  have hm : Measurable (fun z : J → ℝ ↦ fun j ↦ z (e j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (e j)
  rw [← hP J, Measure.map_map hm (J.measurable_restrict (X := fun _ : I ↦ ℝ))] at h
  exact h

end HalfSpaceKPZ
