module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopIntervalLaw
public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsLineProfile

/-! # Integrated finite-grid comparison on the actual triangular array -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The actual array law gives at least the free pinned probability on
each measurable exterior event. A uniform lower bound for the free
probability can therefore be taken outside the integral. -/
theorem mul_measure_halfSpaceGibbsArray_le_of_freeBridge {T a m : ℕ} (hT : a+m+1 ≤ 2*T) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α)
    {S : Set (GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ)} (mS : MeasurableSet S)
    {A : Set (Fin m → ℝ)} (mA : MeasurableSet A) (hA : IsUpperSet A) (c : ℝ≥0∞)
    (hExterior : ∀ z, (halfSpaceTopIntervalSplit T a m).symm ((halfSpaceTopIntervalSplit T a m z).1,0) ∈ S ↔ z ∈ S)
    (hBound : ∀ z ∈ S, c ≤ zigzagPinnedPrefixLaw θ (triangularLogLineValue T z a 0)
        (triangularLogLineValue T z (a+m+1) 0) a m 0 A) :
    let ν := (environmentLaw θ).map (halfSpaceGibbsArray T θ α)
    c*ν S ≤ ν (S ∩ halfSpaceTopIntervalPath T a m ⁻¹' A) := by
  intro ν
  let I := GRSKTrapezoidLowerIndex (T:ℤ) 0
  let E := {q : I // HalfSpaceTopIntervalExterior T a m q} → ℝ
  let V := {q : I // ¬ HalfSpaceTopIntervalExterior T a m q} → ℝ
  let e := halfSpaceTopIntervalSplit T a m
  let ϕ := halfSpaceTopIntervalCoordinates hT
  let B₀ (u : E) := e.symm (u,(0:V))
  let S' := B₀ ⁻¹' S
  have mS' : MeasurableSet S' := (e.symm.measurable.comp (measurable_id.prodMk measurable_const)) mS
  let ρ := (environmentLaw θ).map (e ∘ halfSpaceGibbsArray T θ α)
  have hρ : ρ = ν.map e := by
    unfold ρ ν
    rw [Measure.map_map e.measurable (measurable_halfSpaceGibbsArray _ _ _)]
  have hS : e ⁻¹' (Prod.fst ⁻¹' S') = S := by
    ext z
    exact hExterior z
  have hS' : ρ.fst S' = ν S := by
    rw [Measure.fst_apply mS',hρ,Measure.map_apply e.measurable (measurable_fst mS'),hS]
  have hEvent : e ⁻¹' (S' ×ˢ (ϕ ⁻¹' A)) = S ∩ halfSpaceTopIntervalPath T a m ⁻¹' A := by
    ext z
    have hp : halfSpaceTopIntervalPath T a m z = ϕ (e z).2 := by
      have h := halfSpaceTopIntervalPath_split hT (e z)
      change halfSpaceTopIntervalPath T a m (e.symm (e z)) = ϕ (e z).2 at h
      rwa [e.symm_apply_apply] at h
    change (B₀ (e z).1 ∈ S ∧ ϕ (e z).2 ∈ A) ↔ z ∈ S ∧ halfSpaceTopIntervalPath T a m z ∈ A
    rw [hExterior z,hp]
  have hWeak := lintegral_halfSpaceGibbsArray_freeBridge_le_intervalEvent hT hθ hα mS' mA hA
  calc
    c*ν S = ∫⁻ _ in S', c ∂ρ.fst := by rw [lintegral_const,Measure.restrict_apply_univ,hS']
    _ ≤ ∫⁻ u in S', zigzagPinnedPrefixLaw θ (triangularLogLineValue T (B₀ u) a 0)
          (triangularLogLineValue T (B₀ u) (a+m+1) 0) a m 0 A ∂ρ.fst := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem mS'] with u hu
      exact hBound (B₀ u) hu
    _ ≤ ρ (S' ×ˢ (ϕ ⁻¹' A)) := hWeak
    _ = _ := by rw [hρ,Measure.map_apply e.measurable (mS'.prod (ϕ.measurable mA)),hEvent]

/-- Applying the same lower bound on a finite disjoint family of
exterior events gives the bound on their union. -/
theorem mul_measure_le_of_finite_exterior_bins {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (B : J → Set Ω) (mB : ∀ j, MeasurableSet (B j))
    (hDisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) {S : Set Ω} (mS : MeasurableSet S) (c : ℝ≥0∞)
    (h : ∀ j, c*μ (B j) ≤ μ (B j∩S)) : c*μ (⋃ j, B j) ≤ μ S := by
  have hDisj' : Pairwise (fun i j ↦ Disjoint (B i∩S) (B j∩S)) := fun i j hij ↦
    (hDisj hij).mono inter_subset_left inter_subset_left
  rw [measure_iUnion hDisj mB,← ENNReal.tsum_mul_left]
  exact (tsum_le_tsum h).trans ((measure_iUnion hDisj' (fun j ↦ (mB j).inter mS)).symm.trans_le
    (measure_mono (iUnion_subset fun _ ↦ inter_subset_right)))

theorem measurable_triangularTopLogAt (T d : ℕ) :
    Measurable (fun z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ ↦ triangularLogLineValue T z d 0) := by
  by_cases h : d+2*0 ≤ 2*T
  · simp only [triangularLogLineValue,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [triangularLogLineValue,dite_eq_right h]
    exact measurable_const

/-- Indices of the observation points inside a pinned interval. -/
@[expose] def halfSpacePinnedGridIndex {l : ℕ} (a b : ℕ) (L : Fin l → ℕ)
    (hL : ∀ i, a < L i ∧ L i < b) (i : Fin l) : Fin (b-a-1) :=
  ⟨L i-a-1,by have := hL i; omega⟩

/-- The survival event on a fixed finite grid, read in the interior
coordinates of a pinned bridge. The normalization is pointwise. -/
@[expose] def halfSpacePinnedGridEvent {l : ℕ} (a b : ℕ) (L : Fin l → ℕ)
    (hL : ∀ i, a < L i ∧ L i < b) (F : ℕ → ℝ → ℝ) (K : ℝ) : Set (Fin (b-a-1) → ℝ) :=
  {v | ∀ i, K ≤ F (L i) (v (halfSpacePinnedGridIndex a b L hL i))}

set_option maxHeartbeats 900000 in
/-- A last hit on a fixed right grid is a union of disjoint exterior
events. Each event uses its own deterministic log-gamma bridge interval. -/
theorem mul_measure_halfSpaceGibbsArray_gridHit_le_survival {T a l r : ℕ} {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (L : Fin l → ℕ) (R : Fin r → ℕ) (hR : StrictMono R)
    (hStart : ∀ j, a < R j) (hEnd : ∀ j, R j ≤ 2*T) (hL : ∀ j i, a < L i ∧ L i < R j)
    (F : ℕ → ℝ → ℝ) (mF : ∀ d, Measurable (F d)) (hF : ∀ d, Monotone (F d))
    (K τ M : ℝ) (c : ℝ≥0∞) (hKτ : K ≤ τ)
    (hBridge : ∀ j u v, τ < F a u → F a u < M → -K < F (R j) v → F (R j) v < M →
      c ≤ zigzagPinnedPrefixLaw θ u v a (R j-a-1) 0 (halfSpacePinnedGridEvent a (R j) L (hL j) F K)) :
    let H (z : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (d : ℕ) := F d (triangularLogLineValue T z d 0)
    let μ := (environmentLaw θ).map (halfSpaceGibbsArray T θ α)
    c*μ {z | τ < H z a ∧ H z a < M ∧ (∀ j, H z (R j) < M) ∧ ∃ j, -K < H z (R j)} ≤
      μ {z | K ≤ H z a ∧ ∀ i, K ≤ H z (L i)} := by
  intro H μ
  let I := GRSKTrapezoidLowerIndex (T:ℤ) 0
  let S : Set (I → ℝ) := {z | K ≤ H z a ∧ ∀ i, K ≤ H z (L i)}
  let B (j : Fin r) : Set (I → ℝ) :=
    {z | (τ < H z a ∧ H z a < M) ∧ (-K < H z (R j) ∧ H z (R j) < M) ∧
      ∀ k, j < k → H z (R k) ≤ -K}
  have mH (d : ℕ) : Measurable (fun z ↦ H z d) := (mF d).comp (measurable_triangularTopLogAt T d)
  have mS : MeasurableSet S := by
    rw [show S = {z : I → ℝ | K ≤ H z a} ∩ (⋂ i, {z : I → ℝ | K ≤ H z (L i)}) by ext z; simp [S]]
    exact (measurableSet_le measurable_const (mH a)).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (mH (L i)))
  have mB (j : Fin r) : MeasurableSet (B j) := by
    have hAfter : {z : I → ℝ | ∀ k, j < k → H z (R k) ≤ -K} =
        ⋂ k : {k : Fin r // j < k}, {z : I → ℝ | H z (R k.val) ≤ -K} := by
      ext z
      simp
    have mAfter : MeasurableSet {z : I → ℝ | ∀ k, j < k → H z (R k) ≤ -K} := by
      rw [hAfter]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le (mH (R k.val)) measurable_const
    exact ((measurableSet_lt measurable_const (mH a)).inter (measurableSet_lt (mH a) measurable_const)).inter
      (((measurableSet_lt measurable_const (mH (R j))).inter (measurableSet_lt (mH (R j)) measurable_const)).inter mAfter)
  have hDisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne hij with ht | ht
    · exact (not_lt_of_ge (hi.2.2 j ht)) hj.2.1.1
    · exact (not_lt_of_ge (hj.2.2 i ht)) hi.2.1.1
  have hBin (j : Fin r) : c*μ (B j) ≤ μ (B j∩S) := by
    let m := R j-a-1
    have hLen : a+m+1 = R j := by dsimp only [m]; have := hStart j; omega
    have hT : a+m+1 ≤ 2*T := hLen.trans_le (hEnd j)
    let A := halfSpacePinnedGridEvent a (R j) L (hL j) F K
    have mA : MeasurableSet A := by
      rw [show A = ⋂ i, {v : Fin m → ℝ | K ≤ F (L i) (v (halfSpacePinnedGridIndex a (R j) L (hL j) i))} by
        ext v
        rw [mem_iInter]
        rfl]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const ((mF _).comp (measurable_pi_apply _))
    have hA : IsUpperSet A := by
      intro v w hvw hv i
      exact (hv i).trans ((hF (L i)) (hvw _))
    let e := halfSpaceTopIntervalSplit T a m
    have hOut (z : I → ℝ) (d : ℕ) (hd : d ≤ a ∨ R j ≤ d) : H (e.symm ((e z).1,0)) d = H z d := by
      have hh := triangularLogLineValue_split_eq_exterior T a m d 0
        (Or.inr (hLen.symm ▸ hd)) (e z).1 0 (e z).2
      change triangularLogLineValue T (e.symm ((e z).1,0)) d 0 =
        triangularLogLineValue T (e.symm (e z)) d 0 at hh
      rw [e.symm_apply_apply] at hh
      exact congrArg (F d) hh
    have hExterior (z : I → ℝ) : e.symm ((e z).1,0) ∈ B j ↔ z ∈ B j := by
      have hRight (k : Fin r) (hk : j < k) := hOut z (R k) (Or.inr ((hR hk).le))
      change (_ ∧ _ ∧ (∀ k, j < k → H (e.symm ((e z).1,0)) (R k) ≤ -K)) ↔
        (_ ∧ _ ∧ (∀ k, j < k → H z (R k) ≤ -K))
      rw [hOut z a (Or.inl le_rfl),hOut z (R j) (Or.inr le_rfl)]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ by rw [hRight k hk]
    have hIncl : B j ∩ (halfSpaceTopIntervalPath T a m ⁻¹' A) = B j ∩ S := by
      ext z
      refine and_congr_right fun hz ↦ ?_
      have hAtStart : K ≤ H z a := hKτ.trans hz.1.1.le
      change (∀ i, K ≤ F (L i) (triangularLogLineValue T z (a+(halfSpacePinnedGridIndex a (R j) L (hL j) i).val+1) 0)) ↔
        K ≤ H z a ∧ ∀ i, K ≤ H z (L i)
      rw [and_iff_right hAtStart]
      apply forall_congr'
      intro i
      have he : a+(halfSpacePinnedGridIndex a (R j) L (hL j) i).val+1 = L i := by
        have := (hL j i).1
        change a+(L i-a-1)+1 = L i
        omega
      rw [he]
    rw [← hIncl]
    apply mul_measure_halfSpaceGibbsArray_le_of_freeBridge hT hθ hα (mB j) mA hA c hExterior
    intro z hz
    rw [hLen]
    exact hBridge j _ _ hz.1.1 hz.1.2 hz.2.1.1 hz.2.1.2
  have hSubset : {z | τ < H z a ∧ H z a < M ∧ (∀ j, H z (R j) < M) ∧ ∃ j, -K < H z (R j)} ⊆ ⋃ j, B j := by
    classical
    intro z hz
    obtain ⟨j,hj⟩ := hz.2.2.2
    let J := Finset.univ.filter (fun k : Fin r ↦ -K < H z (R k))
    have hJ : J.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let k := J.max' hJ
    have hk : -K < H z (R k) := (Finset.mem_filter.mp (Finset.max'_mem J hJ)).2
    refine mem_iUnion.mpr ⟨k,⟨hz.1,hz.2.1⟩,⟨hk,hz.2.2.1 k⟩,?_⟩
    intro j hjk
    by_contra! hj'
    exact (not_le_of_gt hjk) (Finset.le_max' J j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩))
  calc
    _ ≤ c*μ (⋃ j, B j) := by gcongr
    _ ≤ _ := mul_measure_le_of_finite_exterior_bins μ B mB hDisj mS c hBin

end HalfSpaceKPZ.Polymer
