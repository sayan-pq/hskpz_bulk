module

public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteGridParameters
public import HalfSpaceKPZ.Polymer.UnboundPhaseUpperTightness
import Mathlib.Data.Finset.Sort

/-! # The stopped finite right grid on the actual lattice -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 1000000 in
/-- Compare the actual continuum height on every finite window once the
free pinned bridge bound is available for bounded endpoint bins. -/
theorem robinUnboundFiniteGridDomination_of_freeBridgeComparison
    (hFree : UnboundEvenMeshFreeBridgeComparison) : RobinUnboundFiniteGridDomination := by
  intro b t x hb ht₁ hx ht R W mW hW r hr K hK n m right left
  classical
  let u (j : Fin n) := (right j).val
  let v (i : Fin m) := (left i).val
  have hu (j : Fin n) : 0 ≤ u j := zero_le_one.trans (right j).property.1
  have hv (i : Fin m) : 0 ≤ v i := (left i).property.1
  refine measure_unboundWindowGridComparison_of_eventuallyApprox ht hx.le R W mW hW u v hu hv (c := 1/2)
    (by norm_num) ?_
  intro ε hε
  let J := {i : Fin m // 0 < v i}
  let e := Fintype.equivFin J
  let w (i : Fin (Fintype.card J)) := v (e.symm i).val
  have hw (i : Fin (Fintype.card J)) : 0 < w i ∧ w i ≤ (r:ℝ) :=
    ⟨(e.symm i).property,(left (e.symm i).val).property.2⟩
  let sites (i : Option (Fin n)) : ℝ := i.elim 0 u
  have hSites (i : Option (Fin n)) : 0 ≤ x+sites i := by
    cases i with
    | none => exact add_nonneg hx.le le_rfl
    | some j => exact add_nonneg hx.le (hu j)
  obtain ⟨M₀,_,hTail⟩ := exists_uniform_measure_unboundEvenMeshHeight_abs_gt ht sites hSites R
    (show (0:ℝ≥0∞) < ε from ENNReal.coe_pos.mpr hε)
  let M := M₀+1
  have hr' : (r:ℝ) ≤ 1/6 := by exact_mod_cast hr
  have hEndpoints := eventually_all.mpr (fun j : Fin n ↦
    hFree ht₁ hx r.property hr' hK M w hw (u j) (right j).property)
  have hStart := eventually_all.mpr (fun j : Fin n ↦ eventually_unboundEvenMeshOffset_lt ht
    (u := 0) (v := u j) (add_nonneg hx.le le_rfl) (add_nonneg hx.le (hu j))
      (zero_lt_one.trans_le (right j).property.1))
  have hLeft := eventually_all.mpr (fun i : Fin (Fintype.card J) ↦ eventually_unboundEvenMeshOffset_lt ht
    (u := 0) (v := w i) (add_nonneg hx.le le_rfl) (add_nonneg hx.le (hw i).1.le) (hw i).1)
  have hInside := eventually_all.mpr (fun j : Fin n ↦ eventually_all.mpr (fun i : Fin (Fintype.card J) ↦
    eventually_unboundEvenMeshOffset_lt ht (add_nonneg hx.le (hw i).1.le) (add_nonneg hx.le (hu j))
      (lt_of_le_of_lt (hw i).2 (lt_of_le_of_lt hr' (lt_of_lt_of_le (by norm_num) (right j).property.1)))))
  have hReachRight := eventually_all.mpr (fun j : Fin n ↦ eventually_unboundEvenMeshOffset_le ht x (u j))
  have hReachLeft := eventually_all.mpr (fun i : Fin m ↦ eventually_unboundEvenMeshOffset_le ht x (v i))
  have hθ := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop b
  filter_upwards [eventually_gt_atTop (0:ℕ),hθ,hEndpoints,hStart,hLeft,hInside,hReachRight,hReachLeft,
    eventually_unboundEvenMeshOffset_le ht x 0] with N hN hθ hEndpoints hStart hLeft hInside hReachRight hReachLeft hReachStart
  let T := ⌊t*N/2⌋₊
  let θ := latticeTheta N
  have hθpos : 0 < θ := by dsimp [θ,latticeTheta]; positivity
  have hα : 0 < θ+(-b) := by
    change b < sqrt (N:ℝ) at hθ
    dsimp [θ,latticeTheta]
    linarith
  let F := unboundLatticeHeightAffine N t x
  let off := unboundEvenMeshOffset N t x
  let a := off 0
  let L (i : Fin (Fintype.card J)) := off (w i)
  let R₀ (j : Fin n) := off (u j)
  let I := (Finset.univ : Finset (Fin n)).image R₀
  let Q := I.orderEmbOfFin rfl
  have hOrig (j : Fin I.card) : ∃ k : Fin n, R₀ k = Q j := by
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (I.orderEmbOfFin_mem rfl j)
    exact ⟨k,hk⟩
  have hSort (k : Fin n) : ∃ j : Fin I.card, Q j = R₀ k := by
    have hmem : R₀ k ∈ I := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    change R₀ k ∈ (I : Set ℕ) at hmem
    rw [← Finset.range_orderEmbOfFin I rfl] at hmem
    exact hmem
  have hR (j : Fin I.card) : a < Q j ∧ Q j ≤ 2*T ∧ ∀ i, a < L i ∧ L i < Q j := by
    obtain ⟨k,hk⟩ := hOrig j
    rw [← hk]
    exact ⟨hStart k,hReachRight k,fun i ↦ ⟨hLeft i,hInside k i⟩⟩
  have hBridge (j : Fin I.card) (p q : ℝ) (hp : 2*K < F a p) (hpM : F a p < M)
      (hq : -K < F (Q j) q) (hqM : F (Q j) q < M) :
      (1/2:ℝ≥0∞) ≤ zigzagPinnedPrefixLaw θ p q a (Q j-a-1) 0
        (halfSpacePinnedGridEvent a (Q j) L (hR j).2.2 F K) := by
    obtain ⟨k,hk⟩ := hOrig j
    have hq' : -K < F (R₀ k) q := hk.symm ▸ hq
    have hqM' : F (R₀ k) q < M := hk.symm ▸ hqM
    have h := hEndpoints k (fun i ↦ ⟨hLeft i,hInside k i⟩) p q hp hpM hq' hqM'
    change (1/2:ℝ≥0∞) ≤ zigzagPinnedPrefixLaw θ p q a (R₀ k-a-1) 0
      (halfSpacePinnedGridEvent a (R₀ k) L (fun i ↦ ⟨hLeft i,hInside k i⟩) F K) at h
    have hMove (d : ℕ) (hd : R₀ k = d) (hl : ∀ i, a < L i ∧ L i < d) :
        (1/2:ℝ≥0∞) ≤ zigzagPinnedPrefixLaw θ p q a (d-a-1) 0
          (halfSpacePinnedGridEvent a d L hl F K) := by
      subst d
      exact h
    exact hMove (Q j) hk (hR j).2.2
  let Z := GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ
  let Arr := halfSpaceGibbsArray T θ (-b)
  let H (z : Z) (d : ℕ) := F d (triangularLogLineValue T z d 0)
  let U (y : ℝ) := unboundEvenMeshHeight N b t x y
  let ν := environmentLaw θ
  let A : Set Environment := {ω | ∃ j, -K < U (u j) ω} ∩ {ω | 2*K < U 0 ω}
  let C : Set Environment := {ω | U 0 ω < M ∧ ∀ j, U (u j) ω < M}
  let S : Set Environment := {ω | ∀ i, K ≤ U (v i) ω}
  let A' : Set Z :=
    {z | 2*K < H z a ∧ H z a < M ∧ (∀ j, H z (Q j) < M) ∧ ∃ j, -K < H z (Q j)}
  let S' : Set Z := {z | K ≤ H z a ∧ ∀ i, K ≤ H z (L i)}
  have hEq (y : ℝ) (hy : off y ≤ 2*T) (ω : Environment) : U y ω = H (Arr ω) (off y) :=
    unboundEvenMeshHeight_eq_latticeGridHeight hN b t x y hy ω
  have mH (d : ℕ) : Measurable (fun z ↦ H z d) :=
    (measurable_unboundLatticeHeightAffine N t x d).comp (measurable_triangularTopLogAt T d)
  have mA' : MeasurableSet A' := by
    have mCap : MeasurableSet {z : Z | ∀ j, H z (Q j) < M} := by
      rw [show {z : Z | ∀ j, H z (Q j) < M} = ⋂ j, {z : Z | H z (Q j) < M} by ext z; simp]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt (mH (Q j)) measurable_const
    have mHit : MeasurableSet {z : Z | ∃ j, -K < H z (Q j)} := by
      rw [show {z : Z | ∃ j, -K < H z (Q j)} = ⋃ j, {z : Z | -K < H z (Q j)} by ext z; simp]
      exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const (mH (Q j))
    exact (measurableSet_lt measurable_const (mH a)).inter
      ((measurableSet_lt (mH a) measurable_const).inter (mCap.inter mHit))
  have mS' : MeasurableSet S' := by
    have mLeft : MeasurableSet {z : Z | ∀ i, K ≤ H z (L i)} := by
      rw [show {z : Z | ∀ i, K ≤ H z (L i)} = ⋂ i, {z : Z | K ≤ H z (L i)} by ext z; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (mH (L i))
    exact (measurableSet_le measurable_const (mH a)).inter mLeft
  have hSubA : A ∩ C ⊆ Arr ⁻¹' A' := by
    rintro ω ⟨⟨⟨k,hk⟩,hStart⟩,⟨hCap,hRight⟩⟩
    obtain ⟨j,hj⟩ := hSort k
    refine ⟨?_,?_,?_,⟨j,?_⟩⟩
    · rwa [← hEq 0 hReachStart ω]
    · rwa [← hEq 0 hReachStart ω]
    · intro i
      obtain ⟨k',hk'⟩ := hOrig i
      rw [← hk',← hEq (u k') (hReachRight k') ω]
      exact hRight k'
    · rwa [hj,← hEq (u k) (hReachRight k) ω]
  have hSubS : Arr ⁻¹' S' ⊆ S := by
    rintro ω ⟨hAtStart,hAtLeft⟩ i
    by_cases hi : 0 < v i
    · have hi' := hAtLeft (e ⟨i,hi⟩)
      change K ≤ H (Arr ω) (off (v (e.symm (e ⟨i,hi⟩)).val)) at hi'
      rw [e.symm_apply_apply,← hEq (v i) (hReachLeft i) ω] at hi'
      exact hi'
    · have hi₀ : v i = 0 := le_antisymm (le_of_not_gt hi) (hv i)
      change K ≤ U (v i) ω
      rw [hi₀,hEq 0 hReachStart ω]
      exact hAtStart
  have hArray : (1/2:ℝ≥0∞)*(ν.map Arr) A' ≤ (ν.map Arr) S' :=
    mul_measure_halfSpaceGibbsArray_gridHit_le_survival hθpos hα L Q Q.strictMono
      (fun j ↦ (hR j).1) (fun j ↦ (hR j).2.1) (fun j ↦ (hR j).2.2)
      F (measurable_unboundLatticeHeightAffine N t x) (monotone_unboundLatticeHeightAffine N ht x)
      K (2*K) M (1/2) (by linarith) hBridge
  have hAC : (1/2:ℝ≥0∞)*ν (A∩C) ≤ ν S := by
    rw [Measure.map_apply (measurable_halfSpaceGibbsArray _ _ _) mA',
      Measure.map_apply (measurable_halfSpaceGibbsArray _ _ _) mS'] at hArray
    exact (show (1/2:ℝ≥0∞)*ν (A∩C) ≤ (1/2)*ν (Arr ⁻¹' A') by gcongr).trans
      (hArray.trans (measure_mono hSubS))
  have hC : ν Cᶜ ≤ ε := by
    refine (measure_mono (t := {ω | ∃ i, M₀ < |U (sites i) ω|}) ?_).trans (hTail N)
    intro ω hω
    change ¬ (U 0 ω < M ∧ ∀ j, U (u j) ω < M) at hω
    push Not at hω
    by_cases hStart : U 0 ω < M
    · obtain ⟨j,hj⟩ := hω hStart
      exact ⟨some j,(lt_add_one M₀).trans_le (hj.trans (le_abs_self _))⟩
    · exact ⟨none,(lt_add_one M₀).trans_le ((le_of_not_gt hStart).trans (le_abs_self _))⟩
  change (1/2:ℝ≥0∞)*ν A ≤ ν S+ε
  have hCover : A ⊆ (A∩C) ∪ Cᶜ := fun ω hω ↦ if h : ω ∈ C then Or.inl ⟨hω,h⟩ else Or.inr h
  calc
    _ ≤ (1/2:ℝ≥0∞)*(ν (A∩C)+ν Cᶜ) := by gcongr; exact (measure_mono hCover).trans (measure_union_le _ _)
    _ = (1/2:ℝ≥0∞)*ν (A∩C)+(1/2)*ν Cᶜ := by rw [mul_add]
    _ ≤ ν S+ε := add_le_add hAC ((show (1/2:ℝ≥0∞)*ν Cᶜ ≤ 1*ν Cᶜ by gcongr; norm_num).trans
      (by simpa using hC))

end HalfSpaceKPZ.Polymer
