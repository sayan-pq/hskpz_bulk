module

public import HalfSpaceKPZ.Polymer.KPZHardMidpointGrowth
import Mathlib.Order.Disjointed

/-! # Countable pin choices from the observed lower wall -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def exteriorWallValue {m : ℕ} {a : ℝ} {T : ℝ≥0}
    (e : OYSpatialTopBlockExterior m a T) (x : ℝ) : ℝ :=
  if hx : x ∈ OYSpatialOutsideTime a T then (e.1 0).1 ⟨x,hx⟩ else
    (e.1 0).2 ⟨(x-a).toNNReal, by
      have h : x < a+(T:ℝ) := lt_of_not_ge (fun h ↦ hx (Or.inr h))
      exact Real.toNNReal_le_iff_le_coe.mpr (by linarith)⟩

private theorem measurable_exteriorWallValue {m : ℕ} {a : ℝ} {T : ℝ≥0} (x : ℝ) :
    Measurable (fun e : OYSpatialTopBlockExterior m a T ↦ exteriorWallValue e x) := by
  let P (e : OYSpatialTopBlockExterior m a T) := e.1 0
  have mP : Measurable P := (measurable_pi_apply 0).comp measurable_fst
  unfold exteriorWallValue
  split
  · exact (ContinuousMap.measurable_eval _).comp mP.fst
  · exact (ContinuousMap.measurable_eval _).comp mP.snd

private theorem exteriorWallValue_oySpatialTopBlockExterior {m : ℕ} {a : ℝ} {T : ℝ≥0}
    (f : ℕ → C(ℝ,ℝ)) (x : ℝ) : exteriorWallValue (oySpatialTopBlockExterior m a T f) x = f (m+1) x := by
  unfold exteriorWallValue
  split
  · rfl
  next hx =>
    have ha : a < x := lt_of_not_ge (fun h ↦ hx (Or.inl h))
    change f (m+1) (a+((x-a).toNNReal:ℝ)) = _
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ha.le),add_sub_cancel]

private theorem measure_kpzHard_selectedWallPin_midpoint
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hOrdered : ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (m : ℕ) (s t : ℝ) (hst : s < t) {q : ℝ≥0∞} {c : ℝ} (L : ℝ)
    (A : Set (ℚ → ℝ)) (mA : MeasurableSet A)
    (hPin : ∀ f : ℕ → C(ℝ,ℝ), (fun r : ℚ ↦ f (m+1) r) ∈ A → L ≤ f (m+1) s ∧ L ≤ f (m+1) t)
    (hGrowth : ∀ {T : ℝ≥0} (hT : 0 < T)
      (p : BrownianCompactOneLowerParameters m T)
      (_ : StrictAnti p.1.1) (_ : StrictAnti p.1.2)
      (_ : p.2 ⟨0,mem_Iic.mpr zero_le⟩ < p.1.1 (Fin.last m))
      (_ : p.2 ⟨T,le_rfl⟩ < p.1.2 (Fin.last m)),
      L ≤ p.1.1 (Fin.last m) → L ≤ p.1.2 (Fin.last m) →
      q ≤ brownianHardNearestLowerCompactKernel m (√2) hT p
        {f | L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ f 0 ⟨T/2,(div_lt_self hT (by norm_num)).le⟩})
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT)) :
    q * μ.toMeasure {f | (fun r : ℚ ↦ f (m+1) r) ∈ A} ≤
      μ.toMeasure ({f | (fun r : ℚ ↦ f (m+1) r) ∈ A} ∩
        {f | L+c*√((t-s)*((m:ℝ)+1)) ≤ f 0 ((s+t)/2)}) := by
  let T := (t-s).toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  have hT' : (T:ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)
  let E := oySpatialTopBlockExterior m s T
  let I := oySpatialTopBlockWindow m s T
  let K := kpzHardKernel m s hT
  let P (e : OYSpatialTopBlockExterior m s T) :=
    oySpatialPrefixParameters m 0 s T (prefixProductProjection 1 e)
  let Q (e : OYSpatialTopBlockExterior m s T) (r : ℚ) := exteriorWallValue e r
  let U := Q ⁻¹' A
  let a : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let V : Set (Fin (m+1) → C(Iic T,ℝ)) :=
    {w | L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ w 0 a}
  have mE : Measurable E := measurable_oySpatialTopBlockExterior m s T
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow m s T).measurable
  have mQ : Measurable Q := Measurable.of_eval fun r ↦ measurable_exteriorWallValue (r:ℝ)
  have mU : MeasurableSet U := mQ mA
  have mV : MeasurableSet V := measurableSet_le measurable_const
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply 0))
  have hP₀ (f : ℕ → C(ℝ,ℝ)) (i : Fin (m+1)) : (P (E f)).1.1 i = f i.val s := rfl
  have hP₁ (f : ℕ → C(ℝ,ℝ)) (i : Fin (m+1)) : (P (E f)).1.2 i = f i.val t := by
    change f i.val (s+(T:ℝ)) = _
    rw [hT',add_sub_cancel]
  have hWall (f : ℕ → C(ℝ,ℝ)) (u : Iic T) : (P (E f)).2 u = f (m+1) (s+u.val) := rfl
  have hU : E ⁻¹' U = {f | (fun r : ℚ ↦ f (m+1) r) ∈ A} := by
    ext f
    change Q (E f) ∈ A ↔ _
    have hQ : Q (E f) = fun r : ℚ ↦ f (m+1) r := funext fun r ↦ exteriorWallValue_oySpatialTopBlockExterior f r
    rw [hQ]
    rfl
  have hV : I ⁻¹' V = {f | L+c*√((t-s)*((m:ℝ)+1)) ≤ f 0 ((s+t)/2)} := by
    have ha : s+(a.val:ℝ) = (s+t)/2 := by
      change s+(((T/2:ℝ≥0):ℝ)) = _
      push_cast
      rw [hT']
      ring
    ext f
    change (L+c*√((T:ℝ)*((m:ℝ)+1)) ≤ f 0 (s+(a.val:ℝ))) ↔ _
    rw [hT',ha]
    rfl
  rw [← hU,← hV]
  change _ ≤ μ.toMeasure ((fun f ↦ (E f,I f)) ⁻¹' (U ×ˢ V))
  rw [← Measure.map_apply (mE.prodMk mI) (mU.prod mV),hGibbs m s T hT,
    Measure.compProd_apply_prod mU mV,
    setLIntegral_map mU (K.measurable_coe mV) mE,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hOrdered,ae_restrict_mem (mE mU)] with f hf hUf
  have hPins := hPin f (show f ∈ {f | (fun r : ℚ ↦ f (m+1) r) ∈ A} from hU ▸ hUf)
  rw [show K (E f) = brownianHardNearestLowerCompactKernel m (√2) hT (P (E f)) by
    exact (kpzHardKernel_apply_eq_prefix m 0 s hT (E f)).trans
      (kpzHardPrefixKernel_apply m 0 s hT _)]
  refine hGrowth hT (P (E f)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    rw [hP₀,hP₀]
    exact hf s (Fin.val_strictMono hij)
  · intro i j hij
    rw [hP₁,hP₁]
    exact hf t (Fin.val_strictMono hij)
  · rw [hP₀,hWall]
    simp only [NNReal.coe_zero,add_zero]
    exact hf s (Nat.lt_succ_self _)
  · rw [hP₁,hWall]
    change f (m+1) (s+(T:ℝ)) < f m t
    rw [hT',add_sub_cancel]
    exact hf t (Nat.lt_succ_self _)
  · rw [hP₀]
    exact hPins.1.trans (hf s (Nat.lt_succ_self m)).le
  · rw [hP₁]
    exact hPins.2.trans (hf t (Nat.lt_succ_self m)).le

/-- A restored rank is strictly high somewhere in an open observation window. -/
@[expose] def kpzRestoredRankHighWindow (m : ℕ) (b l r : ℝ) : Set (ℕ → C(ℝ,ℝ)) :=
  {f | ∃ x ∈ Ioo l r, b < f m x+x^2}

private theorem exists_rat_of_mem_kpzRestoredRankHighWindow {m : ℕ} {b l r : ℝ}
    (f : ℕ → C(ℝ,ℝ)) (h : f ∈ kpzRestoredRankHighWindow m b l r) :
    ∃ x : ℚ, (x:ℝ) ∈ Ioo l r ∧ b < f m x+(x:ℝ)^2 := by
  let U := Ioo l r ∩ {x : ℝ | b < f m x+x^2}
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨x,hx⟩ := Rat.denseRange_cast.exists_mem_open hU h
  exact ⟨x,hx.1,hx.2⟩

theorem measurableSet_kpzRestoredRankHighWindow (m : ℕ) (b l r : ℝ) :
    MeasurableSet (kpzRestoredRankHighWindow m b l r) := by
  rw [show kpzRestoredRankHighWindow m b l r = ⋃ x : ℚ,
      {f | (x:ℝ) ∈ Ioo l r ∧ b < f m x+(x:ℝ)^2} by
    ext f
    simp only [mem_iUnion,mem_ofPred_eq]
    exact ⟨exists_rat_of_mem_kpzRestoredRankHighWindow f,fun ⟨x,hx,hb⟩ ↦ ⟨x,hx,hb⟩⟩]
  apply MeasurableSet.iUnion
  intro x
  by_cases hx : (x:ℝ) ∈ Ioo l r
  · have hm : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f m x+(x:ℝ)^2) :=
      ((ContinuousMap.measurable_eval (x:ℝ)).comp (measurable_pi_apply m)).add_const _
    simpa only [hx,true_and] using measurableSet_lt measurable_const hm
  · simp [hx]

/-- For two separated observation windows, the two high locations can
be selected using only the lower wall. The deterministic Gibbs identities
then give the same midpoint lower-tail transfer as for fixed pins. -/
theorem exists_kpzRestoredRankHighWindows_bound_of_hardGibbs
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hOrdered : ∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT)) :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (b K D l₁ r₁ l₂ r₂ δ : ℝ), 0 ≤ l₁ → r₂ ≤ D → δ ≤ l₂-r₁ → 0 < δ →
      K < b-D^2+c*√(δ*((m:ℝ)+1)) →
        q * μ.toMeasure (kpzRestoredRankHighWindow (m+1) b l₁ r₁ ∩
          kpzRestoredRankHighWindow (m+1) b l₂ r₂) ≤
        μ.toMeasure (kpzRestoredRankHighWindow 0 K (-1) (D+1)) := by
  obtain ⟨c,hc,q,hq,hq₁,hGrowth⟩ := hardBridgeTopMidpointGrowth
  refine ⟨c,hc,q,hq,hq₁,?_⟩
  filter_upwards [hGrowth] with m hm
  intro b K D l₁ r₁ l₂ r₂ δ hl hr hgap hδ hLift
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℚ × ℚ)
  let s (n : ℕ) := ((g n).1 : ℝ)
  let t (n : ℕ) := ((g n).2 : ℝ)
  let A (n : ℕ) : Set (ℚ → ℝ) := {z | s n ∈ Ioo l₁ r₁ ∧ t n ∈ Ioo l₂ r₂ ∧
    b < z (g n).1+(s n)^2 ∧ b < z (g n).2+(t n)^2}
  let W (f : ℕ → C(ℝ,ℝ)) (r : ℚ) := f (m+1) r
  let U (n : ℕ) := W ⁻¹' disjointed A n
  let V := kpzRestoredRankHighWindow 0 K (-1) (D+1)
  have mA (n : ℕ) : MeasurableSet (A n) := by
    have h₁ : Measurable (fun z : ℚ → ℝ ↦ z (g n).1 + (s n)^2) := (measurable_pi_apply _).add_const _
    have h₂ : Measurable (fun z : ℚ → ℝ ↦ z (g n).2 + (t n)^2) := (measurable_pi_apply _).add_const _
    exact (MeasurableSet.const (s n ∈ Ioo l₁ r₁)).inter ((MeasurableSet.const (t n ∈ Ioo l₂ r₂)).inter
      ((measurableSet_lt measurable_const h₁).inter (measurableSet_lt measurable_const h₂)))
  have mW : Measurable W := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have mU (n : ℕ) : MeasurableSet (U n) := mW (MeasurableSet.disjointed mA n)
  have mV : MeasurableSet V := measurableSet_kpzRestoredRankHighWindow _ _ _ _
  have hDisj : Pairwise fun i j ↦ Disjoint (U i) (U j) :=
    fun i j hij ↦ (disjoint_disjointed A hij).preimage W
  have hDisj' : Pairwise fun i j ↦ Disjoint (U i ∩ V) (U j ∩ V) := fun i j hij ↦
    (hDisj hij).mono inter_subset_left inter_subset_left
  have hCover : (⋃ n, U n) = kpzRestoredRankHighWindow (m+1) b l₁ r₁ ∩
      kpzRestoredRankHighWindow (m+1) b l₂ r₂ := by
    change (⋃ n, W ⁻¹' (disjointed A n)) = _
    rw [← preimage_iUnion,iUnion_disjointed]
    ext f
    simp only [mem_preimage,mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨n,hs,ht,hbs,hbt⟩
      exact ⟨⟨s n,hs,hbs⟩,⟨t n,ht,hbt⟩⟩
    · rintro ⟨hf₁,hf₂⟩
      obtain ⟨x,hx,hbx⟩ := exists_rat_of_mem_kpzRestoredRankHighWindow f hf₁
      obtain ⟨y,hy,hby⟩ := exists_rat_of_mem_kpzRestoredRankHighWindow f hf₂
      obtain ⟨n,hn⟩ := hg (x,y)
      exact ⟨n,by simp only [A,s,t,hn,W,mem_ofPred_eq]; exact ⟨hx,hy,hbx,hby⟩⟩
  have hLocal (n : ℕ) : q * μ.toMeasure (U n) ≤ μ.toMeasure (U n ∩ V) := by
    by_cases hs : s n ∈ Ioo l₁ r₁
    · by_cases ht : t n ∈ Ioo l₂ r₂
      · have hst : δ ≤ t n-s n := by linarith only [hs.2,ht.1,hgap]
        have hst' : s n < t n := sub_pos.mp (hδ.trans_le hst)
        have hS : 0 ≤ s n := hl.trans hs.1.le
        have hT : t n ≤ D := ht.2.le.trans hr
        have hPins (f : ℕ → C(ℝ,ℝ)) (h : W f ∈ disjointed A n) :
            b-D^2 ≤ f (m+1) (s n) ∧ b-D^2 ≤ f (m+1) (t n) := by
          obtain ⟨_,_,hbs,hbt⟩ := disjointed_subset A n h
          have hs' := pow_le_pow_left₀ hS (hst'.le.trans hT) 2
          have ht' := pow_le_pow_left₀ (hS.trans hst'.le) hT 2
          change b < f (m+1) (s n)+(s n)^2 at hbs
          change b < f (m+1) (t n)+(t n)^2 at hbt
          exact ⟨by linarith only [hbs,hs'],by linarith only [hbt,ht']⟩
        have hMid := measure_kpzHard_selectedWallPin_midpoint μ hOrdered m (s n) (t n) hst'
          (q := q) (c := c) (b-D^2) (disjointed A n) (MeasurableSet.disjointed mA n) hPins
          (fun hT P h₁ h₂ h₃ h₄ ↦ hm hT P h₁ h₂ h₃ h₄ (b-D^2)) hGibbs
        refine hMid.trans (measure_mono (inter_subset_inter_right _ ?_))
        intro f hf
        let x := (s n+t n)/2
        have hX : x ∈ Ioo (-1) (D+1) := by
          have hL := hS.trans hst'.le
          have hR := hst'.le.trans hT
          exact ⟨by dsimp [x]; linarith only [hS,hL],by dsimp [x]; linarith only [hT,hR]⟩
        have hSqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hst (by positivity : 0 ≤ (m:ℝ)+1))) hc.le
        change b-D^2+c*√((t n-s n)*((m:ℝ)+1)) ≤ f 0 x at hf
        exact ⟨x,hX,by linarith only [hLift,hSqrt,hf,sq_nonneg x]⟩
      · have hZ : A n = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦ ht hz.2.1
        have hE : U n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
          have hw := disjointed_subset A n hf
          rw [hZ] at hw
          exact hw
        simp [hE]
    · have hZ : A n = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hs hz.1
      have hE : U n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
        have hw := disjointed_subset A n hf
        rw [hZ] at hw
        exact hw
      simp [hE]
  rw [← hCover,measure_iUnion hDisj mU,← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n, μ.toMeasure (U n ∩ V) := tsum_le_tsum hLocal
    _ = μ.toMeasure (⋃ n, U n ∩ V) := (measure_iUnion hDisj' fun n ↦ (mU n).inter mV).symm
    _ ≤ μ.toMeasure V := measure_mono (iUnion_subset fun _ ↦ inter_subset_right)

end HalfSpaceKPZ.Polymer
