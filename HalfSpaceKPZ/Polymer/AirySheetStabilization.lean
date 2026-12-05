module

public import HalfSpaceKPZ.Polymer.AiryGeodesicClockNoAtoms
public import HalfSpaceKPZ.Polymer.AiryGeodesicStabilization
public import HalfSpaceKPZ.Polymer.AiryLastPassageDOV63
public import HalfSpaceKPZ.Polymer.BrownianRectangleCanonicalClockBounds
public import HalfSpaceKPZ.Polymer.BrownianRectangleColumnEnvelope
public import HalfSpaceKPZ.Polymer.BrownianRectangleGeodesicCoupling
public import HalfSpaceKPZ.Polymer.BrownianRectanglePrefixWeakLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Airy sheet stabilization from characteristic rectangle clocks -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The coupled DOV Airy sheet stabilization identity. The sheet is
diagonally stationary, its zero-source row is the canonical Airy top line,
and the characteristic last-passage differences eventually equal its
increments for all positive rational sources and rational endpoint pairs. -/
@[expose] def AirySheetStabilization : Prop :=
  ∃ σ : ProbabilityMeasure C(ℝ × ℝ,ℝ),
    IsParabolicAirySheetLawRelativeTo parabolicAiryRankedPathLaw σ.toMeasure

private theorem airySheetLastPassageStart_normalized {x : ℝ} (hx : 0 < x) (n : ℕ) :
    airySheetLastPassageStart x n / Real.sqrt (((n+1:ℕ):ℝ)) = -(1/Real.sqrt (2*x)) := by
  unfold airySheetLastPassageStart
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < ((n+1:ℕ):ℝ)),
    Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2*x)]

private theorem eventually_airySheetLastPassageStart_between_of_characteristicDirections
    {a x b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) {c d : ℕ → ℝ}
    (hc : AiryGeodesicCharacteristicDirection a c)
    (hd : AiryGeodesicCharacteristicDirection b d) :
    ∀ᶠ n : ℕ in atTop, c (n+1) < airySheetLastPassageStart x n ∧
      airySheetLastPassageStart x n < d (n+1) := by
  have hx := ha.trans hax
  have hDir {s t : ℝ} (hs : 0 < s) (hst : s < t) :
      -(1/Real.sqrt (2*s)) < -(1/Real.sqrt (2*t)) := by
    apply neg_lt_neg
    apply one_div_lt_one_div_of_lt (Real.sqrt_pos_of_pos (by positivity))
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith only [hst])
  have hL := hc.eventually_lt_const (hDir ha hax)
  have hR := hd.eventually_const_lt (hDir hx hxb)
  filter_upwards [hL,hR] with n hnL hnR
  have hs : 0 < Real.sqrt (((n+1:ℕ):ℝ)) := Real.sqrt_pos_of_pos (by positivity)
  rw [← airySheetLastPassageStart_normalized hx n] at hnL hnR
  exact ⟨(div_lt_div_iff_of_pos_right hs).mp hnL,(div_lt_div_iff_of_pos_right hs).mp hnR⟩

private theorem isInfiniteLineEnsembleGeodesic_of_clockLimit
    {f : ℕ → C(ℝ,ℝ)} {y : ℕ → ℝ} {z : ℝ} {C : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hC : Tendsto C atTop (𝓝 c)) (hy : Tendsto y atTop (𝓝 z))
    (hGeo : ∀ n, IsInfiniteLineEnsembleGeodesic f 0 (y n) (C n)) :
    IsInfiniteLineEnsembleGeodesic f 0 z c := by
  have hCoord (k : ℕ) : Tendsto (fun n ↦ C n k) atTop (𝓝 (c k)) := tendsto_pi_nhds.mp hC k
  have hZero : c 0 = z := tendsto_nhds_unique (hCoord 0) (hy.congr fun n ↦ (hGeo n).1.symm)
  have hAnti : Antitone c := fun _ _ hij ↦ le_of_tendsto_of_tendsto (hCoord _) (hCoord _)
    (Eventually.of_forall fun n ↦ (hGeo n).2.1 hij)
  refine ⟨hZero,hAnti,fun k ↦ ⟨⟨fun _ _ hij ↦ hAnti (Nat.sub_le_sub_left hij _),rfl,?_⟩,?_⟩⟩
  · simpa only [lineEnsembleSuffixFromReverse,Fin.val_last,Nat.sub_self] using hZero
  · have hL : Tendsto (fun n ↦ lineEnsembleLastPassage f 0 k (C n (k+1)) (y n)) atTop
        (𝓝 (lineEnsembleLastPassage f 0 k (c (k+1)) z)) :=
      (continuous_lineEnsembleLastPassage 0 k).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds ((hCoord (k+1)).prodMk_nhds hy))
    have hSuffix : Tendsto (fun n ↦ lineEnsembleSuffixFromReverse k (C n)) atTop
        (𝓝 (lineEnsembleSuffixFromReverse k c)) := tendsto_pi_nhds.mpr fun i ↦ hCoord (k+1-i.val)
    have hW : Tendsto (fun n ↦ lineEnsemblePathWeight f 0 k (lineEnsembleSuffixFromReverse k (C n))) atTop
        (𝓝 (lineEnsemblePathWeight f 0 k (lineEnsembleSuffixFromReverse k c))) :=
      (continuous_lineEnsemblePathWeight 0 k).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hSuffix)
    exact tendsto_nhds_unique hL (hW.congr fun n ↦ ((hGeo n).2.2 k).2.symm)

/-- A sequence of targets decreasing to a deterministic time eventually
has its top entrance strictly before the corresponding approaching lower
target. The limiting clock is itself an optimizer, so the no-atom result
applies even when the limiting optimizer was selected by taking right limits. -/
private theorem eventually_topClock_lt_of_rightLimit
    {f : ℕ → C(ℝ,ℝ)} {s : ℝ} {upper lower : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hUpper : Tendsto upper atTop (𝓝 s)) (hLower : Tendsto lower atTop (𝓝 s))
    (hAnti : Antitone C) (hBound : ∀ n, b ≤ C n)
    (hGeo : ∀ n, IsInfiniteLineEnsembleGeodesic f 0 (upper n) (C n))
    (hFar : Tendsto (C 0) atTop atBot)
    (hNoAtom : ∀ c : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f 0 s c →
      (∃ k, c k < s) → c 1 ≠ s) :
    ∀ᶠ n in atTop, C n 1 < lower n := by
  let c (k : ℕ) := ⨅ n : ℕ, C n k
  have hCoord (k : ℕ) : Tendsto (fun n ↦ C n k) atTop (𝓝 (c k)) :=
    tendsto_atTop_ciInf (fun _ _ h ↦ hAnti h k) ⟨b k,by rintro _ ⟨n,rfl⟩; exact hBound n k⟩
  have hC := isInfiniteLineEnsembleGeodesic_of_clockLimit (tendsto_pi_nhds.mpr hCoord) hUpper hGeo
  obtain ⟨k,hk⟩ := (hFar.eventually_lt_atBot s).exists
  have hEarlier : c k < s :=
    (le_of_tendsto (hCoord k) (Eventually.of_forall fun n ↦ hAnti (Nat.zero_le n) k)).trans_lt hk
  have hLt : c 1 < s := ((hC.2.1 (Nat.zero_le 1)).trans_eq hC.1).lt_of_ne (hNoAtom c hC ⟨k,hEarlier⟩)
  obtain ⟨a,hca,has⟩ := exists_between hLt
  filter_upwards [(hCoord 1).eventually_lt_const hca,hLower.eventually_const_lt has] with n hn hn'
  exact hn.trans hn'

/-- The rank-zero clock bounds identify a sheet increment with the top
row whenever the upper endpoint geodesic is already on the top line at
the lower endpoint. -/
private theorem landscapeRowIncrement_eq_zeroSource_of_topClock
    {f : ℕ → C(ℝ,ℝ)} {A : RectangleSheetPaths} {x y z c d : ℝ} (hyz : y ≤ z)
    (hTop : ∀ v : ℝ, A (0,v) = f 0 v) (hc : c ≤ y) (hd : d < y)
    (hLower : lineEnsembleLastPassage f 0 0 c z-lineEnsembleLastPassage f 0 0 c y ≤
      landscapeRowIncrement A x y z)
    (hUpper : d < y → landscapeRowIncrement A x y z ≤
      lineEnsembleLastPassage f 0 0 d z-lineEnsembleLastPassage f 0 0 d y) :
    landscapeRowIncrement A x y z = landscapeRowIncrement A 0 y z := by
  have hU := hUpper hd
  rw [lineEnsembleLastPassage_zero f 0 (hc.trans hyz),lineEnsembleLastPassage_zero f 0 hc] at hLower
  rw [lineEnsembleLastPassage_zero f 0 (hd.le.trans hyz),lineEnsembleLastPassage_zero f 0 hd.le] at hU
  rw [show landscapeRowIncrement A 0 y z = f 0 z-f 0 y by simp only [landscapeRowIncrement,hTop]]
  linarith only [hLower,hU]

private theorem measurableSet_rowIncrement_eq (a b y z : ℝ) :
    MeasurableSet {A : RectangleSheetPaths | landscapeRowIncrement A a y z =
      landscapeRowIncrement A b y z} :=
  (isClosed_eq ((continuous_eval_const (a,z)).sub (continuous_eval_const (a,y)))
    ((continuous_eval_const (b,z)).sub (continuous_eval_const (b,y)))).measurableSet

/-- The sharp characteristic direction of the actual Brownian rectangle
geodesic limits suffices for AIRSTAB. Time reversal transfers a flat
increment at the top row to one across each prescribed rational source. -/
theorem airySheetStabilization_of_brownianRectangle_characteristicDirections
    (hDirection : ∀ (d : ℕ → ℕ), StrictMono d →
      ∀ (ν : ProbabilityMeasure
        ((RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ))),
      Tendsto (fun n ↦ (standardBrownianRectangleJointLaw (d n)).map (fun p ↦ (p,
        fun i : BrownianRectangleRationalQuery ↦ brownianRectangleRightmostClocks
          i.1.val i.2 (d n) p.1))) atTop (𝓝 ν) →
      ∀ᵐ p ∂ν.toMeasure,
        ∀ i : BrownianRectangleRationalQuery, AiryGeodesicCharacteristicDirection i.1.val (p.2 i)) :
    AirySheetStabilization := by
  obtain ⟨u,π,hu,hπ,hRank,_,_⟩ := exists_subseq_standardBrownianRectangleJointLaw
  let s (i : BrownianRectangleRationalQuery) : ℝ := i.1.val
  let t (i : BrownianRectangleRationalQuery) : ℝ := i.2
  have hs (i : BrownianRectangleRationalQuery) : 0 < s i := by
    unfold s
    exact_mod_cast i.1.property
  obtain ⟨v,ν,hv,hν,hProj,hGeo⟩ := exists_subseq_standardBrownianRectangleGeodesicJointLaw
    s t hs hu.tendsto_atTop hπ
  have hπRank : π.toMeasure.map Prod.fst = parabolicAiryRankedPathLaw := by
    rw [← ProbabilityMeasure.toMeasure_map,hRank]
    rfl
  have hProj' : ν.toMeasure.map Prod.fst = π.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map,hProj]
  have hPres : MeasurePreserving Prod.fst ν.toMeasure π.toMeasure := ⟨measurable_fst,hProj'⟩
  have hTop := hPres.quasiMeasurePreserving.ae
    (ae_standardBrownianRectangleJointLaw_limit_zeroSource hu.tendsto_atTop hπ)
  let σ := π.map Prod.snd
  have hπSheet : π.toMeasure.map Prod.snd = σ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
  have hSheet := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ π hπ continuous_snd
  simp_rw [Function.comp_apply,standardBrownianRectangleJointLaw_snd] at hSheet
  have hShift (a : ℝ) : σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure := by
    rw [← hπSheet]
    exact map_airySheetDiagonalShift_of_standardBrownianRectangleJointLaw_tendsto hu.tendsto_atTop hπ a
  have hReverse := map_brownianRectangleSheetReverse_of_standardBrownianRectangleSheetLaw_tendsto
    hu.tendsto_atTop hSheet
  have hSheetPres : MeasurePreserving (Prod.snd ∘ Prod.fst) ν.toMeasure σ.toMeasure := by
    refine ⟨measurable_snd.comp measurable_fst,?_⟩
    rw [← Measure.map_map measurable_snd measurable_fst,hProj',hπSheet]
  have hRankPres : MeasurePreserving (Prod.fst ∘ Prod.fst) ν.toMeasure parabolicAiryRankedPathLaw := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    rw [← Measure.map_map measurable_fst measurable_fst,hProj',hπRank]
  have hOrder := hSheetPres.quasiMeasurePreserving.ae
    (ae_brownianRectangle_orderedIncrements_of_tendsto hu.tendsto_atTop hSheet)
  have hMono := ae_brownianRectangleRightmostClocks_mono_endpoints_of_limit s t (u ∘ v) hν
  have hDir := hDirection (u ∘ v) (hu.comp hv) ν hν
  have hEvent (x : {q : ℚ // 0 < q}) (y z : ℚ) (hyz : y < z) :
      ∀ᵐ p ∂ν.toMeasure, ∀ᶠ n : ℕ in atTop,
        airySheetLastPassageIncrement p.1.1 x.val y z n = landscapeRowIncrement p.1.2 x.val y z := by
    let δ (m : ℕ) : ℚ := x.val / ((m:ℚ)+2)
    have hδ (m : ℕ) : 0 < δ m := div_pos x.property (by positivity)
    have hδx (m : ℕ) : δ m < x.val := by
      apply (div_lt_iff₀ (by positivity : 0 < (m:ℚ)+2)).mpr
      nlinarith only [x.property,mul_nonneg x.property.le (Nat.cast_nonneg m : (0:ℚ) ≤ m)]
    have hδAnti : Antitone δ := fun _ _ h ↦ div_le_div_of_nonneg_left x.property.le
      (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)
    have hδLim : Tendsto (fun m ↦ (δ m:ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h' := (h.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)).const_mul (x.val:ℝ)
      have h'' : Tendsto (fun n : ℕ ↦ (x.val:ℝ)*(1/(((n+1:ℕ):ℝ)+1))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply,id_eq,mul_zero] using h'
      refine h''.congr ?_
      intro m
      dsimp only [δ]
      rw [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_add,Nat.cast_one,
        show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
      exact (div_eq_mul_one_div (x.val:ℝ) ((m:ℝ)+2)).symm
    let a (m : ℕ) : {q : ℚ // 0 < q} := ⟨x.val-δ m,sub_pos.mpr (hδx m)⟩
    let b (m : ℕ) : {q : ℚ // 0 < q} := ⟨x.val+δ m,add_pos x.property (hδ m)⟩
    let e : {q : ℚ // 0 < q} := ⟨z-y,sub_pos.mpr hyz⟩
    let w : ℚ := z-x.val
    let upper (m : ℕ) : ℚ := w+δ m
    let lower (m : ℕ) : ℚ := w-δ m
    have hUpper : Tendsto (fun m ↦ (upper m:ℝ)) atTop (𝓝 (w:ℝ)) := by
      simpa only [upper,Rat.cast_add,add_zero] using tendsto_const_nhds.add hδLim
    have hLower : Tendsto (fun m ↦ (lower m:ℝ)) atTop (𝓝 (w:ℝ)) := by
      simpa only [lower,Rat.cast_sub,sub_zero] using tendsto_const_nhds.sub hδLim
    have hEndpoint (m : ℕ) : (lower m:ℝ) ≤ (upper m:ℝ) := by
      exact_mod_cast (show lower m ≤ upper m from by unfold lower upper; linarith only [hδ m])
    let P (A : RectangleSheetPaths) := ∃ m : ℕ,
      landscapeRowIncrement A e.val (lower m) (upper m) =
        landscapeRowIncrement A 0 (lower m) (upper m)
    have mP : MeasurableSet {A | P A} := by
      simpa only [P,← Set.ofPred_exists] using
        MeasurableSet.iUnion (fun m : ℕ ↦ measurableSet_rowIncrement_eq e.val 0 (lower m) (upper m))
    have hFlat : ∀ᵐ p ∂ν.toMeasure, P p.1.2 := by
      have hNA := hRankPres.quasiMeasurePreserving.ae (ae_airyInfiniteGeodesic_clock_ne_of_earlier (w:ℝ))
      filter_upwards [hNA,hGeo,hTop,hMono,hDir] with p hNA hG hT hM hD
      let C (m : ℕ) := p.2 (e,upper m)
      have hChain : Antitone C := fun i j hij ↦
        hM (e,upper j) (e,upper i) le_rfl (by
          change (upper j:ℝ) ≤ (upper i:ℝ)
          exact_mod_cast (add_le_add_right (hδAnti hij) w))
      have hLo (m : ℕ) : p.2 (e,w) ≤ C m := hM (e,w) (e,upper m) le_rfl (by
        change (w:ℝ) ≤ (upper m:ℝ)
        exact_mod_cast (show w ≤ upper m from le_add_of_nonneg_right (hδ m).le))
      have hEarly := eventually_topClock_lt_of_rightLimit hUpper hLower hChain hLo
        (fun m ↦ hG.1 (e,upper m))
        (tendsto_atBot_of_airyGeodesicCharacteristicDirection (hs (e,upper 0)) (hD (e,upper 0)))
        (fun c hc hFar ↦ hNA 0 w c hc hFar 0)
      obtain ⟨m,hm⟩ := hEarly.exists
      have hLowerPath := hG.1 (e,lower m)
      have hLowerClock : p.2 (e,lower m) 1 ≤ (lower m:ℝ) :=
        (hLowerPath.2.1 (Nat.zero_le 1)).trans_eq hLowerPath.1
      have hBracket := hG.2 (e,lower m) (e,upper m) rfl (hEndpoint m) 0
      exact ⟨m,landscapeRowIncrement_eq_zeroSource_of_topClock (hEndpoint m) hT
        hLowerClock hm hBracket.1 hBracket.2⟩
    have hι : MeasurePreserving (airySheetDiagonalShift (-(z:ℝ)) ∘ brownianRectangleSheetReverse)
        σ.toMeasure σ.toMeasure := by
      refine ⟨(continuous_airySheetDiagonalShift _).measurable.comp
        continuous_brownianRectangleSheetReverse.measurable,?_⟩
      rw [← Measure.map_map (continuous_airySheetDiagonalShift _).measurable
        continuous_brownianRectangleSheetReverse.measurable,hReverse,hShift]
    have hFlat' := (ae_map_iff hSheetPres.measurable.aemeasurable mP).mpr hFlat
    rw [hSheetPres.map_eq] at hFlat'
    have hReversed := (hι.comp hSheetPres).quasiMeasurePreserving.ae hFlat'
    filter_upwards [hReversed,hOrder,hGeo,hDir] with p hp hO hG hD
    change P (airySheetDiagonalShift (-(z:ℝ)) (brownianRectangleSheetReverse p.1.2)) at hp
    obtain ⟨m,hm⟩ := hp
    have hEqual : landscapeRowIncrement p.1.2 (a m).val y z =
        landscapeRowIncrement p.1.2 (b m).val y z := by
      change landscapeRowIncrement (airySheetDiagonalShift (-(z:ℝ))
        (brownianRectangleSheetReverse p.1.2)) e.val (lower m) (upper m) = _ at hm
      simp only [landscapeRowIncrement,airySheetDiagonalShift,brownianRectangleSheetReverse,
        ContinuousMap.comp_apply,ContinuousMap.coe_mk] at hm
      have hE : -(-(z:ℝ)+(e.val:ℝ)) = (y:ℝ) := by simp only [e,Rat.cast_sub]; ring
      have hZ : -(-(z:ℝ)+0) = (z:ℝ) := by ring
      have hA : -(-(z:ℝ)+(upper m:ℝ)) = ((a m).val:ℝ) := by
        simp only [upper,w,a,Rat.cast_add,Rat.cast_sub]; ring
      have hB : -(-(z:ℝ)+(lower m:ℝ)) = ((b m).val:ℝ) := by
        simp only [lower,w,b,Rat.cast_add,Rat.cast_sub]; ring
      rw [hE,hZ,hA,hB] at hm
      unfold landscapeRowIncrement
      linarith only [hm]
    have ha : ((a m).val:ℝ) < (x.val:ℝ) := by
      exact_mod_cast (show (a m).val < x.val from sub_lt_self _ (hδ m))
    have hb : (x.val:ℝ) < ((b m).val:ℝ) := by
      exact_mod_cast (show x.val < (b m).val from lt_add_of_pos_right _ (hδ m))
    have hyz' : (y:ℝ) ≤ (z:ℝ) := by exact_mod_cast hyz.le
    have hCut := eventually_airySheetLastPassageStart_between_of_characteristicDirections
      (hs (a m,z)) ha hb (hD (a m,z)) (hD (b m,y))
    filter_upwards [hCut,(tendsto_airySheetLastPassageStart_atBot (hs (x,y))).eventually_lt_atBot (y:ℝ)]
      with n hn hn'
    have hA := (hG.2 (a m,y) (a m,z) rfl hyz' n).2 (hn.1.trans hn')
    have hB := (hG.2 (b m,y) (b m,z) rfl hyz' n).1
    have hBy := hG.1 (b m,y)
    have hBefore : p.2 (b m,y) (n+1) ≤ (y:ℝ) :=
      (hBy.2.1 (Nat.zero_le (n+1))).trans_eq hBy.1
    have hL := lineEnsembleLastPassage_add_le_ordered p.1.1 0 n hn.1.le hn'.le hyz'
    have hR := lineEnsembleLastPassage_add_le_ordered p.1.1 0 n hn.2.le hBefore hyz'
    have hO₁ := hO ha.le hyz'
    have hO₂ := hO hb.le hyz'
    simp only [landscapeRowIncrement] at hEqual ⊢
    unfold airySheetLastPassageIncrement
    change landscapeRowIncrement p.1.2 (a m).val y z ≤ _ at hA
    change _ ≤ landscapeRowIncrement p.1.2 (b m).val y z at hB
    simp only [landscapeRowIncrement,t] at hA hB
    simp only [Function.comp_apply] at hO₁ hO₂
    linarith only [hA,hB,hL,hR,hEqual,hO₁,hO₂]
  have hAll (x : {q : ℚ // 0 < q}) (y z : ℚ) : ∀ᵐ p ∂ν.toMeasure, ∀ᶠ n in atTop,
      airySheetLastPassageIncrement p.1.1 x.val y z n = landscapeRowIncrement p.1.2 x.val y z := by
    rcases lt_trichotomy y z with h | rfl | h
    · exact hEvent x y z h
    · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [airySheetLastPassageIncrement,landscapeRowIncrement,sub_self]
    · filter_upwards [hEvent x z y h] with p hp
      filter_upwards [hp] with n hn
      simp only [airySheetLastPassageIncrement,landscapeRowIncrement] at hn ⊢
      linarith only [hn]
  refine ⟨σ,hShift,π,hπRank,hπSheet,?_⟩
  rw [← hProj',ae_map_iff measurable_fst.aemeasurable isMeasurableSet_airySheetLastPassagePairs]
  filter_upwards [hTop,ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ae_all_iff.mpr (hAll x y)]
    with p h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Summable characteristic clock errors, with the rectangle size tending
to infinity at each fixed entrance rank, suffice for AIRSTAB. -/
theorem airySheetStabilization_of_summable_brownianRectangle_clock_tails
    (hTail : ∀ (x : {q : ℚ // 0 < q}) (y : ℚ) (ε : ℝ), 0 < ε →
      ∃ B : ℕ → ℝ≥0∞, (∑' k, B k) < ∞ ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        (standardAiryEdgeBrownianMelonLaw n).toMeasure {f |
          ε < dist (brownianRectangleRightmostClocks x.val y n f (k+1) /
            Real.sqrt (((k+1:ℕ):ℝ))) (-(1/Real.sqrt (2*(x.val:ℝ))))} ≤ B k) :
    AirySheetStabilization := by
  refine airySheetStabilization_of_brownianRectangle_characteristicDirections ?_
  intro d hd ν hν
  refine ae_all_iff.mpr fun i ↦ ?_
  let s : ℝ := -(1/Real.sqrt (2*(i.1.val:ℝ)))
  let r (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  let V (k : ℕ) (p : (RectangleRankedPaths × RectangleSheetPaths) × (BrownianRectangleRationalQuery → ℕ → ℝ)) :=
    p.2 i (k+1)/Real.sqrt (((k+1:ℕ):ℝ))
  let Q (n : ℕ) (p : RectangleRankedPaths × RectangleSheetPaths) := (p,
    fun j : BrownianRectangleRationalQuery ↦ brownianRectangleRightmostClocks j.1.val j.2 (d n) p.1)
  have mQ (n : ℕ) : Measurable (Q n) := measurable_id.prodMk
    (Measurable.of_eval fun j ↦ (measurable_brownianRectangleRightmostClocks j.1.val j.2 (d n)).comp measurable_fst)
  have hBound (m : ℕ) : ∀ᵐ p ∂ν.toMeasure, ∀ᶠ k : ℕ in atTop, dist (V k p) s ≤ r m := by
    obtain ⟨B,hB,hTail⟩ := hTail i.1 i.2 (r m) (by unfold r; positivity)
    let E (k : ℕ) := {p | r m < dist (V k p) s}
    have hOpen (k : ℕ) : IsOpen (E k) := by
      apply isOpen_lt continuous_const
      exact ((((continuous_apply (k+1)).comp ((continuous_apply i).comp continuous_snd)).div_const _).dist
        continuous_const)
    have hMass (k : ℕ) : ν.toMeasure (E k) ≤ B k := by
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (hOpen k)).trans ?_
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [hd.tendsto_atTop.eventually (hTail k)] with n hn
      let F : Set RectangleRankedPaths := {f | r m < dist
        (brownianRectangleRightmostClocks i.1.val i.2 (d n) f (k+1)/Real.sqrt (((k+1:ℕ):ℝ))) s}
      have mC : Measurable (fun f : RectangleRankedPaths ↦
          brownianRectangleRightmostClocks i.1.val i.2 (d n) f (k+1)) :=
        (measurable_pi_apply (k+1)).comp (measurable_brownianRectangleRightmostClocks i.1.val i.2 (d n))
      have mD : Measurable (fun v : ℝ ↦ dist (v/Real.sqrt (((k+1:ℕ):ℝ))) s) :=
        ((continuous_id.div_const _).dist continuous_const).measurable
      have mF : MeasurableSet F := measurableSet_lt measurable_const (mD.comp mC)
      change ((standardBrownianRectangleJointLaw (d n)).map (Q n)).toMeasure (E k) ≤ B k
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (mQ n) (hOpen k).measurableSet]
      change (standardBrownianRectangleJointLaw (d n)).toMeasure (Prod.fst ⁻¹' F) ≤ B k
      rw [← Measure.map_apply measurable_fst mF,← ProbabilityMeasure.toMeasure_map,
        standardBrownianRectangleJointLaw_fst]
      exact hn
    have hSum : (∑' k, ν.toMeasure (E k)) ≠ ∞ := ((tsum_le_tsum hMass).trans_lt hB).ne
    exact (ae_eventually_notMem hSum).mono fun _ h ↦ h.mono fun _ h' ↦ le_of_not_gt h'
  filter_upwards [ae_all_iff.mpr hBound] with p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  exact (hp m).mono fun _ hk ↦ hk.trans_lt hm

/-- The fixed-cut prefix limit and the compact Airy last-passage shape
estimate suffice for AIRSTAB via the characteristic entrance-clock bound. -/
theorem airySheetStabilization_of_airyLastPassageShape
    (hWeak : BrownianRectanglePrefixWeakLimits) (hShape : AiryCompactLastPassageShapeTails) :
    AirySheetStabilization := by
  apply airySheetStabilization_of_summable_brownianRectangle_clock_tails
  intro x y ε hε
  have hx : 0 < (x.val:ℝ) := by exact_mod_cast x.property
  exact (brownianRectangle_characteristicClock_summableTail_of_prefixShape
    (brownianRectanglePrefixShapeTails_of_airyLastPassage hWeak hShape) hx y hε).exists_bound

/-- The two upstream DOV inputs for the characteristic clock route to AIRSTAB. -/
theorem airySheetStabilization_of_reversePrefixIdentity_and_airyLastPassageShape
    (hIdentity : BrownianMelonReversePrefixIdentity) (hShape : AiryCompactLastPassageShapeTails) :
    AirySheetStabilization :=
  airySheetStabilization_of_airyLastPassageShape
    (brownianRectanglePrefixWeakLimits_of_reversePrefixIdentity hIdentity) hShape

/-- The compact Airy last-passage shape estimate suffices for AIRSTAB. -/
theorem airySheetStabilization_of_compactAiryLastPassageShape
    (hShape : AiryCompactLastPassageShapeTails) : AirySheetStabilization :=
  airySheetStabilization_of_airyLastPassageShape brownianRectanglePrefixWeakLimits hShape

/-- DOV Theorem 6.3 provides the remaining input to this proof of AIRSTAB. -/
theorem airySheetStabilization_of_dov63 (h : AiryLastPassageDOV63) : AirySheetStabilization :=
  airySheetStabilization_of_compactAiryLastPassageShape (airyCompactLastPassageShapeTails_of_dov63 h)

/-- The ranked Airy law satisfies the coupled Airy sheet stabilization identity. -/
theorem airySheetStabilization : AirySheetStabilization :=
  airySheetStabilization_of_dov63 airyLastPassageDOV63

end HalfSpaceKPZ.Polymer
