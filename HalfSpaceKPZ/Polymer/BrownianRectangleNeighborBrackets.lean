module

public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicBracket
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostGeodesic
public import HalfSpaceKPZ.Polymer.BrownianMelonRectanglePath
public import HalfSpaceKPZ.Polymer.LandscapeNeighborCouplingIdentification
public import HalfSpaceKPZ.Polymer.LandscapeNeighborWeakBracket

/-! # Neighboring endpoint comparisons for finite Brownian rectangles -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Two strict neighboring increment comparisons locate the entrance clocks
of the two middle geodesics between the specified cut times. Their suffixes
then bracket the middle increment. The comparison holds for every finite
line ensemble and requires no choice of rightmost maximizing path. -/
theorem lineEnsembleLastPassage_middle_bracket_of_neighbor_gaps
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s r₁ r₂ w y z v : ℝ}
    (hs : s ≤ w) (hr₁ : r₁ ≤ w) (hr₂ : r₂ ≤ y)
    (hwy : w ≤ y) (hyz : y ≤ z) (hzv : z ≤ v)
    (hLeft : lineEnsembleLastPassage f base k r₁ y-lineEnsembleLastPassage f base k r₁ w <
      lineEnsembleLastPassage f base (k+l) s y-lineEnsembleLastPassage f base (k+l) s w)
    (hRight : lineEnsembleLastPassage f base (k+l) s v-lineEnsembleLastPassage f base (k+l) s z <
      lineEnsembleLastPassage f base k r₂ v-lineEnsembleLastPassage f base k r₂ z) :
    lineEnsembleLastPassage f base k r₁ z-lineEnsembleLastPassage f base k r₁ y ≤
      lineEnsembleLastPassage f base (k+l) s z-lineEnsembleLastPassage f base (k+l) s y ∧
    lineEnsembleLastPassage f base (k+l) s z-lineEnsembleLastPassage f base (k+l) s y ≤
      lineEnsembleLastPassage f base k r₂ z-lineEnsembleLastPassage f base k r₂ y := by
  obtain ⟨p,hp,hpMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base (k+l) (hs.trans hwy)
  obtain ⟨q,hq,hqMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base (k+l) (hs.trans (hwy.trans hyz))
  have hpIn : r₁ ≤ p ⟨l,by omega⟩ := by
    by_contra! hpIn
    obtain ⟨a,ha,haMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hr₁
    exact hLeft.not_ge (lineEnsembleLastPassage_increment_le_of_ordered_entrance
      f base k l hp ha hpMax haMax hpIn.le hwy)
  have hqIn : q ⟨l,by omega⟩ ≤ r₂ := by
    by_contra! hqIn
    obtain ⟨a,ha,haMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k (hr₂.trans (hyz.trans hzv))
    exact hRight.not_ge (lineEnsembleLastPassage_increment_ge_of_ordered_entrance
      f base k l hq ha hqMax haMax hqIn.le hzv)
  exact lineEnsembleLastPassage_increment_between_entrance_brackets f base k l
    hp hq hpMax hqMax hpIn hqIn hr₂ hyz

/-- A joint weak limit of the actual Brownian rectangle readouts satisfies
the same neighboring-gap bracket as the cold limit of continuum polymers.
Only the finite rank law and exact same-environment rectangle rows are used. -/
theorem landscapeNeighborGapBracketLaw_of_brownianRectangle_weakLimit
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {μ : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    {μs : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hRow : ∀ n (x : ℝ), 0 ≤ x → ∀ᵐ p ∂(μs n).toMeasure,
      ∀ y ≥ standardAiryEdgeBrownianSource x (d n),
        p.2 (x,y) = standardBrownianRectangleEndpointPath x (d n) p.1 y) :
    LandscapeNeighborGapBracketLaw μ.toMeasure Prod.fst Prod.snd := by
  intro a x b _ _ w y z v hwy hyz hzv
  have ha : 0 < (a.val : ℝ) := by exact_mod_cast a.property
  have hb : 0 < (b.val : ℝ) := by exact_mod_cast b.property
  have hx : 0 ≤ (x.val : ℝ) := by exact_mod_cast x.property.le
  have hwy' : (w:ℝ) ≤ y := by exact_mod_cast hwy.le
  have hyz' : (y:ℝ) ≤ z := by exact_mod_cast hyz
  have hzv' : (z:ℝ) ≤ v := by exact_mod_cast hzv.le
  filter_upwards [(tendsto_airySheetLastPassageStart_atBot ha).eventually_le_atBot (w:ℝ),
    (tendsto_airySheetLastPassageStart_atBot hb).eventually_le_atBot (y:ℝ)] with k hr₁ hr₂
  let r₁ := airySheetLastPassageStart a.val k
  let r₂ := airySheetLastPassageStart b.val k
  let L (r u u' : ℝ) (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) :=
    lineEnsembleLastPassage p.1 0 k r u'-lineEnsembleLastPassage p.1 0 k r u
  let D (u u' : ℝ) (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) := landscapeRowIncrement p.2 x.val u u'
  have cL (r u u' : ℝ) : Continuous (L r u u') := by
    apply Continuous.sub
    · exact (continuous_lineEnsembleLastPassage 0 k).comp
        (f := fun p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) ↦ (p.1,(r,u')))
        (continuous_fst.prodMk continuous_const)
    · exact (continuous_lineEnsembleLastPassage 0 k).comp
        (f := fun p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) ↦ (p.1,(r,u)))
        (continuous_fst.prodMk continuous_const)
  have cD (u u' : ℝ) : Continuous (D u u') := by
    have c (v : ℝ) : Continuous (fun p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) ↦ p.2 ((x.val:ℝ),v)) :=
      (continuous_eval_const ((x.val:ℝ),v)).comp continuous_snd
    exact (c u').sub (c u)
  have h := ae_neighbor_bracket_of_weakLimit hμ (fun p ↦ D w y p-L r₁ w y p)
    (fun p ↦ L r₂ z v p-D z v p) (L r₁ y z) (D y z) (L r₂ y z)
    ((cD w y).sub (cL r₁ w y)) ((cL r₂ z v).sub (cD z v)) (cL r₁ y z) (cD y z) (cL r₂ y z)
    (fun δ η hδ hη ↦ ?_)
  · filter_upwards [h] with p hp h₁ h₂
    exact hp (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  · let s (n : ℕ) := standardAiryEdgeBrownianSource x.val (d n)
    have hs : Tendsto s atTop atBot := (tendsto_standardAiryEdgeBrownianSource x.val).comp hd
    filter_upwards [hs.eventually_le_atBot (w:ℝ),hd.eventually_ge_atTop k] with n hn hk
    filter_upwards [hRow n x.val hx] with p hp h₁ h₂
    have hD {u u' : ℝ} (hu : s n ≤ u) (hu' : s n ≤ u') : D u u' p =
        lineEnsembleLastPassage p.1 0 (d n) (s n) u'-lineEnsembleLastPassage p.1 0 (d n) (s n) u := by
      change p.2 (x.val,u')-p.2 (x.val,u) = _
      rw [hp u' hu',hp u hu]
      rw [standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ hu',
        standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ hu]
      ring
    have hY := hn.trans hwy'
    have hZ := hY.trans hyz'
    have hV := hZ.trans hzv'
    change δ < D w y p-L r₁ w y p at h₁
    change δ < L r₂ z v p-D z v p at h₂
    have hl : L r₁ w y p < D w y p := by linarith only [h₁,hδ]
    have hh : D z v p < L r₂ z v p := by linarith only [h₂,hδ]
    rw [hD hn hY,← Nat.add_sub_of_le hk] at hl
    rw [hD hZ hV,← Nat.add_sub_of_le hk] at hh
    have hc := lineEnsembleLastPassage_middle_bracket_of_neighbor_gaps p.1 0 k (d n-k)
      hn hr₁ hr₂ hwy' hyz' hzv' hl hh
    rw [Nat.add_sub_of_le hk,← hD hY hZ] at hc
    change L r₁ y z p-η ≤ D y z p ∧ D y z p ≤ L r₂ y z p+η
    exact ⟨by linarith only [hc.1,hη],by linarith only [hc.2,hη]⟩

end HalfSpaceKPZ.Polymer
