import AggarwalHuang.SmallSupportDysonSimultaneous
import AggarwalHuang.LogSquareTailAllDimensions

/-!
# The simultaneous gap estimate of Lemma 4.24

The canonical Hermitian Brownian eigenvalue law is evaluated over its
full continuous path.  The constant controls the initial width and
the logarithmic-square failure bound, simultaneously over the paper's
time interval and the upper half of the ranks, in every dimension.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem smallSupport_dysonGap_lemma424 {B : ℝ} (hB : 1 < B) :
    ∃ κ > (0:ℝ),∀ m : ℕ,∀ x : closedChamber (m+1),
      x.val (Fin.last m)-x.val 0 < κ*onScaleTime (m+1)^2 →
      hermitianBrownianEigenMeasure (B*onScaleTime (m+1)) x
        (spectralPathGapFailure (m+1) B⁻¹ B 25 ((Real.log (criticalCount m))^20)) ≤
        ENNReal.ofReal (κ⁻¹*Real.exp (-κ*(Real.log (criticalCount m))^2)) := by
  obtain ⟨c,hc,hTail⟩ := exists_smallSupport_dysonGap_simultaneous_eventually hB
  let I (m : ℕ) := ℝ × closedChamber (m+1)
  let H (m : ℕ) (p : I m) := ∀ i,|p.2.val i-p.1| ≤ onScaleTime (m+1)^2/(200*Real.sqrt (2*B))
  let P (m : ℕ) (p : I m) := hermitianBrownianEigenMeasure (B*onScaleTime (m+1)) p.2
    (spectralPathGapFailure (m+1) B⁻¹ B 25 ((Real.log (criticalCount m))^20))
  have hP : ∀ m p,H m p → P m p ≤ 1 := by
    intro m p _hp
    exact prob_le_one
  have hTail' : ∀ᶠ m : ℕ in atTop,∀ p,H m p → P m p ≤
      ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log ((m:ℝ)+1))^2)) := by
    filter_upwards [hTail] with m hm
    intro p hp
    simpa only [P,criticalCount] using hm p.1 p.2 hp
  obtain ⟨C,hC,hAll⟩ := exists_all_dimension_logSquare_bound_on_of_eventually P H hP
    (inv_nonneg.mpr hc.le) hc hTail'
  let ρ := 1/(100*Real.sqrt (2*B))
  let κ := min ρ (min c C⁻¹)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hκ : 0 < κ := lt_min hρ (lt_min hc (inv_pos.mpr hC))
  have hκρ : κ ≤ ρ := min_le_left _ _
  have hκc : κ ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ C⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hPref : C ≤ κ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hκ hκC
  refine ⟨κ,hκ,?_⟩
  intro m x hx
  let b := (x.val 0+x.val (Fin.last m))/2
  have hWidth : x.val (Fin.last m)-x.val 0 ≤
      2*(onScaleTime (m+1)^2/(200*Real.sqrt (2*B))) := by
    refine hx.le.trans ((mul_le_mul_of_nonneg_right hκρ (sq_nonneg _)).trans_eq ?_)
    dsimp only [ρ]
    ring
  have hSource : H m (b,x) := by
    intro i
    change |x.val i-b| ≤ onScaleTime (m+1)^2/(200*Real.sqrt (2*B))
    have hLow := x.property (Fin.zero_le i)
    have hHigh := x.property (Fin.le_last i)
    dsimp only [b]
    rw [abs_le]
    constructor <;> nlinarith only [hLow,hHigh,hWidth]
  have h := hAll m (b,x) hSource
  change _ ≤ ENNReal.ofReal (C*Real.exp (-c*(Real.log ((m:ℝ)+1))^2)) at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [criticalCount]
  apply mul_le_mul hPref _ (Real.exp_nonneg _) (inv_nonneg.mpr hκ.le)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hκc) (sq_nonneg _))

def dysonPaperObservationTime {B t : ℝ} (hB : 0 < B) (ht : t ∈ Icc B⁻¹ B) : UnitTime :=
  ⟨t/B,div_nonneg ((inv_pos.mpr hB).trans_le ht.1).le hB.le,(div_le_one hB).mpr ht.2⟩

theorem spectralPathGapFailure_iff_paper_times {n : ℕ} {B : ℝ} (hB : 0 < B)
    (R η : ℝ) (p : VectorUnitPath n) :
    p ∈ spectralPathGapFailure n B⁻¹ B R η ↔
      ∃ (t : ℝ) (ht : t ∈ Icc B⁻¹ B),
        p (dysonPaperObservationTime hB ht) ∈ spectralAbsoluteGapFailure n (R*Real.sqrt t) η := by
  constructor
  · rintro ⟨u,hu,hFail⟩
    have ht : B*(u:ℝ) ∈ Icc B⁻¹ B :=
      ⟨hu,mul_le_of_le_one_right hB.le u.property.2⟩
    refine ⟨B*(u:ℝ),ht,?_⟩
    have hTime : dysonPaperObservationTime hB ht=u := by
      apply Subtype.ext
      change (B*(u:ℝ))/B=(u:ℝ)
      field_simp
    rw [hTime]
    exact hFail
  · rintro ⟨t,ht,hFail⟩
    let u := dysonPaperObservationTime hB ht
    have hTime : B*(u:ℝ)=t := by change B*(t/B)=t; field_simp
    refine ⟨u,?_,?_⟩
    · rw [hTime]
      exact ht.1
    · rw [hTime]
      exact hFail

end
end AggarwalHuang
