import AggarwalHuang.FiniteRadialQuadrantAssembly
import AggarwalHuang.ThreeParameterJacobian
import Mathlib.Tactic.Abel

/-! # The four native core/annulus arms cover the true phase product measure -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def nativeClosedAnnulusArm (r : ℝ) (f : Bool) : Set ℝ :=
  if f then Icc r (10*r) else Icc (-(10*r)) (-r)

def nativeAnnulusPhaseArmMeasure (R r : ℝ) (J : Set ℝ) (e f : Bool) : Measure ThreeParameterPoint :=
  ((volume : Measure ℝ).restrict (morseSignedOpenInterval R e)).prod
    ((volume.restrict J).prod (volume.restrict (nativeClosedAnnulusArm r f)))

theorem nativeAnnulusMeasure_eq_two_closed_arms {r : ℝ} (hr : 0 < r) :
    (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|})=
      volume.restrict (nativeClosedAnnulusArm r false)+volume.restrict (nativeClosedAnnulusArm r true) := by
  have hUnion : Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|}=
      nativeClosedAnnulusArm r false ∪ nativeClosedAnnulusArm r true := by
    ext q
    simp only [nativeClosedAnnulusArm,Bool.false_eq_true,↓reduceIte,mem_union,mem_inter_iff,mem_Icc,mem_setOf_eq]
    constructor
    · intro hq
      rcases le_abs.mp hq.2 with hp | hn
      · exact Or.inr ⟨hp,hq.1.2⟩
      · exact Or.inl ⟨hq.1.1,by linarith only [hn]⟩
    · rintro (hq | hq)
      · exact ⟨⟨hq.1,by linarith only [hq.2,hr]⟩,
          (show r ≤ -q by linarith only [hq.2]).trans (neg_le_abs q)⟩
      · exact ⟨⟨by linarith only [hq.1,hr],hq.2⟩,hq.1.trans (le_abs_self q)⟩
  have hDisj : Disjoint (nativeClosedAnnulusArm r false) (nativeClosedAnnulusArm r true) := by
    apply disjoint_left.mpr
    intro q hq hp
    change -(10*r) ≤ q ∧ q ≤ -r at hq
    change r ≤ q ∧ q ≤ 10*r at hp
    linarith only [hq.2,hp.1,hr]
  rw [hUnion,Measure.restrict_union hDisj]
  exact measurableSet_Icc

theorem native_annulus_phase_integrable_integral_norm_le_four
    {R r B : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (J : Set ℝ)
    (F : ThreeParameterPoint → ℂ)
    (hI : ∀ e f : Bool,Integrable F (nativeAnnulusPhaseArmMeasure R r J e f))
    (hB : ∀ e f : Bool,(∫ p,‖F p‖ ∂nativeAnnulusPhaseArmMeasure R r J e f) ≤ B) :
    IntegrableOn F (Icc (-R) R ×ˢ (J ×ˢ (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|})))
      threeParameterVolume ∧
      (∫ p in Icc (-R) R ×ˢ (J ×ˢ (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|})),‖F p‖
        ∂threeParameterVolume) ≤ 4*B := by
  let M := fun i : Bool×Bool => nativeAnnulusPhaseArmMeasure R r J i.1 i.2
  have hMeasure : threeParameterVolume.restrict
      (Icc (-R) R ×ˢ (J ×ˢ (Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|})))=
      ∑ i : Bool×Bool,M i := by
    dsimp only [threeParameterVolume]
    rw [←Measure.prod_restrict,←Measure.prod_restrict,localRectangleMeasure_eq_two_signed_intervals hR,
      nativeAnnulusMeasure_eq_two_closed_arms hr]
    simp only [M,nativeAnnulusPhaseArmMeasure,Fintype.sum_prod_type,Fintype.sum_bool,Measure.add_prod,Measure.prod_add]
    abel
  have hMI (i : Bool×Bool) : Integrable F (M i) := hI i.1 i.2
  constructor
  · change Integrable F _
    rw [hMeasure]
    exact integrable_finsetSum_measure.mpr (fun i _ => hMI i)
  · rw [hMeasure,integral_finsetSum_measure (fun i _ => (hMI i).norm)]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Bool×Bool) _ => hB i.1 i.2)
    simpa [M] using h

end
end AggarwalHuang
