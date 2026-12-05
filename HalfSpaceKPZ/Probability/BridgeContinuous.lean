module

public import HalfSpaceKPZ.Probability.BridgePathLaw
public import HalfSpaceKPZ.Probability.BridgeMomentBounds
public import HalfSpaceKPZ.Probability.GridMomentRegularity
import HalfSpaceKPZ.Probability.LocalHolderVersions
import HalfSpaceKPZ.Probability.LpIncrementTails
import Mathlib.Tactic.Positivity

/-! # Continuous heat-kernel bridges -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem bridgePathLaw_increment {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    {P : Measure (Ioo a.2 b.2 → ℝ)}
    (hP : IsProjectiveLimit P (bridgeFiniteLaw p a b (Subtype.val : Ioo a.2 b.2 → ℝ)))
    (H : GaussianKernelBound p (b.2-a.2)) (hpos : 0 < p (b.2-a.2) a.1 b.1)
    {ε : ℝ} (hε : 0 < ε) {x y : Ioo a.2 b.2} (hxy : x < y) (hy : ε ≤ b.2-y.val)
    (m : ℕ) :
    Integrable (fun ω ↦ (ω y - ω x)^(2*m)) P ∧
      (∫ ω, (ω y - ω x)^(2*m) ∂P) ≤
        (H.constant^3 * (√(2*Real.pi*ε))⁻¹ / p (b.2-a.2) a.1 b.1) *
          standardGaussianEvenMoment m * dist x y ^ m := by
  let τ : Fin 2 → Ioo a.2 b.2 := ![x,y]
  have hτ : StrictMono τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ]
  let E (ω : Ioo a.2 b.2 → ℝ) := ω ∘ τ
  have hE : Measurable E := Measurable.of_eval fun j ↦ measurable_pi_apply (τ j)
  have hmap := map_bridgePathLaw_coordinates a b Subtype.val hP τ hτ
  have hdates : Subtype.val ∘ τ = (![x.val,y.val] : Fin 2 → ℝ) := by
    funext j
    fin_cases j <;> rfl
  rw [hdates] at hmap
  let f (v : Fin 2 → ℝ) := (v 1-v 0)^(2*m)
  have hfm : Measurable f := ((measurable_pi_apply 1).sub (measurable_pi_apply 0)).pow_const _
  have hM := integrable_evenPow_bridgeIncrement_le H x.property.1 hxy hε hy hpos m
  have hi : Integrable f (P.map E) := hmap.symm ▸ hM.1
  have hr : dist x y = y.val-x.val := by
    change dist x.val y.val = _
    have hxy' : x.val ≤ y.val := hxy.le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy'), neg_sub]
  refine ⟨hi.comp_measurable hE,?_⟩
  change (∫ ω, f (E ω) ∂P) ≤ _
  rw [← integral_map hE.aemeasurable hfm.aestronglyMeasurable, hmap, hr]
  exact hM.2

/-- The canonical coordinate process of a heat bridge admits a continuous, jointly measurable modification. -/
theorem exists_continuous_bridgeModification {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    {P : Measure (Ioo a.2 b.2 → ℝ)} [IsProbabilityMeasure P]
    (hP : IsProjectiveLimit P (bridgeFiniteLaw p a b (Subtype.val : Ioo a.2 b.2 → ℝ)))
    (H : GaussianKernelBound p (b.2-a.2)) (hpos : 0 < p (b.2-a.2) a.1 b.1) :
    ∃ B : Ioo a.2 b.2 → (Ioo a.2 b.2 → ℝ) → ℝ, Measurable (Function.uncurry B) ∧
      (∀ ω, Continuous (fun u ↦ B u ω)) ∧ ∀ u, (fun ω ↦ ω u) =ᵐ[P] B u := by
  let I := Ioo a.2 b.2
  let X (x : I) (ω : I → ℝ) := ω x
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  let U (n : ℕ) : Set I := {x | ε n < b.2-x.val}
  have hopen (n : ℕ) : IsOpen (U n) :=
    isOpen_lt continuous_const (continuous_const.sub continuous_subtypeVal)
  have hcover (x : I) : ∃ n, x ∈ U n := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr x.property.2)
    exact ⟨n,hn⟩
  have hLocal (n : ℕ) : ∃ Y : U n → (I → ℝ) → ℝ,
      (∀ x, X x.val =ᵐ[P] Y x) ∧
      ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
        dist x y ≤ 1 → dist (Y x ω) (Y y ω) ≤ C * dist x y ^ (1/8:ℝ) := by
    by_cases hU : Nonempty (U n)
    swap
    · exact ⟨fun x ↦ X x.val,fun _ ↦ ae_of_all _ fun _ ↦ rfl,
        ae_of_all _ fun _ ↦ ⟨0,le_rfl,fun x ↦ (hU ⟨x⟩).elim⟩⟩
    let _ := hU
    obtain ⟨K,hK⟩ := exists_nat_gt (max |a.2| |b.2|)
    let f (x : U n) : Fin 1 → ℝ := fun _ ↦ x.val.val
    have hf : Isometry f := (IsometryEquiv.funUnique (ι := Fin 1) (α := ℝ)).symm.isometry.comp
      (isometry_subtypeVal.comp isometry_subtypeVal)
    obtain ⟨grid,pick,hGrid⟩ := exists_geometricGrids_of_isometry f hf K (fun x _ ↦ by
      change |x.val.val| ≤ (K:ℝ)
      have h₁ : x.val.val ≤ (K:ℝ) := x.val.property.2.le.trans
        ((le_abs_self _).trans ((le_max_right _ _).trans hK.le))
      have h₂ : -(K:ℝ) ≤ x.val.val := (neg_le_neg ((le_max_left _ _).trans hK.le)).trans
        ((neg_abs_le _).trans x.val.property.1.le)
      exact abs_le.mpr ⟨h₂,h₁⟩)
    let M := (H.constant^3 * (√(2*Real.pi*ε n))⁻¹ / p (b.2-a.2) a.1 b.1) *
      standardGaussianEvenMoment 4
    have hε : 0 < ε n := by dsimp only [ε]; positivity
    have hM : 0 ≤ M := by
      dsimp only [M]
      exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg H.constant_nonneg _) (by positivity)) hpos.le)
        (standardGaussianEvenMoment_nonneg 4)
    have hordered (x y : U n) (hxy : x.val < y.val) (r : ℝ) (hr : 0 < r) :
        P {ω | r < dist (X x.val ω) (X y.val ω)} ≤
          ENNReal.ofReal (M * dist x y ^ (4:ℝ) / r^(8:ℝ)) := by
      have hy : ε n ≤ b.2-y.val.val := y.property.le
      have hinc := bridgePathLaw_increment hP H hpos hε hxy hy 4
      rw [show r^(8:ℝ) = r^(8:ℕ) from Real.rpow_natCast r 8,
        show dist x y ^ (4:ℝ) = dist x y ^ (4:ℕ) from Real.rpow_natCast _ 4]
      simp_rw [dist_comm (X x.val _) (X y.val _)]
      exact (measure_lt_dist_le_of_integrable_evenPow 4 hinc.1 hr).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hinc.2 (pow_nonneg hr.le _)))
    have hTail : UniformIncrementTail P (fun x : U n ↦ X x.val) M 4 8 := by
      intro x y r hr
      rcases lt_trichotomy x.val y.val with h | h | h
      · exact hordered x y h r hr
      · have he : x = y := Subtype.ext h
        subst y
        simp only [dist_self, not_lt.mpr hr.le, ofPred_false, measure_empty, zero_le]
      · simpa only [dist_comm y x, dist_comm (X y.val _) (X x.val _)] using hordered y x h r hr
    have hdecay : (↑(2^1 : ℕ):ℝ)^2 * (1/2:ℝ)^((4:ℝ)-(1/8:ℝ)*8) < 1 := by norm_num
    exact exists_holder_modification_of_uniformIncrementTail (fun x : U n ↦ X x.val)
      (fun _ ↦ measurable_pi_apply _) hM (by norm_num) (by norm_num) hTail _ _ hdecay grid pick hGrid
  obtain ⟨Y,hY,hYc⟩ := exists_locally_holder_modification_of_open_cover X U hopen hcover
    (by norm_num) hLocal
  have hYm (u : I) : AEMeasurable (Y u) P := (measurable_pi_apply u).aemeasurable.congr (hY u)
  obtain ⟨B,hBm,hBc,hBe⟩ := exists_measurable_continuous_version Y hYm (hYc.mono fun _ h ↦ h.1)
  exact ⟨B,hBm,hBc,fun u ↦ (hY u).trans (hBe.mono fun _ h ↦ h u)⟩

/-- A jointly measurable continuous bridge on the open time interval, with
the heat-kernel bridge laws at every finite ordered list of interior times. -/
theorem exists_continuous_bridge {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    {a b : SpaceTime} (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1) :
    let I := Ioo a.2 b.2
    ∃ (P : Measure (I → ℝ)) (B : ℝ → (I → ℝ) → ℝ), IsProbabilityMeasure P ∧
      Measurable (Function.uncurry B) ∧ (∀ ω, ContinuousOn (fun u ↦ B u ω) I) ∧
      ∀ {n : ℕ} (τ : Fin n → I), StrictMono τ →
        P.map (fun ω j ↦ B (τ j).val ω) = bridgeSkeletonLaw (p := p) a b (Subtype.val ∘ τ) := by
  let I := Ioo a.2 b.2
  obtain ⟨P,hprob,hP⟩ := exists_projectiveLimit_bridgeFiniteLaw H hp hInt a b hab hpos
    (Subtype.val : I → ℝ) (fun _ _ h ↦ h) Subtype.property
  let _ : IsProbabilityMeasure P := hprob
  obtain ⟨B,hBm,hBc,hBe⟩ := exists_continuous_bridgeModification hP (H _) hpos
  let C (u : ℝ) (ω : I → ℝ) := if hu : u ∈ I then B ⟨u,hu⟩ ω else 0
  have hCm : Measurable (Function.uncurry C) := by
    let S : Set (ℝ × (I → ℝ)) := Prod.fst ⁻¹' I
    let _ (q : ℝ × (I → ℝ)) : Decidable (q ∈ S) := inferInstanceAs (Decidable (q.1 ∈ Ioo a.2 b.2))
    let F (q : S) := B ⟨q.val.1,q.property⟩ q.val.2
    have hF : Measurable F := hBm.comp (measurable_subtypeVal.fst.subtype_mk.prodMk measurable_subtypeVal.snd)
    change Measurable (fun q : ℝ × (I → ℝ) ↦ if hu : q ∈ S then B ⟨q.1,hu⟩ q.2 else 0)
    exact hF.dite (g := fun _ ↦ 0) measurable_const (measurableSet_Ioo.preimage measurable_fst)
  refine ⟨P,C,hprob,hCm,fun ω ↦ ?_,fun τ hτ ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hBc ω).congr fun u ↦ ?_
    change B u ω = (if hu : u.val ∈ I then B ⟨u.val,hu⟩ ω else 0)
    rw [dite_eq_left u.property]
  · refine (Measure.map_congr ?_).trans (map_bridgePathLaw_coordinates a b Subtype.val hP τ hτ)
    filter_upwards [ae_all_iff.mpr fun j ↦ hBe (τ j)] with ω hω
    funext j
    change (if hu : (τ j).val ∈ I then B ⟨(τ j).val,hu⟩ ω else 0) = _
    rw [dite_eq_left (τ j).property]
    exact (hω j).symm

end HalfSpaceKPZ
