module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Maps.Proper.Basic

/-! # Ties between maximizers at distinct linear tilts -/

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ

/-- All points maximizing a tilted score have the same slope. -/
@[expose] def LinearTiltMaximizersAgree {P K : Type*} (F : P × K → ℝ) (G : K → ℝ)
    (p : P × ℝ) : Prop :=
  ∀ u v : K,
    (∀ z : K, F (p.1,z)+p.2*G z ≤ F (p.1,u)+p.2*G u) →
    (∀ z : K, F (p.1,z)+p.2*G z ≤ F (p.1,v)+p.2*G v) → G u = G v

private theorem countable_maximizerSlopeTies {K : Type*} (f g : K → ℝ) :
    {a : ℝ | ∃ u v : K, g u < g v ∧
      (∀ z, f z+a*g z ≤ f u+a*g u) ∧ (∀ z, f z+a*g z ≤ f v+a*g v)}.Countable := by
  let S := {a : ℝ | ∃ u v : K, g u < g v ∧
    (∀ z, f z+a*g z ≤ f u+a*g u) ∧ (∀ z, f z+a*g z ≤ f v+a*g v)}
  choose u v huv hu hv using fun a : S ↦ a.2
  choose q hqu hqv using fun a : S ↦ exists_rat_btwn (huv a)
  have hOrder (a b : S) (hab : (a:ℝ) < b) : g (v a) ≤ g (u b) := by
    by_contra! h
    have hD := mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)
    have hA := hv a (u b)
    have hB := hu b (v a)
    nlinarith only [hA,hB,hD]
  have hStrict : StrictMono q := fun a b hab ↦
    Rat.cast_lt.mp ((hqv a).trans_le ((hOrder a b hab).trans (hqu b).le))
  exact hStrict.injective.countable

theorem countable_not_linearTiltMaximizersAgree {P K : Type*} (F : P × K → ℝ) (G : K → ℝ)
    (p : P) : {a : ℝ | ¬LinearTiltMaximizersAgree F G (p,a)}.Countable := by
  refine (countable_maximizerSlopeTies (fun w ↦ F (p,w)) G).mono ?_
  intro a ha
  change ¬LinearTiltMaximizersAgree F G (p,a) at ha
  unfold LinearTiltMaximizersAgree at ha
  push Not at ha
  obtain ⟨u,v,hu,hv,hne⟩ := ha
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨u,v,h,hu,hv⟩
  · exact ⟨v,u,h,hv,hu⟩

theorem measurableSet_linearTiltMaximizersAgree {P K : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [TopologicalSpace K] [CompactSpace K] {F : P × K → ℝ} {G : K → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    MeasurableSet (Set.ofPred (LinearTiltMaximizersAgree F G)) := by
  let X := (P × ℝ) × (K × K)
  let score (p : P × ℝ) (z : K) := F (p.1,z)+p.2*G z
  have hScore : Continuous (fun p : (P × ℝ) × K ↦ score p.1 p.2) :=
    (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
      ((continuous_snd.comp continuous_fst).mul (hG.comp continuous_snd))
  let S (n : ℕ) : Set X := {p | 1/((n:ℝ)+1) ≤ G p.2.2-G p.2.1 ∧
    (∀ z, score p.1 z ≤ score p.1 p.2.1) ∧ (∀ z, score p.1 z ≤ score p.1 p.2.2)}
  have hS (n : ℕ) : IsClosed (S n) := by
    have hU : Continuous (fun p : X ↦ score p.1 p.2.1) :=
      hScore.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hV : Continuous (fun p : X ↦ score p.1 p.2.2) :=
      hScore.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hZ (z : K) : Continuous (fun p : X ↦ score p.1 z) :=
      hScore.comp (continuous_fst.prodMk continuous_const)
    have he : S n = {p : X | 1/((n:ℝ)+1) ≤ G p.2.2-G p.2.1} ∩
      ((⋂ z : K, {p : X | score p.1 z ≤ score p.1 p.2.1}) ∩
        ⋂ z : K, {p : X | score p.1 z ≤ score p.1 p.2.2}) := by
      ext p
      simp only [S,mem_inter_iff,mem_iInter,mem_ofPred_eq]
    rw [he]
    exact (isClosed_le continuous_const ((hG.comp (continuous_snd.comp continuous_snd)).sub
      (hG.comp (continuous_fst.comp continuous_snd)))).inter
        ((isClosed_iInter fun z ↦ isClosed_le (hZ z) hU).inter
          (isClosed_iInter fun z ↦ isClosed_le (hZ z) hV))
  have he : (Set.ofPred (LinearTiltMaximizersAgree F G))ᶜ = ⋃ n, Prod.fst '' S n := by
    ext p
    constructor
    · change ¬LinearTiltMaximizersAgree F G p → _
      intro h
      unfold LinearTiltMaximizersAgree at h
      push Not at h
      obtain ⟨u,v,hu,hv,hne⟩ := h
      rcases lt_or_gt_of_ne hne with h|h
      · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact mem_iUnion.mpr ⟨n,(p,u,v),⟨hn.le,hu,hv⟩,rfl⟩
      · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact mem_iUnion.mpr ⟨n,(p,v,u),⟨hn.le,hv,hu⟩,rfl⟩
    · intro h hp
      obtain ⟨n,⟨q,hq,rfl⟩⟩ := mem_iUnion.mp h
      have h := hp q.2.1 q.2.2 hq.2.1 hq.2.2
      have hl : 0 < G q.2.2-G q.2.1 :=
        (by positivity : 0 < 1/((n:ℝ)+1)).trans_le hq.1
      exact (sub_pos.mp hl).ne h
  apply MeasurableSet.of_compl
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (isClosedMap_fst_of_compactSpace _ (hS n)).measurableSet

theorem ae_prod_linearTiltMaximizersAgree {P K : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [TopologicalSpace K] [CompactSpace K] {F : P × K → ℝ} {G : K → ℝ}
    (hF : Continuous F) (hG : Continuous G) (μ : Measure P) (ν : Measure ℝ)
    [SFinite ν] [NullSingletonClass ν] :
    ∀ᵐ p ∂μ.prod ν, LinearTiltMaximizersAgree F G p := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_linearTiltMaximizersAgree hF hG)).mpr
  exact ae_of_all _ fun p ↦ ae_iff.mpr ((countable_not_linearTiltMaximizersAgree F G p).measure_zero ν)

/-- The linear tilts giving two distinct maximizing points on any
specified set are countable. No compactness is needed for this statement. -/
theorem countable_linearTilt_multipleMaximizers (D : Set ℝ) (f : ℝ → ℝ) :
    {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, x < y ∧
      (∀ z ∈ D, f z+d*z ≤ f x+d*x) ∧ (∀ z ∈ D, f z+d*z ≤ f y+d*y)}.Countable := by
  refine (countable_maximizerSlopeTies (fun x : D ↦ f x) (fun x : D ↦ x.val)).mono ?_
  rintro a ⟨x,hx,y,hy,hxy,hxMax,hyMax⟩
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy,fun z ↦ hxMax z z.property,fun z ↦ hyMax z z.property⟩

end HalfSpaceKPZ
