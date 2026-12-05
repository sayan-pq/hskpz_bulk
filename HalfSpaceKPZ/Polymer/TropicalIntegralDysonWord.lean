module

public import HalfSpaceKPZ.Polymer.TropicalIntegralDysonChart

/-! # Uniform insertion and the exact arbitrary-width Dyson jump chain -/

noncomputable section
public section

open Finset Function

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Uniform conditional expectation in the hidden triangle. -/
@[expose] def dysonFiberMean {m : ℕ} (a : OYParticleConfiguration m)
    (F : IntegralTropicalTriangle m → ℝ) : ℝ :=
  (∑ q ∈ dysonFiber a, F q)/((dysonFiber a).card:ℝ)

/-- Average over the next independent uniform letter. -/
@[expose] def wordStep {m : ℕ} (F : IntegralTropicalTriangle m → ℝ) (q : IntegralTropicalTriangle m) : ℝ :=
  (∑ i : Fin m, F (q.insert i).1)/(m:ℝ)

private theorem sum_wordStep_routed {m : ℕ} (a : OYParticleConfiguration m) (i : Fin m)
    (F : IntegralTropicalTriangle m → ℝ) :
    (∑ p ∈ ((dysonFiber a).product (univ : Finset (Fin m))).filter
        (fun p ↦ (p.1.insert p.2).2=i.rev), F (p.1.insert p.2).1) =
      ∑ q ∈ fiber m (dysonChart (oySuccessorLevels a i)), F q := by
  have he := dysonChart_modify_successor a i
  have hPrev : StrictMono (particleModify (dysonChart (oySuccessorLevels a i)) i.rev 1) := by
    rw [he]
    exact (strictMono_dysonChart_iff _).mpr a.strictMono
  simpa only [routedPairs,he,dysonFiber] using sum_routedPairs _ _ hPrev F

private theorem empty_fiber_of_not_strictMono {m : ℕ} {x : Fin m → ℤ} (h : ¬StrictMono x) :
    fiber m x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hData := mem_fiber_iff.mp ht
  exact h (hData.2.2 ▸ strictMono_rowParticles hData.2.1)

theorem dysonFiber_card_pos {n : ℕ} (a : OYParticleConfiguration (n+1)) :
    0 < ((dysonFiber a).card:ℝ) := by
  rw [dysonFiber_card]
  exact div_pos (oyParticleVandermonde_pos _) (Finset.prod_pos fun _ _ ↦ by positivity)

/-- Conditional on the new visible row, its entire hidden fiber is uniform.
The visible backward operator is the exact arbitrary-width Dyson jump step. -/
theorem dysonFiberMean_wordStep {n : ℕ} (a : OYParticleConfiguration (n+1))
    (F : IntegralTropicalTriangle (n+1) → ℝ) :
    dysonFiberMean a (wordStep F) = oyDysonStep (fun b ↦ dysonFiberMean b F) a := by
  let S := (dysonFiber a).product (univ : Finset (Fin (n+1)))
  let G (p : IntegralTropicalTriangle (n+1) × Fin (n+1)) := F (p.1.insert p.2).1
  let J (p : IntegralTropicalTriangle (n+1) × Fin (n+1)) : Fin (n+1) := (p.1.insert p.2).2.rev
  have hSum : (∑ t ∈ dysonFiber a, ∑ i : Fin (n+1), F (t.insert i).1) = ∑ p ∈ S, G p := by
    exact (Finset.sum_product (s := dysonFiber a) (t := univ) (f := G)).symm
  have hGroup : (∑ p ∈ S, G p) = ∑ i : Fin (n+1), ∑ p ∈ S.filter (fun p ↦ J p=i), G p :=
    (Finset.sum_fiberwise_of_maps_to (t := univ) (g := J) (fun p _ ↦ mem_univ (J p)) G).symm
  unfold dysonFiberMean wordStep
  simp only [← Finset.sum_div,hSum]
  rw [div_div,hGroup,Finset.sum_div,oyDysonStep]
  apply Finset.sum_congr rfl
  intro i _
  have hFilter (p : IntegralTropicalTriangle (n+1) × Fin (n+1)) :
      J p=i ↔ (p.1.insert p.2).2=i.rev := by
    change (p.1.insert p.2).2.rev=i ↔ _
    constructor <;> intro he
    · rw [← he,Fin.rev_rev]
    · rw [he,Fin.rev_rev]
  simp only [hFilter,S,G,sum_wordStep_routed]
  by_cases hi : StrictMono (oySuccessorLevels a i)
  · rw [dite_eq_left hi]
    let b : OYParticleConfiguration (n+1) := ⟨oySuccessorLevels a i,hi⟩
    change (∑ q ∈ dysonFiber b, F q)/(((n+1:ℕ):ℝ)*((dysonFiber a).card:ℝ)) =
      oyParticleVandermonde b/(((n+1:ℕ):ℝ)*oyParticleVandermonde a)*
        ((∑ q ∈ dysonFiber b, F q)/((dysonFiber b).card:ℝ))
    have hProd : (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) ≠ 0 :=
      (Finset.prod_pos fun _ _ ↦ by positivity).ne'
    have hWidth : (((n+1:ℕ):ℝ)) ≠ 0 := by positivity
    rw [dysonFiber_card a,dysonFiber_card b]
    field_simp [(oyParticleVandermonde_pos a).ne',(oyParticleVandermonde_pos b).ne',hProd,hWidth]
  · rw [dite_eq_right hi,empty_fiber_of_not_strictMono (fun h ↦ hi ((strictMono_dysonChart_iff _).mp h)),
      sum_empty,zero_div]

/-- The recorded finite-step law, after any deterministic number of letters. -/
theorem dysonFiberMean_wordStep_iterate {n : ℕ} (count : ℕ) (a : OYParticleConfiguration (n+1))
    (F : IntegralTropicalTriangle (n+1) → ℝ) :
    dysonFiberMean a (wordStep^[count] F) = oyDysonStep^[count] (fun b ↦ dysonFiberMean b F) a := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    rw [iterate_succ_apply',dysonFiberMean_wordStep,iterate_succ_apply']
    congr 1
    exact funext ih

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
