import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ToAdditive
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Data.Finset.Sigma

/-!
The aggregation step of Lou, Lemma 3.6, using the exterior/inside
decomposition of Dauvergne, Proposition 3.1. The finite sigma type indexes
exterior configurations together with compatible interior completions.
-/

namespace HalfSpaceTower

variable {Exterior : Type*} {Interior : Exterior → Type*}
  [Fintype Exterior] [∀ e, Fintype (Interior e)]

/-- The polymer partition function factors over the possible exterior
configurations once a weight-preserving path decomposition is available. -/
theorem partition_eq_sum_exterior {Paths R : Type*} [Fintype Paths] [CommSemiring R]
    (cut : Paths ≃ (Σ e, Interior e)) (weight : Paths → R)
    (outside : Exterior → R) (inside : ∀ e, Interior e → R)
    (hweight : ∀ p, weight p = outside (cut p).1 * inside (cut p).1 (cut p).2) :
    ∑ p, weight p = ∑ e, outside e * ∑ i, inside e i := by
  calc
    ∑ p, weight p = ∑ q : (Σ e, Interior e), outside q.1 * inside q.1 q.2 :=
      Fintype.sum_equiv cut _ _ hweight
    _ = ∑ e, ∑ i, outside e * inside e i := by
      exact Finset.sum_sigma _ _ _
    _ = _ := by simp only [Finset.mul_sum]

/-- The last-passage maximum factors over exterior configurations. The
interior completion types here are inhabited in each feasible exterior. -/
theorem passage_eq_sup_exterior {Paths R : Type*}
    [Fintype Paths] [AddCommMonoid R] [LinearOrder R]
    [CanonicallyOrderedAdd R] [Sub R] [AddLeftReflectLE R] [OrderedSub R]
    [∀ e, Nonempty (Interior e)]
    (cut : Paths ≃ (Σ e, Interior e)) (weight : Paths → R)
    (outside : Exterior → R) (inside : ∀ e, Interior e → R)
    (hweight : ∀ p, weight p = outside (cut p).1 + inside (cut p).1 (cut p).2) :
    Finset.univ.sup weight = Finset.univ.sup
      (fun e => outside e + Finset.univ.sup (inside e)) := by
  classical
  have hcut :
      Finset.univ.sup weight =
        ((Finset.univ : Finset Exterior).sigma (fun e => (Finset.univ : Finset (Interior e)))).sup
          (fun q => outside q.1 + inside q.1 q.2) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro p _
      rw [hweight]
      have hmem : cut p ∈ (Finset.univ : Finset Exterior).sigma
          (fun e => (Finset.univ : Finset (Interior e))) :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      exact Finset.le_sup (f := fun q => outside q.1 + inside q.1 q.2) hmem
    · apply Finset.sup_le
      intro q _
      have hw := Finset.le_sup (s := (Finset.univ : Finset Paths)) (f := weight)
        (Finset.mem_univ (cut.symm q))
      rwa [hweight, cut.apply_symm_apply] at hw
  rw [hcut, Finset.sup_sigma]
  congr 1
  funext e
  exact (Finset.add_sup (Finset.univ_nonempty : (Finset.univ : Finset (Interior e)).Nonempty)
    (inside e) (outside e)).symm

/-- For vertex-disjoint paths, their vertex union records each weight once.
Splitting that union at the anchor splits its polymer weight into two factors. -/
@[to_additive passage_weight_split]
theorem polymer_weight_split {Site R : Type*} [DecidableEq Site] [CommMonoid R]
    (vertices anchor : Finset Site) (M : Site → R) :
    (∏ x ∈ vertices, M x) =
      (∏ x ∈ vertices \ anchor, M x) * (∏ x ∈ vertices ∩ anchor, M x) := by
  have hd : Disjoint (vertices \ anchor) (vertices ∩ anchor) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  rw [← Finset.prod_union hd]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hx : x ∈ anchor <;> simp [hx]

/-- For the disjoint-box case, every candidate path family uses only exterior
weights, so changing weights on the anchor leaves the partition function fixed. -/
@[to_additive sum_path_weights_eq_of_agree_outside]
theorem product_path_weights_eq_of_agree_outside {Site Paths R : Type*}
    [DecidableEq Site] [CommMonoid R] (anchor : Finset Site)
    (vertices : Paths → Finset Site) {M N : Site → R}
    (hdisjoint : ∀ p, Disjoint (vertices p) anchor)
    (hagree : ∀ x ∉ anchor, M x = N x) :
    (fun p => ∏ x ∈ vertices p, M x) = fun p => ∏ x ∈ vertices p, N x := by
  funext p
  exact Finset.prod_congr rfl (fun x hx => hagree x
    (fun ha => (Finset.disjoint_left.mp (hdisjoint p)) hx ha))

#print axioms polymer_weight_split
#print axioms product_path_weights_eq_of_agree_outside
#print axioms partition_eq_sum_exterior
#print axioms passage_eq_sup_exterior

end HalfSpaceTower
