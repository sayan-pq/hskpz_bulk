module

public import HalfSpaceKPZ.Polymer.TropicalIntegralTriangleFiber
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! # The uniform hidden fiber under one-letter transitions -/

noncomputable section
public section

open Finset

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Modify a single particle coordinate. A new box decreases that coordinate. -/
@[expose] def particleModify {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (d : ℤ) (j : Fin n) : ℤ :=
  if j = i then x j+d else x j

@[simp] theorem particleModify_same {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (d : ℤ) :
    particleModify x i d i = x i+d := by simp [particleModify]

@[simp] theorem particleModify_of_ne {n : ℕ} (x : Fin n → ℤ) {i j : Fin n} (h : j ≠ i) (d : ℤ) :
    particleModify x i d j = x j := by simp [particleModify,h]

theorem rowParticles_modify {n : ℕ} (r : ℕ → ℤ) (k : Fin n) (d : ℤ) :
    rowParticles n (integralRowModify r k.val d) = particleModify (rowParticles n r) k (-d) := by
  funext j
  by_cases hj : j = k
  · subst j
    simp only [rowParticles,integralRowModify_same,particleModify_same]
    omega
  · rw [particleModify_of_ne _ hj]
    simp only [rowParticles,integralRowModify_of_ne _ (fun h ↦ hj (Fin.ext h))]

private theorem particleModify_add_sub_one {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    particleModify (particleModify x k 1) k (-1) = x := by
  funext j
  by_cases hj : j = k
  · subst j
    simp only [particleModify_same]
    omega
  · simp [hj]

private theorem removable_of_strictMono_preceding {n : ℕ} {x : Fin n → ℤ}
    {t : IntegralTropicalTriangle n} {k : Fin n} (ht : rowParticles n t.upper = x)
    (hPrev : StrictMono (particleModify x k 1)) :
    k.val+1 < n → t.upper (k.val+1) < t.upper k.val := by
  intro hk
  let j : Fin n := ⟨k.val+1,hk⟩
  have hkj : k < j := by
    change k.val < k.val+1
    omega
  have h := hPrev hkj
  rw [particleModify_same,particleModify_of_ne _ hkj.ne',← ht] at h
  change (k.val:ℤ)-t.upper k.val+1 < ((k.val+1:ℕ):ℤ)-t.upper (k.val+1) at h
  omega

/-- The preceding fiber and input letters whose insertion takes the specified
edge to the terminal particle row. -/
@[expose] def routedPairs {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    Finset (IntegralTropicalTriangle n × Fin n) :=
  ((fiber n (particleModify x k 1)).product Finset.univ).filter
    (fun p ↦ (p.1.insert p.2).2 = k)

theorem mem_routedPairs_iff {n : ℕ} {x : Fin n → ℤ} {k : Fin n}
    {p : IntegralTropicalTriangle n × Fin n} :
    p ∈ routedPairs x k ↔ p.1 ∈ fiber n (particleModify x k 1) ∧ (p.1.insert p.2).2 = k := by
  simp [routedPairs]

private theorem insert_target_fiber {n : ℕ} {x : Fin n → ℤ} {k : Fin n}
    {p : IntegralTropicalTriangle n × Fin n} (hp : p ∈ routedPairs x k) :
    (p.1.insert p.2).1 ∈ fiber n x := by
  obtain ⟨hp,hMark⟩ := mem_routedPairs_iff.mp hp
  obtain ⟨hPad,hInt,hX⟩ := mem_fiber_iff.mp hp
  apply mem_fiber_iff.mpr
  refine ⟨insert_padded _ _ hPad,(insert_valid _ _ hInt).1,?_⟩
  rw [upper_insert,hMark,rowParticles_modify,hX,particleModify_add_sub_one]

private theorem remove_source_fiber {n : ℕ} {x : Fin n → ℤ} {k : Fin n}
    {t : IntegralTropicalTriangle n} (ht : t ∈ fiber n x)
    (hPrev : StrictMono (particleModify x k 1)) : t.remove k ∈ routedPairs x k := by
  obtain ⟨hPad,hInt,hX⟩ := mem_fiber_iff.mp ht
  have hRem := removable_of_strictMono_preceding hX hPrev
  apply mem_routedPairs_iff.mpr
  refine ⟨mem_fiber_iff.mpr ⟨remove_padded _ _ hPad,remove_interlaces _ _ hInt hRem,?_⟩,?_⟩
  · rw [upper_remove,rowParticles_modify,hX,show -(-1:ℤ) = 1 by decide]
  · rw [insert_remove _ _ hInt hRem]

/-- Each output hidden array receives exactly one predecessor array and input
letter under the specified lawful visible edge. -/
def routedPairsEquivFiber {n : ℕ} (x : Fin n → ℤ) (k : Fin n)
    (hPrev : StrictMono (particleModify x k 1)) :
    {p // p ∈ routedPairs x k} ≃ {t // t ∈ fiber n x} where
  toFun p := ⟨(p.val.1.insert p.val.2).1,insert_target_fiber p.property⟩
  invFun t := ⟨t.val.remove k,remove_source_fiber t.property hPrev⟩
  left_inv p := by
    apply Subtype.ext
    obtain ⟨hp,hMark⟩ := mem_routedPairs_iff.mp p.property
    change (p.val.1.insert p.val.2).1.remove k = p.val
    exact (congrArg (p.val.1.insert p.val.2).1.remove hMark.symm).trans
      (remove_insert _ _ (mem_fiber_iff.mp hp).2.1)
  right_inv t := by
    apply Subtype.ext
    obtain ⟨_,hInt,hX⟩ := mem_fiber_iff.mp t.property
    exact congrArg Prod.fst (insert_remove _ _ hInt (removable_of_strictMono_preceding hX hPrev))

theorem card_routedPairs {n : ℕ} (x : Fin n → ℤ) (k : Fin n)
    (hPrev : StrictMono (particleModify x k 1)) :
    (routedPairs x k).card = (fiber n x).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (routedPairsEquivFiber x k hPrev)

/-- Every terminal test has the same sum over routed inputs as over its
entire hidden fiber. -/
theorem sum_routedPairs {n : ℕ} (x : Fin n → ℤ) (k : Fin n)
    (hPrev : StrictMono (particleModify x k 1)) (F : IntegralTropicalTriangle n → ℝ) :
    (∑ p ∈ routedPairs x k, F (p.1.insert p.2).1) = ∑ t ∈ fiber n x, F t := by
  rw [← Finset.sum_attach (routedPairs x k),← Finset.sum_attach (fiber n x)]
  exact Fintype.sum_equiv (routedPairsEquivFiber x k hPrev) _ _ (fun _ ↦ rfl)

/-- For a uniform input letter and uniform hidden array, the visible edge
probability is the ratio of shifted Vandermondes divided by the alphabet size. -/
theorem routedFraction_eq_vandermonde {n : ℕ} (x : Fin (n+1) → ℤ) (k : Fin (n+1))
    (hx : StrictMono x) (hPrev : StrictMono (particleModify x k 1)) :
    ((routedPairs x k).card:ℝ) /
        (((fiber (n+1) (particleModify x k 1)).card:ℝ)*(n+1)) =
      (Matrix.vandermonde (fun i ↦ (x i:ℝ))).det /
        ((Matrix.vandermonde (fun i ↦ (particleModify x k 1 i:ℝ))).det*(n+1)) := by
  rw [card_routedPairs _ _ hPrev,card_fiber_eq_vandermonde hx,card_fiber_eq_vandermonde hPrev]
  have hN (j : ℕ) : (j.factorial:ℝ) ≠ 0 := by positivity
  have hProd : (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hN j
  have hDet : (Matrix.vandermonde (fun i ↦ (particleModify x k 1 i:ℝ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Int.cast_injective.comp hPrev.injective)
  field_simp

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
