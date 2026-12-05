module

public import HalfSpaceKPZ.Polymer.TropicalIntegralFiberTransition
public import HalfSpaceKPZ.Polymer.OConnellYorDysonPoissonization

/-! # The increasing Poisson Dyson chart for tropical triangle fibers -/

noncomputable section
public section

open Finset

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Rewrite a Dyson row in the decreasing-shape particle chart. -/
@[expose] def dysonChart {m : ℕ} (v : Fin m → ℕ) (i : Fin m) : ℤ :=
  (m:ℤ)-1-(v i.rev:ℤ)

theorem strictMono_dysonChart_iff {m : ℕ} (v : Fin m → ℕ) :
    StrictMono (dysonChart v) ↔ StrictMono v := by
  constructor
  · intro h i j hij
    have he := h (Fin.rev_lt_rev.mpr hij : j.rev < i.rev)
    simp only [dysonChart,Fin.rev_rev] at he
    omega
  · intro h i j hij
    have he := h (Fin.rev_lt_rev.mpr hij : j.rev < i.rev)
    simp only [dysonChart]
    omega

theorem dysonChart_modify_successor {m : ℕ} (a : OYParticleConfiguration m) (k : Fin m) :
    particleModify (dysonChart (oySuccessorLevels a k)) k.rev 1 = dysonChart a.level := by
  funext i
  by_cases hi : i = k.rev
  · subst i
    simp [dysonChart,oySuccessorLevels]
    omega
  · have hrev : i.rev ≠ k := by
      intro ha
      apply hi
      rw [← ha,Fin.rev_rev]
    simp [dysonChart,oySuccessorLevels,hi,hrev]

private theorem det_vandermonde_reflect_rev {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    (Matrix.vandermonde (fun i ↦ c-v i.rev)).det = (Matrix.vandermonde v).det := by
  let pairs : Finset (Fin m × Fin m) := (univ.product univ).filter (fun p ↦ p.1 < p.2)
  have hm (p : Fin m × Fin m) : p ∈ pairs ↔ p.1 ∈ univ ∧ p.2 ∈ Ioi p.1 := by simp [pairs]
  let flip (p : Fin m × Fin m) : Fin m × Fin m := (p.2.rev,p.1.rev)
  have hInv : Function.Involutive flip := by
    intro p
    simp [flip]
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,
    ← Finset.prod_finset_product pairs univ Ioi hm
      (f := fun p ↦ c-v p.2.rev-(c-v p.1.rev)),
    ← Finset.prod_finset_product pairs univ Ioi hm (f := fun p ↦ v p.2-v p.1)]
  apply Finset.prod_bijective flip hInv.bijective
  · intro p
    simp [pairs,flip]
  · intro p hp
    simp [flip]

theorem det_vandermonde_dysonChart {m : ℕ} (v : Fin m → ℕ) :
    (Matrix.vandermonde (fun i ↦ (dysonChart v i:ℝ))).det =
      (Matrix.vandermonde (fun i ↦ (v i:ℝ))).det := by
  simp only [dysonChart,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  exact det_vandermonde_reflect_rev ((m:ℝ)-1) (fun i ↦ (v i:ℝ))

/-- The hidden triangle fiber for an increasing nonnegative Dyson row. -/
@[expose] def dysonFiber {m : ℕ} (a : OYParticleConfiguration m) : Finset (IntegralTropicalTriangle m) :=
  fiber m (dysonChart a.level)

/-- The real count of the whole hidden fiber has the standard Dyson Vandermonde. -/
theorem dysonFiber_card {n : ℕ} (a : OYParticleConfiguration (n+1)) :
    ((dysonFiber a).card:ℝ) =
      oyParticleVandermonde a / (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) := by
  rw [dysonFiber,card_fiber_eq_vandermonde ((strictMono_dysonChart_iff _).mpr a.strictMono),
    det_vandermonde_dysonChart]
  rfl

/-- Read the usual increasing shifted particle levels from the upper shape. -/
@[expose] def dysonUpperLevels {m : ℕ} (t : IntegralTropicalTriangle m) (i : Fin m) : ℕ :=
  (t.upper i.rev.val+(i.val:ℤ)).toNat

theorem dysonUpperLevels_eq_of_mem_dysonFiber {m : ℕ} (a : OYParticleConfiguration m)
    {t : IntegralTropicalTriangle m} (ht : t ∈ dysonFiber a) : dysonUpperLevels t = a.level := by
  funext i
  have hi := congrFun (mem_fiber_iff.mp ht).2.2 i.rev
  simp only [rowParticles,dysonChart,Fin.rev_rev] at hi
  have hr : (i.rev.val:ℤ)+(i.val:ℤ) = (m:ℤ)-1 := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  have he : t.upper i.rev.val+(i.val:ℤ) = (a.level i:ℤ) := by omega
  rw [dysonUpperLevels,he,Int.toNat_natCast]

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
