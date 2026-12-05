module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutOccupation
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonMultiCutLimit
import Mathlib.Data.Fin.Rev

/-! # Reflection of pinned nonintersecting Poisson bridge cylinders -/

noncomputable section

public section

open Finset
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Reflect the ordered particle levels about the ends of their finite box. -/
@[expose] def oyReflectConfiguration {m L : ℕ} (c : ↥(oyBoundedConfigurations m L)) :
    ↥(oyBoundedConfigurations m L) := by
  refine ⟨⟨fun i ↦ L-c.val.level i.rev, ?_⟩, ?_⟩
  · intro i j hij
    have hrev : j.rev < i.rev := by
      rw [← Fin.val_fin_lt] at hij ⊢
      simp only [Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hstrict := c.val.strictMono hrev
    have hbound := mem_oyBoundedConfigurations.mp c.property i.rev
    change L-c.val.level i.rev < L-c.val.level j.rev
    omega
  · exact mem_oyBoundedConfigurations.mpr fun i ↦ Nat.sub_le _ _

@[simp] theorem oyReflectConfiguration_involution {m L : ℕ}
    (c : ↥(oyBoundedConfigurations m L)) :
    oyReflectConfiguration (oyReflectConfiguration c) = c := by
  apply Subtype.ext
  apply OYParticleConfiguration.ext
  funext i
  have h := mem_oyBoundedConfigurations.mp c.property i
  change L-(L-c.val.level i.rev.rev) = c.val.level i
  rw [Fin.rev_rev]
  omega

/-- Reflection acts as a permutation on the box of allowed configurations. -/
@[expose] def oyReflectConfigurationEquiv (m L : ℕ) : Equiv.Perm ↥(oyBoundedConfigurations m L) where
  toFun := oyReflectConfiguration
  invFun := oyReflectConfiguration
  left_inv := oyReflectConfiguration_involution
  right_inv := oyReflectConfiguration_involution

/-- Reversing a killed Poisson gap exchanges its endpoints after reflection. -/
theorem oyPoissonNonintersectingTransition_reflect {m L : ℕ}
    (rate : ℝ≥0) (d : ℝ) (a b : ↥(oyBoundedConfigurations m L)) :
    oyPoissonNonintersectingTransition rate d (oyReflectConfiguration b).val
      (oyReflectConfiguration a).val =
      oyPoissonNonintersectingTransition rate d a.val b.val := by
  unfold oyPoissonNonintersectingTransition
  let M := Matrix.of fun i j : Fin m ↦ oyPoissonAtom (((rate:ℝ)*d).toNNReal)
    ((b.val.level j:ℤ)-(a.val.level i:ℤ))
  change _ = M.det
  rw [← Matrix.det_transpose M, ← Matrix.det_submatrix_equiv_self Fin.revPerm M.transpose]
  congr 1
  ext i j
  simp only [M, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.revPerm_apply]
  congr 1
  have ha := mem_oyBoundedConfigurations.mp a.property j.rev
  have hb := mem_oyBoundedConfigurations.mp b.property i.rev
  change ((L-a.val.level j.rev:ℕ):ℤ)-((L-b.val.level i.rev:ℕ):ℤ) =
    (b.val.level i.rev:ℤ)-(a.val.level j.rev:ℤ)
  rw [Nat.cast_sub ha, Nat.cast_sub hb]
  ring

/-- Reflection preserves the number of common particle sites. -/
theorem oyParticleCollisionMultiplicity_reflect {m L : ℕ}
    (a b : ↥(oyBoundedConfigurations m L)) :
    oyParticleCollisionMultiplicity (oyReflectConfiguration a).val (oyReflectConfiguration b).val =
      oyParticleCollisionMultiplicity a.val b.val := by
  unfold oyParticleCollisionMultiplicity
  calc
    _ = ∑ i : Fin m, ∑ j : Fin m, if a.val.level i.rev = b.val.level j.rev then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have ha := mem_oyBoundedConfigurations.mp a.property i.rev
      have hb := mem_oyBoundedConfigurations.mp b.property j.rev
      have h : L-a.val.level i.rev = L-b.val.level j.rev ↔ a.val.level i.rev = b.val.level j.rev := by
        omega
      exact if_congr h rfl rfl
    _ = _ := by
      simp_rw [show ∀ i : Fin m, (∑ j : Fin m, if a.val.level i.rev = b.val.level j.rev then (1:ℝ) else 0) =
        ∑ j : Fin m, if a.val.level i.rev = b.val.level j then (1:ℝ) else 0 from
        fun i ↦ Equiv.sum_comp Fin.revPerm (fun j ↦ if a.val.level i.rev = b.val.level j then 1 else 0)]
      exact Equiv.sum_comp Fin.revPerm (fun i ↦ ∑ j : Fin m, if a.val.level i = b.val.level j then 1 else 0)

private theorem rev_castSucc_cut {n : ℕ} (i : Fin n) : i.castSucc.rev = i.rev.succ := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
  omega

private theorem rev_succ_cut {n : ℕ} (i : Fin n) : i.succ.rev = i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
  omega

/-- Reflect and reverse the time tuple about the ends of the interval `[0,t]`. -/
@[expose] def oyReflectCutTimes {r : ℕ} (t : ℝ) (q : Fin (r+1) → ℝ) (j : Fin (r+1)) : ℝ :=
  t-q j.rev

/-- Reflect and reverse the configuration tuple at a sequence of cuts. -/
@[expose] def oyReflectCutConfigurations {m r L : ℕ} :
    Equiv.Perm (Fin (r+1) → ↥(oyBoundedConfigurations m L)) where
  toFun c j := oyReflectConfiguration (c j.rev)
  invFun c j := oyReflectConfiguration (c j.rev)
  left_inv c := by
    funext j
    change oyReflectConfiguration (oyReflectConfiguration (c j.rev.rev)) = c j
    simp
  right_inv c := by
    funext j
    change oyReflectConfiguration (oyReflectConfiguration (c j.rev.rev)) = c j
    simp

/-- Time reversal preserves the cylinder mass when both boundary
configurations and the configurations at all cuts are reflected. -/
theorem oyPoissonNonintersectingBridgeCylinderMass_reflect {m r L : ℕ}
    (rate : ℝ≥0) (t : ℝ) (q : Fin (r+1) → ℝ)
    (a b : ↥(oyBoundedConfigurations m L)) (c : Fin (r+1) → ↥(oyBoundedConfigurations m L)) :
    oyPoissonNonintersectingBridgeCylinderMass rate (oyReflectCutTimes t q) t
      (oyReflectConfiguration b).val (oyReflectConfiguration a).val
      (fun j ↦ (oyReflectCutConfigurations c j).val) =
    oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val (fun j ↦ (c j).val) := by
  unfold oyPoissonNonintersectingBridgeCylinderMass oyReflectCutTimes
  change (oyPoissonNonintersectingTransition rate (t-q (0:Fin (r+1)).rev)
      (oyReflectConfiguration b).val (oyReflectConfiguration (c (0:Fin (r+1)).rev)).val *
    (∏ j : Fin r, oyPoissonNonintersectingTransition rate
      (t-q j.succ.rev-(t-q j.castSucc.rev)) (oyReflectConfiguration (c j.castSucc.rev)).val
      (oyReflectConfiguration (c j.succ.rev)).val) *
    oyPoissonNonintersectingTransition rate (t-(t-q (Fin.last r).rev))
      (oyReflectConfiguration (c (Fin.last r).rev)).val (oyReflectConfiguration a).val /
    oyPoissonNonintersectingTransition rate t (oyReflectConfiguration b).val (oyReflectConfiguration a).val) = _
  have hZero : (0 : Fin (r+1)).rev = Fin.last r := by
    apply Fin.ext
    simp
  have hLast : (Fin.last r).rev = 0 := by
    rw [← hZero, Fin.rev_rev]
  have hP : (∏ j : Fin r, oyPoissonNonintersectingTransition rate
      (t-q j.succ.rev-(t-q j.castSucc.rev)) (oyReflectConfiguration (c j.castSucc.rev)).val
      (oyReflectConfiguration (c j.succ.rev)).val) =
    ∏ j : Fin r, oyPoissonNonintersectingTransition rate (q j.succ-q j.castSucc)
      (c j.castSucc).val (c j.succ).val := by
    simp only [rev_succ_cut, rev_castSucc_cut, oyPoissonNonintersectingTransition_reflect]
    rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin r ↦ oyPoissonNonintersectingTransition rate
      (q j.succ-q j.castSucc) (c j.castSucc).val (c j.succ).val)]
    apply prod_congr rfl
    intro j _
    simp only [Fin.revPerm_apply]
    congr 1
    ring
  rw [hP, hZero, hLast, sub_sub_cancel,
    oyPoissonNonintersectingTransition_reflect, oyPoissonNonintersectingTransition_reflect,
    oyPoissonNonintersectingTransition_reflect]
  ring

/-- Reflecting consecutive endpoint blocks in their common box exchanges
the initial and terminal blocks. -/
theorem oyReflectConfiguration_consecutive {m : ℕ} (k : ℕ)
    (a : ↥(oyBoundedConfigurations m (k+(m-1))))
    (ha : a.val = oyConsecutiveParticleConfiguration m 0) :
    (oyReflectConfiguration a).val = oyConsecutiveParticleConfiguration m k := by
  apply OYParticleConfiguration.ext
  funext i
  change k+(m-1)-a.val.level i.rev = k+i.val
  rw [ha]
  change k+(m-1)-(0+i.rev.val) = k+i.val
  rw [Fin.val_rev]
  have hi := i.isLt
  omega

/-- The finite-box two-replica cut sum with one collision count at each cut. -/
@[expose] def oyPoissonBridgeCollisionCylinderSum {m r L : ℕ}
    (rate : ℝ≥0) (t : ℝ) (q : Fin (r+1) → ℝ)
    (a b : ↥(oyBoundedConfigurations m L)) : ℝ :=
  ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
    ∑ d : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val (fun j ↦ (c j).val) *
      oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val (fun j ↦ (d j).val) *
      ∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val

/-- Time reflection preserves the collision cylinder sum, including when
its pins are consecutive blocks and are exchanged by reflection. -/
theorem oyPoissonBridgeCollisionCylinderSum_reflect {m r L : ℕ}
    (rate : ℝ≥0) (t : ℝ) (q : Fin (r+1) → ℝ) (a b : ↥(oyBoundedConfigurations m L)) :
    oyPoissonBridgeCollisionCylinderSum rate t (oyReflectCutTimes t q)
      (oyReflectConfiguration b) (oyReflectConfiguration a) =
    oyPoissonBridgeCollisionCylinderSum rate t q a b := by
  unfold oyPoissonBridgeCollisionCylinderSum
  symm
  apply Fintype.sum_equiv oyReflectCutConfigurations
  intro c
  apply Fintype.sum_equiv oyReflectCutConfigurations
  intro d
  rw [oyPoissonNonintersectingBridgeCylinderMass_reflect,
    oyPoissonNonintersectingBridgeCylinderMass_reflect]
  have hProd : (∏ j, oyParticleCollisionMultiplicity (c j).val (d j).val) =
      ∏ j, oyParticleCollisionMultiplicity (oyReflectCutConfigurations c j).val
        (oyReflectCutConfigurations d j).val := by
    simp only [oyReflectCutConfigurations, Equiv.coe_fn_mk, oyParticleCollisionMultiplicity_reflect]
    exact (Equiv.prod_comp Fin.revPerm (fun j ↦ oyParticleCollisionMultiplicity (c j).val (d j).val)).symm
  rw [hProd]

/-- Reversed cuts in the second half lie in the first half and keep their
increasing order. -/
theorem oyReflectCutTimes_prefix {r : ℕ} {t : ℝ} (q : Fin (r+1) → ℝ)
    (hq : Monotone q) (h₀ : t/2 ≤ q 0) (hT : q (Fin.last r) ≤ t) :
    Monotone (oyReflectCutTimes t q) ∧ 0 ≤ oyReflectCutTimes t q 0 ∧
      oyReflectCutTimes t q (Fin.last r) ≤ t/2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply sub_le_sub_left (hq ?_)
    rw [← Fin.val_fin_le] at hij ⊢
    simp only [Fin.val_rev]
    omega
  · simpa [oyReflectCutTimes, Fin.rev_zero] using sub_nonneg.mpr hT
  · simp only [oyReflectCutTimes, Fin.rev_last]
    linarith

/-- The reflected gaps are the original time gaps in reverse order. -/
theorem prod_oyReflectCutTimes_gaps {r : ℕ} (t : ℝ) (q : Fin (r+1) → ℝ) (F : ℝ → ℝ) :
    (∏ j : Fin r, F (oyReflectCutTimes t q j.succ-oyReflectCutTimes t q j.castSucc)) =
      ∏ j : Fin r, F (q j.succ-q j.castSucc) := by
  rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin r ↦ F (q j.succ-q j.castSucc))]
  apply prod_congr rfl
  intro j _
  simp only [Fin.revPerm_apply, oyReflectCutTimes, rev_succ_cut, rev_castSucc_cut]
  congr 1
  ring

end HalfSpaceKPZ.Polymer
