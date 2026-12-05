module

public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingTimeCut
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-! # Ordered configurations and their finite subsets of levels -/

noncomputable section

public section

open Finset

namespace HalfSpaceKPZ.Polymer

/-- A bounded ordered configuration is equivalent to the subset of levels
that it occupies. -/
@[expose] def oyBoundedConfigurationEquivSubsets (m K : ℕ) :
    ↥(oyBoundedConfigurations m K) ≃ ↥((univ : Finset (Fin (K+1))).powersetCard m) where
  toFun c := by
    let f : Fin m ↪ Fin (K+1) :=
      ⟨fun i ↦ ⟨c.val.level i,Nat.lt_succ_of_le (mem_oyBoundedConfigurations.mp c.property i)⟩,
        fun _ _ h ↦ c.val.strictMono.injective (congrArg Fin.val h)⟩
    exact ⟨univ.map f,mem_powersetCard.mpr ⟨subset_univ _,by simp⟩⟩
  invFun S := by
    let f := S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2
    exact ⟨⟨fun i ↦ (f i).val,fun _ _ h ↦ f.strictMono h⟩,
      mem_oyBoundedConfigurations.mpr (fun i ↦ Nat.le_of_lt_succ (f i).isLt)⟩
  left_inv c := by
    let f : Fin m ↪ Fin (K+1) :=
      ⟨fun i ↦ ⟨c.val.level i,Nat.lt_succ_of_le (mem_oyBoundedConfigurations.mp c.property i)⟩,
        fun _ _ h ↦ c.val.strictMono.injective (congrArg Fin.val h)⟩
    apply Subtype.ext
    apply OYParticleConfiguration.ext
    have hf : (f : Fin m → Fin (K+1)) = (univ.map f).orderEmbOfFin (by simp) :=
      Finset.orderEmbOfFin_unique _ (fun i ↦ mem_map.mpr ⟨i,mem_univ _,rfl⟩) (fun _ _ h ↦ c.val.strictMono h)
    funext i
    exact congrArg Fin.val (congrFun hf.symm i)
  right_inv S := by
    apply Subtype.ext
    exact Finset.map_orderEmbOfFin_univ S.val (mem_powersetCard.mp S.property).2

end HalfSpaceKPZ.Polymer
