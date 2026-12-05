module

public import HalfSpaceKPZ.Polymer.BoundPhaseBrownianMass
public import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Parabolic decay of the full-space initial mass on successive blocks -/

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The $j$-th interval of length `L` partitioning the positive half-line. -/
@[expose] def halfBrownianBlock (L : ℝ) (j : ℕ) : Set ℝ := Ioc (j*L) ((j+1)*L)

theorem iUnion_halfBrownianBlock {L : ℝ} (hL : 0 < L) : ⋃ j, halfBrownianBlock L j = Ioi 0 := by
  let f (j : ℕ) := (j:ℝ)*L
  have hmono : Monotone f := fun i j h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hL.le
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hL
  have htop : ¬ BddAbove (range f) := by
    rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop b).exists
    exact (not_lt_of_ge (hb (mem_range_self n))) hn
  simpa only [halfBrownianBlock,f,show ∀ n : ℕ, Order.succ n = n+1 from fun _ ↦ rfl,
    Nat.bot_eq_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul]
    using iUnion_Ioc_map_succ_eq_Ioi (fun n ↦ hmono (bot_le : (⊥:ℕ) ≤ n)) htop

theorem pairwiseDisjoint_halfBrownianBlock {L : ℝ} (hL : 0 ≤ L) :
    Pairwise (fun i j ↦ Disjoint (halfBrownianBlock L i) (halfBrownianBlock L j)) := by
  let f (j : ℕ) := (j:ℝ)*L
  have hm : Monotone f := fun i j h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hL
  simpa only [halfBrownianBlock,f,show ∀ n : ℕ, Order.succ n = n+1 from fun _ ↦ rfl,
    Function.onFun,Nat.cast_add,Nat.cast_one] using
    hm.pairwise_disjoint_on_Ioc_succ

/-- A shear from the first block to a block at offset `a` has a common
parabolic factor at most `exp (-a²/(2t))` over that block. -/
theorem ae_fullSHEInitialMass_block_le_of_shear {t L a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    let ν := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-a/t) a
    ∀ᵐ ω ∂whiteNoiseLaw,
      fullSHEInitialMass ht F (Ioc a (a+L)) 0 (fun _ ↦ 0) (reindexWhiteNoise ν ω) ≤
        exp (-a^2/(2*t))*fullSHEInitialMass ht F (Ioc 0 L) 0 (fun _ ↦ 0) ω := by
  intro ν
  let η := reindexWhiteNoise ν
  filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-a/t) a,
    F.ae_pos_full,F.ae_continuous_and_holder] with ω hShear hPos hC
  let f (u : ℝ) := F.kernel ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ (η ω)
  let g (u : ℝ) := F.kernel ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω
  have hpre : (fun u : ℝ ↦ u+a) ⁻¹' Ioc a (a+L) = Ioc 0 L := by
    ext u
    simp only [mem_preimage,mem_Ioc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  have hTrans : (∫ u in Ioc a (a+L), f u) = ∫ u in Ioc 0 L, f (u+a) := by
    have he := (Homeomorph.addRight a : ℝ ≃ₜ ℝ).isClosedEmbedding.measurableEmbedding
    exact ((measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb he f (Ioc a (a+L))).symm.trans
      (by rw [hpre])
  have hShift (u : ℝ) : f (u+a) = exp (-(a/t)*u-a^2/(2*t))*g u := by
    let e : SHEEndpointDomain univ := ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩
    have he : spatialAffineSHEEndpoint 1 (-a/t) a e = ⟨((u+a,0),(0,t)),mem_univ _,mem_univ _,ht⟩ := by
      apply Subtype.ext
      simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e]
      field_simp [ht.ne']
      ring
    have hh := hShear e
    rw [he] at hh
    change f (u+a) = exp (-1*(-a/t)*(0-u)-(-a/t)^2*(t-0)/2)*g u at hh
    rw [hh]
    congr 2
    field_simp [ht.ne']
    ring
  have hg : Continuous g := by
    unfold g
    apply hC.1.comp
    exact ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have hi : IntegrableOn g (Ioc 0 L) := (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hh : Continuous (fun u : ℝ ↦ -(a/t)*u-a^2/(2*t)) := by fun_prop
  have hg' : Continuous (fun u ↦ exp (-(a/t)*u-a^2/(2*t))*g u) := (continuous_exp.comp hh).mul hg
  have hi' : IntegrableOn (fun u ↦ exp (-(a/t)*u-a^2/(2*t))*g u) (Ioc 0 L) :=
    (hg'.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp only [fullSHEInitialMass,exp_zero,one_mul]
  change (∫ u in Ioc a (a+L), f u) ≤ exp (-a^2/(2*t))*∫ u in Ioc 0 L, g u
  rw [hTrans,← integral_const_mul]
  simp only [hShift]
  apply setIntegral_mono_on hi' (hi.const_mul _) measurableSet_Ioc
  intro u hu
  have h : -(a/t)*u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ha ht.le)) hu.1.le
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
    simpa only [zero_sub,neg_div] using sub_le_sub_right h (a^2/(2*t)))) (le_of_lt (hPos _))

/-- The shifted block mass has a uniformly smaller upper tail after the
deterministic parabolic correction. -/
theorem measure_fullSHEInitialMass_block_gt_le {t L a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (z : ℝ) :
    whiteNoiseLaw {ω | exp (z-a^2/(2*t)) < fullSHEInitialMass ht F (Ioc a (a+L)) 0 (fun _ ↦ 0) ω} ≤
      whiteNoiseLaw {ω | exp z < fullSHEInitialMass ht F (Ioc 0 L) 0 (fun _ ↦ 0) ω} := by
  let ν := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-a/t) a
  let η := reindexWhiteNoise ν
  have hp := measurePreserving_reindexWhiteNoise ν
  let M (ω : NoiseTests → ℝ) := fullSHEInitialMass ht F (Ioc a (a+L)) 0 (fun _ ↦ 0) ω
  let B : Set (NoiseTests → ℝ) := M ⁻¹' Ioi (exp (z-a^2/(2*t)))
  have mM : Measurable M := measurable_fullSHEInitialMass ht F mF _ _ measurable_const measurable_id
  change whiteNoiseLaw B ≤ _
  have mB : MeasurableSet B := mM measurableSet_Ioi
  rw [← hp.measure_preimage mB.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [ae_fullSHEInitialMass_block_le_of_shear (L := L) ht ha F] with ω hω h
  change exp (z-a^2/(2*t)) < M (η ω) at h
  change M (η ω) ≤ exp (-a^2/(2*t))*_ at hω
  rw [show z-a^2/(2*t) = -a^2/(2*t)+z by ring,exp_add] at h
  exact lt_of_mul_lt_mul_left (h.trans_le hω) (exp_pos _).le

end HalfSpaceKPZ.Polymer
