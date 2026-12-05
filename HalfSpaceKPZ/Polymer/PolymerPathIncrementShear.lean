module

public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
public import HalfSpaceKPZ.Polymer.QuenchedBridgeFinite

/-! # Local affine shear of the SHE in a common time-dependent noise shift -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Add a deterministic, time-dependent displacement to the spatial coordinate. -/
@[expose] def bridgeSpaceShear (h : ℝ → ℝ) (p : SpaceTime) : SpaceTime :=
  (p.1 + h p.2,p.2)

private theorem kernelChain_full_spaceShear_of_affine (h : ℝ → ℝ) (v r : ℝ)
    (a b : SpaceTime) (hab : a.2 < b.2)
    (haff : ∀ t ∈ Icc a.2 b.2, h t = v*t+r) (n : ℕ) (z : Fin n → SpaceTime) :
    kernelChain fullChainKernel n (bridgeSpaceShear h a) (bridgeSpaceShear h b)
      (reindexOrderedPoints (bridgeSpaceShear h) n z) =
      Real.exp (-v*(b.1-a.1)-v^2*(b.2-a.2)/2) * kernelChain fullChainKernel n a b z := by
  let f := spatialAffineOnTime 1 v r
  have he (p : SpaceTime) (hp : p.2 ∈ Icc a.2 b.2) : bridgeSpaceShear h p = f p := by
    unfold bridgeSpaceShear f spatialAffineOnTime
    rw [haff _ hp,one_mul,add_assoc]
  have ha := he a ⟨le_rfl,hab.le⟩
  have hb := he b ⟨hab.le,le_rfl⟩
  by_cases hz : ∀ i, (z i).2 ∈ Ioo a.2 b.2
  · have hez : reindexOrderedPoints (bridgeSpaceShear h) n z = reindexOrderedPoints f n z :=
      funext fun i ↦ he _ ⟨(hz i).1.le,(hz i).2.le⟩
    rw [ha,hb,hez]
    simpa only [f,neg_one_mul] using kernelChain_full_spatialAffineOnTime
      (show (1:ℝ)^2 = 1 by norm_num) v r n a b hab z
  · have hleft : kernelChain fullChainKernel n (bridgeSpaceShear h a) (bridgeSpaceShear h b)
        (reindexOrderedPoints (bridgeSpaceShear h) n z) = 0 :=
      not_ne_iff.mp fun hne ↦ hz (kernelChain_nonzero_timeOrder hne).2
    have hright : kernelChain fullChainKernel n a b z = 0 :=
      not_ne_iff.mp fun hne ↦ hz (kernelChain_nonzero_timeOrder hne).2
    rw [hleft,hright,mul_zero]

/-- On any time slab where the common displacement is affine, the chaos
kernel acquires exactly the usual Galilean factor. -/
theorem fullSHEKernel_spaceShear_of_affine {h : ℝ → ℝ} (hm : Measurable h)
    (v r s t x y : ℝ) (hst : s < t) (haff : ∀ τ ∈ Icc s t, h τ = v*τ+r) :
    let he := measurePreserving_spaceShear hm
    Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (fullSHEKernel s (x+h s) t (y+h t) hst) =
      Real.exp (-v*(y-x)-v^2*(t-s)/2) • fullSHEKernel s x t y hst := by
  intro he
  rw [fullSHEKernel,fullSHEKernel]
  exact sheChaosKernel_reindex_of_chain_eq he (δ := 0) (fun z ↦ (add_zero z.2).symm)
    (fullSHEKernelBound (t-s)) hst (fullSHEKernelBound (t-s)) hst
    (fun n z ↦ kernelChain_full_spaceShear_of_affine h v r (x,s) (y,t) hst haff n z)

/-- The reindexed noise is shared across all slabs, and on a fixed slab the
Galilean identity holds at all spatial endpoints simultaneously. -/
theorem ae_quenchedSpaceTimeKernel_spaceShear_of_affine
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {h : ℝ → ℝ} (hm : Measurable h)
    (v r s t : ℝ) (hst : s < t) (haff : ∀ τ ∈ Icc s t, h τ = v*τ+r) :
    let η := reindexWhiteNoise (measurePreserving_spaceShear hm)
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x y : ℝ,
      quenchedSpaceTimeKernel F (η ω) (x+h s,s) (y+h t,t) =
        ENNReal.ofReal (Real.exp (-v*(y-x)-v^2*(t-s)/2)) *
          quenchedSpaceTimeKernel F ω (x,s) (y,t) := by
  intro η
  let e (z : ℝ × ℝ) : SHEEndpointDomain univ :=
    ⟨((z.1,s),(z.2,t)),mem_univ _,mem_univ _,hst⟩
  let e' (z : ℝ × ℝ) : SHEEndpointDomain univ :=
    ⟨((z.1+h s,s),(z.2+h t,t)),mem_univ _,mem_univ _,hst⟩
  let c (z : ℝ × ℝ) := Real.exp (-v*(z.2-z.1)-v^2*(t-s)/2)
  have hc : Continuous c := by unfold c; fun_prop
  have ce : Continuous e := by
    unfold e
    apply Continuous.subtype_mk
    fun_prop
  have ce' : Continuous e' := by
    unfold e'
    apply Continuous.subtype_mk
    fun_prop
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise (measurePreserving_spaceShear hm)
  have hEq : ∀ᵐ ω ∂whiteNoiseLaw, ∀ z : ℝ × ℝ, F.kernel (e' z) (η ω) = c z * F.kernel (e z) ω := by
    apply ae_forall_eq_of_ae_continuous
    · exact (hη.quasiMeasurePreserving.ae F.ae_continuous_and_holder).mono
        fun _ hω ↦ hω.1.comp ce'
    · exact F.ae_continuous_and_holder.mono fun _ hω ↦ hc.mul (hω.1.comp ce)
    · intro z
      let U := fullSHEKernel s (z.1+h s) t (z.2+h t) hst
      let V := fullSHEKernel s z.1 t z.2 hst
      have hS : Lp.compMeasurePreserving η hη U = c z • V :=
        fullSHEKernel_spaceShear_of_affine hm v r s t z.1 z.2 hst haff
      have hU : ⇑U =ᵐ[whiteNoiseLaw] F.kernel (e' z) := F.ae_eq (e' z)
      have hV : ⇑V =ᵐ[whiteNoiseLaw] F.kernel (e z) := F.ae_eq (e z)
      exact (hη.quasiMeasurePreserving.ae_eq_comp hU).symm.trans
        ((Lp.coeFn_compMeasurePreserving U hη).symm.trans
          ((hS ▸ Lp.coeFn_smul (c z) V).trans (hV.const_smul (c z))))
  filter_upwards [hEq] with ω hω x y
  simp only [quenchedSpaceTimeKernel,dite_eq_left hst]
  change ENNReal.ofReal (F.kernel (e' (x,y)) (η ω)) =
    ENNReal.ofReal (c (x,y)) * ENNReal.ofReal (F.kernel (e (x,y)) ω)
  rw [hω (x,y),ENNReal.ofReal_mul (Real.exp_nonneg _)]

end HalfSpaceKPZ.Polymer
