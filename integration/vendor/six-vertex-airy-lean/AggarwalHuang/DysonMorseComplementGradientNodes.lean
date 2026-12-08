import AggarwalHuang.DysonMorseComplementGradientInfinity

/-!
# The inverse phase gradient vanishes at every source node

The residue is the positive multiplicity of the node, including coincident
sources. This gives the genuine endpoint limit without a spacing premise.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem tendsto_source_mul_phaseGradient_multiplicity {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    Tendsto (fun w : ℂ => (w-(x i:ℂ))*finiteDysonPhaseGradient x t E w)
      (𝓝[≠] (x i:ℂ)) (𝓝 ((Finset.univ.filter fun j => x j=x i).card:ℂ)) := by
  classical
  let l := 𝓝[≠] (x i:ℂ)
  have hAway : ∀ᶠ w : ℂ in l,w ≠ (x i:ℂ) := self_mem_nhdsWithin
  have hEach (j : Fin n) :
      Tendsto (fun w : ℂ => (w-(x i:ℂ))*(w-(x j:ℂ))⁻¹) l
        (𝓝 (if x j=x i then (1:ℂ) else 0)) := by
    by_cases hji : x j=x i
    · rw [if_pos hji]
      have hEq : (fun w : ℂ => (w-(x i:ℂ))*(w-(x j:ℂ))⁻¹) =ᶠ[l] (fun _ => (1:ℂ)) :=
        hAway.mono (fun w hw => by dsimp only; rw [hji,mul_inv_cancel₀ (sub_ne_zero.mpr hw)])
      exact tendsto_const_nhds.congr' hEq.symm
    · rw [if_neg hji]
      have hNZ : (x i:ℂ)-(x j:ℂ) ≠ 0 := sub_ne_zero.mpr (by
        intro he
        exact hji (Complex.ofReal_injective he.symm))
      have hC : ContinuousAt (fun w : ℂ => (w-(x i:ℂ))*(w-(x j:ℂ))⁻¹) (x i:ℂ) :=
        (continuousAt_id.sub continuousAt_const).mul ((continuousAt_id.sub continuousAt_const).inv₀ hNZ)
      simpa only [sub_self,zero_mul] using hC.tendsto.mono_left nhdsWithin_le_nhds
  have hQuadC : Continuous (fun w : ℂ => (w-(x i:ℂ))*(w-(E:ℂ))/(t:ℂ)) := by fun_prop
  have hQuad : Tendsto (fun w : ℂ => (w-(x i:ℂ))*(w-(E:ℂ))/(t:ℂ)) l (𝓝 0) := by
    simpa only [sub_self,zero_mul,zero_div] using (hQuadC.tendsto (x i:ℂ)).mono_left nhdsWithin_le_nhds
  have hSum := tendsto_finsetSum Finset.univ (fun j _ => hEach j)
  have hTotal := hQuad.add hSum
  have hCount : (∑ j : Fin n,if x j=x i then (1:ℂ) else 0)=
      ((Finset.univ.filter fun j => x j=x i).card:ℂ) := by simp
  simp only [zero_add,hCount] at hTotal
  convert hTotal using 1
  funext w
  unfold finiteDysonPhaseGradient
  rw [mul_add,Finset.mul_sum]
  congr 1
  ring

theorem tendsto_inv_phaseGradient_at_source_zero {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    Tendsto (fun w : ℂ => (finiteDysonPhaseGradient x t E w)⁻¹)
      (𝓝[≠] (x i:ℂ)) (𝓝 0) := by
  classical
  have hCard : 0 < (Finset.univ.filter fun j => x j=x i).card := Finset.card_pos.mpr ⟨i,by simp⟩
  have hM : ((Finset.univ.filter fun j => x j=x i).card:ℂ) ≠ 0 := by exact_mod_cast hCard.ne'
  have hNum : Tendsto (fun w : ℂ => w-(x i:ℂ)) (𝓝[≠] (x i:ℂ)) (𝓝 0) := by
    have hC : Continuous (fun w : ℂ => w-(x i:ℂ)) := continuous_id.sub continuous_const
    simpa only [sub_self] using (hC.tendsto (x i:ℂ)).mono_left nhdsWithin_le_nhds
  have h := hNum.div (tendsto_source_mul_phaseGradient_multiplicity x t E i) hM
  rw [zero_div] at h
  have hEq : (fun w : ℂ => (w-(x i:ℂ))/((w-(x i:ℂ))*finiteDysonPhaseGradient x t E w)) =ᶠ[𝓝[≠] (x i:ℂ)]
      (fun w => (finiteDysonPhaseGradient x t E w)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [div_mul_eq_div_div,div_self (sub_ne_zero.mpr hw),one_div]
  exact h.congr' hEq

end
end AggarwalHuang
