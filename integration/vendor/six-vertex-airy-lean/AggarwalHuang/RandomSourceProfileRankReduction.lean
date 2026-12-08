import AggarwalHuang.RandomSourceProfileFromQuantileBounds
import AggarwalHuang.RandomProfileDepthFromRanks
import AggarwalHuang.CompactSupportQuantileBounds

/-!
# The profile estimates from source bounds and rank rigidity

This assembles the deterministic part of Proposition 11.2 in its proof
order. Coarse observed positions and rank brackets give (11.4). Their
upper bound gives (11.5), and Proposition 9.3 gives the density and
support bounds (11.6).
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Original source and rank estimates suffice for all the quantitative
random-profile conclusions. The constant is independent of the source
size, the base rank, the good event and the auxiliary probability space. -/
theorem exists_randomSourceProfile_bounds_of_rank_brackets
    {B M : ℝ} (hB : 1 ≤ B) (hM : 1+2*B ≤ M) :
    ∃ U : ℝ,2 ≤ U ∧
      ∀ {Ω : Type*} {m n k p : ℕ},0 < n → 0 < k → p ≤ k → 2*p ≤ n →
      ∀ (A : Ω → Fin (m+1) → ℝ) {mass τ L δ : ℝ}
        (hMass : 0 < mass) (hτ : 0 < τ),
        1 ≤ L → B⁻¹ ≤ τ → τ ≤ B → δ ≤ 1 →
        mass=(n:ℝ)/(k:ℝ) → mass=L^(3/2:ℝ) → ((p:ℝ)+2)/(k:ℝ) ≤ 1 →
      ∀ (G : Set Ω) (X : Ω → Fin n → ℝ),
      (∀ ω ∈ G,∀ i,A ω i ∈ Icc (-4*B*L) 0) →
      let ν (ω : Ω) := semicircleFreeConvolutionMeasure
        (mass.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hMass) hτ
      let Γ (ω : Ω) (j : ℕ) :=
        upperTailQuantile (fun s => (ν ω).real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ))
      (∀ ω ∈ G,∀ i : Fin n,
        -M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ X ω i ∧
        X ω i ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) →
      (∀ ω ∈ G,∀ i : Fin n,
        (i.val+p < n → Γ ω (i.val+p)-δ ≤ X ω i) ∧
        (p ≤ i.val → X ω i ≤ Γ ω (i.val-p)+δ)) →
      ∀ ω ∈ G,
        let ρ := randomEmpiricalConvolutionProfile A hMass hτ ω
        (∀ j < n,p ≤ j →
          -U*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)-U ≤ Γ ω j ∧
          Γ ω j ≤ U-U⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) ∧
        Integrable ρ volume ∧
        (∀ q,0 ≤ ρ q ∧ ρ q ≤ U*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-U*L) (U*L^(3/4:ℝ)),ρ q=0) ∧
        (∀ q : ℝ,q ≤ -1 → (∫ z in Ici q,ρ z) ≤ U*|q|^(3/2:ℝ)) ∧
        (∫ z in Ici U,ρ z) ≤ ((p:ℝ)+1/2)/(k:ℝ) := by
  let S := 4*B+2*Real.sqrt B
  let P := 1+2*M+3*B+2*S
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hP : 1 ≤ P := by
    dsimp only [P]
    linarith only [hB,hM,hS]
  obtain ⟨U,hU,hPU,hBounds⟩ := exists_randomSourceProfile_bounds_of_classical_upper_bounds hB hP
  refine ⟨U,hU,?_⟩
  intro Ω m n k p hn hk hpK hpN A mass τ L δ hMass hτ hL hτLower hτUpper hδ
    hMassK hMassL hRankCost G X hSource ν Γ hPosition hBracket
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hAspect : ((n:ℝ)/(k:ℝ))^(2/3:ℝ)=L := by
    rw [← hMassK,hMassL,← Real.rpow_mul (by linarith only [hL] : 0 ≤ L)]
    norm_num
  have hDepth (ω : Ω) (hω : ω ∈ G) :
      ∀ j < n,p ≤ j →
        -P*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)-P ≤ Γ ω j ∧
        Γ ω j ≤ P-P⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := by
    let μ := mass.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ)
    have hμ : μ ≠ 0 := smul_dysonEmpiricalLaw_ne_zero (A ω) hMass
    have hSourceAE : ∀ᵐ q ∂μ,q ∈ Icc (-4*B*L) 0 :=
      ae_smul_dysonEmpiricalLaw_mem_of_all (A ω) mass measurableSet_Icc (hSource ω hω)
    have hSupport : ν ω (Icc (-S*L) (2*Real.sqrt B*L^(3/4:ℝ)))ᶜ=0 :=
      semicircleFreeConvolutionMeasure_prop93_support μ hμ hτ hτUpper hL
        ((real_mass_smul_dysonEmpiricalLaw (A ω) hMass.le).trans hMassL) hSourceAE
    have hBound : ∀ᵐ q ∂μ,|q| ≤ 4*B*L := hSourceAE.mono fun q hq => by
      rw [abs_of_nonpos hq.2]
      linarith only [hq.1]
    haveI : IsFiniteMeasure (ν ω) :=
      isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hBound
    have hνMass : (ν ω).real univ=(n:ℝ)/(k:ℝ) := by
      rw [measureReal_def,show ν ω=semicircleFreeConvolutionMeasure μ hμ hτ from rfl,
        semicircleFreeConvolutionMeasure_univ μ hμ hτ hBound]
      exact (real_mass_smul_dysonEmpiricalLaw (A ω) hMass.le).trans hMassK
    have hΓSupport : ∀ j < n,-S*L ≤ Γ ω j := by
      intro j hj
      have hJ : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
      apply (upperTailQuantile_mem_Icc_of_measure_support hSupport
        (div_pos (by positivity) hK) ?_).1
      rw [hνMass]
      exact div_le_div_of_nonneg_right (by linarith only [hJ]) hK.le
    exact (randomProfile_depth_of_rank_brackets hk hpK hpN hB hM hδ hS hAspect
      (X ω) (Γ ω) (hPosition ω hω) (hBracket ω hω) hΓSupport).2
  have hProfile := hBounds hn hk A hMass hτ hL hτLower hτUpper hMassK hMassL G hSource
    p hRankCost (fun ω hω j hj hpj => (hDepth ω hω j hj hpj).2)
  intro ω hω ρ
  refine ⟨?_,hProfile ω hω⟩
  intro j hj hpj
  have hD := hDepth ω hω j hj hpj
  have hPower : 0 ≤ (((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := Real.rpow_nonneg (by positivity) _
  have hProduct := mul_le_mul_of_nonneg_right hPU hPower
  have hInv : U⁻¹ ≤ P⁻¹ := (inv_le_inv₀ (by linarith only [hU]) (by linarith only [hP])).mpr hPU
  have hProductInv := mul_le_mul_of_nonneg_right hInv hPower
  constructor <;> linarith only [hD.1,hD.2,hProduct,hProductInv,hPU]

end
end AggarwalHuang
