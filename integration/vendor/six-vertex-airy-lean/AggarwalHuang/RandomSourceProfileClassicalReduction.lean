import AggarwalHuang.RandomSourceProfileRankReduction
import AggarwalHuang.ProfileMidrankCountMean

/-!
# The random-profile construction with the paper's extended rank brackets
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Convert the extended-real finite classical-location brackets to the
real mid-rank brackets at precisely the ranks that lie inside the block. -/
theorem real_midrank_brackets_of_finiteClassicalLocation
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    (X : Fin n → ℝ) (δ : ℝ)
    (hBand : ∀ i : Fin n,
      finiteClassicalLocation ν n ((i.val:ℤ)+1+(p:ℤ))-(δ:EReal) ≤ (X i:EReal) ∧
      (X i:EReal) ≤ finiteClassicalLocation ν n ((i.val:ℤ)+1-(p:ℤ))+(δ:EReal)) :
    let Γ (j : ℕ) :=
      upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ))
    ∀ i : Fin n,
      (i.val+p < n → Γ (i.val+p)-δ ≤ X i) ∧
      (p ≤ i.val → X i ≤ Γ (i.val-p)+δ) := by
  intro Γ i
  constructor
  · intro hRank
    have h := (hBand i).1
    have hIndex : (i.val:ℤ)+1+(p:ℤ)=((i.val+p:ℕ):ℤ)+1 := by omega
    rw [hIndex,finiteClassicalLocation_nat_midrank hn hk hMass (i.val+p) hRank,
      ← EReal.coe_sub] at h
    exact EReal.coe_le_coe_iff.mp h
  · intro hRank
    have h := (hBand i).2
    have hIndex : (i.val:ℤ)+1-(p:ℤ)=((i.val-p:ℕ):ℤ)+1 := by omega
    rw [hIndex,finiteClassicalLocation_nat_midrank hn hk hMass (i.val-p) (by omega),
      ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h

/-- All the random-profile bounds follow directly from the original
finite classical-location rigidity brackets and coarse path positions. -/
theorem exists_randomSourceProfile_bounds_of_classical_rank_brackets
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
      (∀ ω ∈ G,∀ i : Fin n,
        -M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ X ω i ∧
        X ω i ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) →
      (∀ ω ∈ G,∀ i : Fin n,
        finiteClassicalLocation (ν ω) n ((i.val:ℤ)+1+(p:ℤ))-(δ:EReal) ≤ (X ω i:EReal) ∧
        (X ω i:EReal) ≤ finiteClassicalLocation (ν ω) n ((i.val:ℤ)+1-(p:ℤ))+(δ:EReal)) →
      ∀ ω ∈ G,
        let ρ := randomEmpiricalConvolutionProfile A hMass hτ ω
        (∀ j : ℤ,(p:ℤ)+1 ≤ j → j ≤ n →
          finiteClassicalLocation (ν ω) n j ∈
            Icc ((-U*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-U:ℝ):EReal)
              ((U-U⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) ∧
        Integrable ρ volume ∧
        (∀ q,0 ≤ ρ q ∧ ρ q ≤ U*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-U*L) (U*L^(3/4:ℝ)),ρ q=0) ∧
        (∀ q : ℝ,q ≤ -1 → (∫ z in Ici q,ρ z) ≤ U*|q|^(3/2:ℝ)) ∧
        (∫ z in Ici U,ρ z) ≤ ((p:ℝ)+1/2)/(k:ℝ) := by
  obtain ⟨U,hU,hBounds⟩ := exists_randomSourceProfile_bounds_of_rank_brackets hB hM
  refine ⟨U,hU,?_⟩
  intro Ω m n k p hn hk hpK hpN A mass τ L δ hMass hτ hL hτLower hτUpper hδ
    hMassK hMassL hRankCost G X hSource ν hPosition hBracket
  have hFinite (ω : Ω) (hω : ω ∈ G) : IsFiniteMeasure (ν ω) := by
    apply isFiniteMeasure_semicircleFreeConvolutionMeasure
      (mass.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero (A ω) hMass) hτ (R := 4*B*L)
    exact (ae_smul_dysonEmpiricalLaw_mem_of_all (A ω) mass measurableSet_Icc
      (hSource ω hω)).mono fun q hq => by
        rw [abs_of_nonpos hq.2]
        linarith only [hq.1]
  have hνMass (ω : Ω) (hω : ω ∈ G) : (ν ω).real univ=(n:ℝ)/(k:ℝ) := by
    have hBound : ∀ᵐ q ∂(mass.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ)),
        |q| ≤ 4*B*L :=
      (ae_smul_dysonEmpiricalLaw_mem_of_all (A ω) mass measurableSet_Icc
        (hSource ω hω)).mono fun q hq => by
          rw [abs_of_nonpos hq.2]
          linarith only [hq.1]
    rw [measureReal_def,show ν ω=semicircleFreeConvolutionMeasure _ _ hτ from rfl,
      semicircleFreeConvolutionMeasure_univ _ _ hτ hBound]
    exact (real_mass_smul_dysonEmpiricalLaw (A ω) hMass.le).trans hMassK
  have hRealBracket (ω : Ω) (hω : ω ∈ G) := by
    haveI := hFinite ω hω
    exact real_midrank_brackets_of_finiteClassicalLocation hn hk (hνMass ω hω)
      (X ω) δ (hBracket ω hω)
  have hAll := hBounds hn hk hpK hpN A hMass hτ hL hτLower hτUpper hδ hMassK hMassL
    hRankCost G X hSource hPosition hRealBracket
  intro ω hω ρ
  have h := hAll ω hω
  refine ⟨?_,h.2⟩
  intro j hj hjn
  let i := (j-1).toNat
  have hIndex : (i:ℤ)+1=j := by dsimp only [i]; omega
  have hiN : i < n := by omega
  have hiP : p ≤ i := by omega
  haveI := hFinite ω hω
  rw [← hIndex,finiteClassicalLocation_nat_midrank hn hk (hνMass ω hω) i hiN]
  have hCast : (((i:ℤ)+1:ℤ):ℝ)=(i:ℝ)+1 := by simp
  simp only [hCast,mem_Icc,EReal.coe_le_coe_iff]
  exact h.1 i hiN hiP

end
end AggarwalHuang
