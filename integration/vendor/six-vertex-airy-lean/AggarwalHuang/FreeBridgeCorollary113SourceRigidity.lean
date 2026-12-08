import AggarwalHuang.FreeBridgeCorollary113RandomSource
import AggarwalHuang.RandomSourceProfileClassicalReduction

/-!
# Corollary 11.3 from the original source and rank estimates

The random density, its support, its cap and its tail envelopes are
constructed from the actual empirical source. Coarse path positions
and classical-location rigidity supply every quantitative profile field.
The normalized conditional average then gives the deterministic measure.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal

noncomputable section

/-- The full deterministic-profile conclusion of Corollary 11.3 needs
only the original source interval, coarse path positions and source
quantile rigidity on the auxiliary coupling space. -/
theorem exists_freeBridgeCorollary113_of_source_and_rank_rigidity
    {Dpoly C B M F c : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hB : 1 ≤ B) (hM : 1+2*B ≤ M) (hF : 0 < F) (hc : 0 < c) :
    ∃ R : ℝ,2 ≤ R ∧ ∃ (K : ℕ) (hK : 2 ≤ K),
      ∀ (k : ℕ) (hk : K ≤ k),∀ m : ℕ,k ≤ m+1 → ((m+1:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+1:ℕ):ℝ) →
        ((m+1:ℕ):ℝ)/(k:ℝ)=L^(3/2:ℝ) →
      ∀ Dheight : ℝ,3 ≤ Dheight →
      ∀ {x y : Fin (m+1) → ℝ},StrictAnti x → StrictAnti y →
      ∀ τ : UnitTime,0 < (τ:ℝ) → (τ:ℝ) < 1 → ∀ scale : ℝ,0 < scale →
      let P := freeOrderedBridgeMeasure x y
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Obs : Ω → Block m),Measurable Obs → Q.map Obs=P →
      ∀ {G : Set Ω},MeasurableSet G →
      ∀ (A : Ω → Fin (m+1) → ℝ),Measurable A →
      ∀ (τsource : ℝ) (hτsource : 0 < τsource),B⁻¹ ≤ τsource → τsource ≤ B →
      let hMassPos : 0 < ((m+1:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let μ (ω : Ω) := semicircleFreeConvolutionMeasure
        ((((m+1:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hMassPos) hτsource
      (∀ ω ∈ G,∀ i,A ω i ∈ Icc (-4*B*L) 0) →
      (∀ ω ∈ G,∀ i : Fin (m+1),
        -M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ scale*(Obs ω) i τ ∧
        scale*(Obs ω) i τ ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) →
      (∀ ω ∈ G,∀ i : Fin (m+1),
        let padding := ⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊
        let δ := ((m+1:ℕ):ℝ)^(-Dheight)
        finiteClassicalLocation (μ ω) (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*(Obs ω) i τ:ℝ):EReal) ∧
        ((scale*(Obs ω) i τ:ℝ):EReal) ≤
          finiteClassicalLocation (μ ω) (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) →
      Q.real Gᶜ ≤ F*Real.exp (-c*Real.log ((m+1:ℕ):ℝ)^2) →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+1:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),r q=0) ∧
        (∀ j : ℤ,(⌊Real.log ((m+1:ℕ):ℝ)^6⌋₊:ℤ)+1 ≤ j → j ≤ m+1 →
          finiteClassicalLocation ν (m+1) j ∈
            Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
              ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) ∧
        (∀ q : ℝ,q ≤ -1 → ν.real (Ici q) ≤ R*|q|^(3/2:ℝ)) ∧
        ν.real (Ici R) ≤ R/(k:ℝ)*Real.log ((m+1:ℕ):ℝ)^6 ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+1:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        P (finiteBridgeQuantileEvent m (m+1) τ scale (finiteClassicalLocation ν (m+1)) d 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+1:ℕ):ℝ)^2)) := by
  obtain ⟨R,hR,hProfile⟩ :=
    exists_randomSourceProfile_bounds_of_classical_rank_brackets hB hM
  obtain ⟨K₁,hK₁,hMain⟩ := exists_freeBridgeCorollary113_randomSource_cutoff
    hDpoly hC (by linarith only [hR]) hF hc
  have hLogAt : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp
    ((eventually_two_mul_profileRankShift_le hDpoly).and
      ((eventually_logSixthRankCost_le_one hDpoly).and (hLogAt.eventually_ge_atTop 1)))
  let K := max K₁ K₂
  have hKOne : K₁ ≤ K := le_max_left _ _
  have hKTwo : K₂ ≤ K := le_max_right _ _
  refine ⟨R,hR,K,hK₁.trans hKOne,?_⟩
  intro k hk m hkm hm L hL hLn hAspect Dheight hDheight x y hx hy τ hτ hτ' scale hScale P
    Ω _ Q _ Obs hObs hLaw G hG A hA τsource hτsource hτsourceLower hτsourceUpper hMassPos μ
    hSource hPosition hBand hBad
  let n := m+1
  let p := ⌊Real.log (n:ℝ)^6⌋₊
  let δ := (n:ℝ)^(-Dheight)
  have hK : 0 < k := by omega
  have hKR : 0 < (k:ℝ) := by exact_mod_cast hK
  have hnOne : (1:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hShift := hK₂ k (hKTwo.trans hk)
  have hPK : 2*p ≤ k := hShift.1.2 n hkm hm
  have hPN : 2*p ≤ n := hPK.trans hkm
  have hRankCost : ((p:ℝ)+2)/(k:ℝ) ≤ 1 := hShift.2.1.2 n hkm hm
  have hLog : 1 ≤ Real.log (n:ℝ) := hShift.2.2.trans
    (Real.log_le_log hKR (by exact_mod_cast hkm))
  have hLogPow : 1 ≤ Real.log (n:ℝ)^6 := one_le_pow₀ hLog
  have hδ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnOne (by linarith only [hDheight])
  have hFields := hProfile (Nat.succ_pos m) hK (by omega) hPN A hMassPos hτsource
    hL hτsourceLower hτsourceUpper hδ rfl hAspect hRankCost G
    (fun ω i => scale*(Obs ω) i τ) hSource hPosition hBand
  have hTop (ω : Ω) (hω : ω ∈ G) :
      (∫ z in Ici R,randomEmpiricalConvolutionProfile A hMassPos hτsource ω z) ≤
        R/(k:ℝ)*Real.log (n:ℝ)^6 := by
    have hFloor : (p:ℝ) ≤ Real.log (n:ℝ)^6 := Nat.floor_le (by positivity)
    have hNumerator : (p:ℝ)+1/2 ≤ R*Real.log (n:ℝ)^6 := by
      have hRScaled := mul_le_mul_of_nonneg_right hR (pow_nonneg (zero_le_one.trans hLog) 6)
      linarith only [hFloor,hLogPow,hRScaled]
    exact (hFields ω hω).2.2.2.2.2.trans
      (by simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right hNumerator hKR.le)
  exact hMain k (hKOne.trans hk) m hkm hm L hL hLn Dheight hDheight
    hx hy τ hτ hτ' scale hScale Q Obs hObs hLaw hG A hA τsource hτsource
    (fun ω hω q => ((hFields ω hω).2.2.1 q).2)
    (fun ω hω => (hFields ω hω).2.2.2.1) hBand ((p:ℤ)+1) (by omega)
    (fun ω hω => (hFields ω hω).1)
    (fun q hq ω hω => (hFields ω hω).2.2.2.2.1 q hq) hTop hBad

end
end AggarwalHuang
