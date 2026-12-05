module

public import HalfSpaceKPZ.Polymer.LandscapeFourCoordinateEstimate

/-! # Summable four-coordinate dyadic grid failures -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A family with at most a fixed multiple of `2^(4*n)` endpoint pairs
has a summable dyadic failure probability across the four coordinates. -/
theorem exists_landscapeSHE_fourCoordinate_dyadicGrid_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    {lo hi R₀ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hR₀ : 0 ≤ R₀) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop, ∀ {T : ℝ} (hT : 0 < T), 1 ≤ T → 4 ≤ (T*lo/2)^(1/3:ℝ) →
      ∀ {I : Type} [Fintype I] (M : ℕ), Fintype.card I ≤ M*2^(4*n) →
      ∀ (e f : I → SHEEndpointDomain univ),
      (∀ i,
        let a := (e i).val.1
        let b := (e i).val.2
        let a' := (f i).val.1
        let b' := (f i).val.2
        |a.1| ≤ R₀ ∧ |a'.1| ≤ R₀ ∧ |b.1| ≤ R₀ ∧ |b'.1| ≤ R₀ ∧
        lo ≤ min b.2 b'.2-max a.2 a'.2 ∧ max b.2 b'.2-min a.2 a'.2 ≤ hi ∧
        |a.1-a'.1| ≤ 1/(2:ℝ)^n ∧ |b.1-b'.1| ≤ 1/(2:ℝ)^n ∧
        |a.2-a'.2| ≤ 1/(2:ℝ)^n ∧ |b.2-b'.2| ≤ 1/(2:ℝ)^n) →
      whiteNoiseLaw {ω | ∃ i : I, B/(((2:ℝ)^n)^(1/16:ℝ)) <
        |landscapeSHEHeight Z hT (f i) ω-landscapeSHEHeight Z hT (e i) ω|} ≤
        (M:ℝ≥0∞)*C*(1/2:ℝ≥0∞)^n := by
  obtain ⟨B,hB,C,hC,hTail⟩ := exists_landscapeSHE_fourCoordinate_grid_bound_of_crossoverLaw
    Z mZ hLaw hlo hhi hR₀ 40 (by norm_num)
  refine ⟨B,hB,C,hC,?_⟩
  let A (n : ℕ) := ((2:ℝ)^n)^(1/16:ℝ)
  have hA : Tendsto A atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  filter_upwards [hA.eventually hTail] with n hn
  intro T hT hT₁ hκ I _ M hI e f hBox
  have hAn : 0 < A n := by unfold A; positivity
  have hPow : (A n)^16 = (2:ℝ)^n := by
    unfold A
    rw [← rpow_mul_natCast (by positivity),show (1/16:ℝ)*↑(16:ℕ)=1 by norm_num,rpow_one]
  let E (i : I) := {ω | B/A n < |landscapeSHEHeight Z hT (f i) ω-landscapeSHEHeight Z hT (e i) ω|}
  have hE (i : I) : whiteNoiseLaw (E i) ≤ C/(ENNReal.ofReal (A n))^80 := by
    obtain ⟨hx,hx',hy,hy',hlo',hhi',hxx,hyy,hss,htt⟩ := hBox i
    exact hn hT hT₁ hκ (e i).val.1.1 (f i).val.1.1 (e i).val.2.1 (f i).val.2.1
      (e i).val.1.2 (f i).val.1.2 (e i).val.2.2 (f i).val.2.2 hx hx' hy hy' hlo' hhi'
      (hPow.symm ▸ hxx) (hPow.symm ▸ hyy) (hPow.symm ▸ hss) (hPow.symm ▸ htt)
      (e i).property.2.2 (f i).property.2.2
  have hSet : {ω | ∃ i : I, B/A n <
      |landscapeSHEHeight Z hT (f i) ω-landscapeSHEHeight Z hT (e i) ω|} = ⋃ i, E i := by
    ext ω
    simp only [mem_iUnion,mem_ofPred_eq,E]
  let b := (2:ℝ≥0∞)^n
  have hb : b ≠ 0 := by unfold b; positivity
  have hb' : b ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hDen : (ENNReal.ofReal (A n))^80 = b^5 := by
    rw [show (80:ℕ) = 16*5 by decide,pow_mul,← ENNReal.ofReal_pow hAn.le,hPow,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  have hCard : (Fintype.card I : ℝ≥0∞) ≤ (M:ℝ≥0∞)*b^4 := by
    unfold b
    rw [← pow_mul,Nat.mul_comm n 4]
    exact_mod_cast hI
  rw [hSet]
  calc
    _ ≤ ∑' i, whiteNoiseLaw (E i) := measure_iUnion_le E
    _ ≤ ∑' _i : I, C/(ENNReal.ofReal (A n))^80 := tsum_le_tsum hE
    _ = (Fintype.card I : ℝ≥0∞)*(C/b^5) := by
      rw [hDen,tsum_fintype]
      simp [nsmul_eq_mul]
    _ ≤ ((M:ℝ≥0∞)*b^4)*(C/b^5) := mul_le_mul hCard le_rfl bot_le bot_le
    _ = _ := by
      rw [mul_assoc (M:ℝ≥0∞) (b^4),mul_assoc (M:ℝ≥0∞) C]
      congr 1
      rw [div_eq_mul_inv,show b^5 = b^4*b from pow_succ b 4,
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ hb)) (Or.inl (ENNReal.pow_ne_top hb')),
        mul_left_comm (b^4) C,← mul_assoc (b^4),
        ENNReal.mul_inv_cancel (pow_ne_zero _ hb) (ENNReal.pow_ne_top hb'),one_mul]
      unfold b
      rw [ENNReal.inv_pow,one_div]

end HalfSpaceKPZ.Polymer
