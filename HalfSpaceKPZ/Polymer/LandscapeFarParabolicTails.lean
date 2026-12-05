module

public import HalfSpaceKPZ.Polymer.LandscapeCompactParabolicTails
public import HalfSpaceKPZ.Polymer.LandscapeFarSlabGeometry
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform bounds on distant spatial slabs of a limiting field -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem tsum_farSlabEnvelope_ne_top (C : ℝ≥0∞) (hC : C ≠ ∞) :
    (∑' n : ℕ, (2 : ℝ≥0∞) * (↑(n+2))^2 * (C * (1/2:ℝ≥0∞)^n)) ≠ ∞ := by
  have hGeom : ‖(1/2:ℝ)‖ < 1 := by rw [Real.norm_of_nonneg (by norm_num)]; norm_num
  have hSum : Summable (fun n : ℕ => 2*((n:ℝ)+2)^2*(1/2:ℝ)^n) := by
    have h₀ := summable_geometric_of_norm_lt_one hGeom
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hGeom
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hGeom
    convert ((h₂.mul_left (2:ℝ)).add (h₁.mul_left (8:ℝ))).add (h₀.mul_left (8:ℝ)) using 1
    ext n
    simp only [pow_one]
    ring
  have he (n : ℕ) : (2 : ℝ≥0∞) * (↑(n+2))^2 * (C * (1/2:ℝ≥0∞)^n) =
      C * ENNReal.ofReal (2*((n:ℝ)+2)^2*(1/2:ℝ)^n) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by norm_num)]
    push_cast
    norm_num [ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_div_of_pos]
    simp only [mul_assoc,mul_comm,mul_left_comm]
  simp_rw [he,ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hC hSum.tsum_ofReal_ne_top

/-- When the starting space coordinate and the two separated time windows
are bounded, the parabolically corrected field has an almost-sure linear
upper bound at sufficiently distant terminal space coordinates. -/
theorem ae_eventually_landscapeParabolicField_far_terminal_le
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    {R l₀ l₁ r₀ r₁ : ℝ} (hR : 0 ≤ R) (hSep : l₁ < r₀)
    (hl : l₁-l₀ ≤ 1) (hr : r₁-r₀ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂ν, ∃ M : ℕ,
      ∀ e : SHEEndpointDomain univ, |e.val.1.1| ≤ R → e.val.1.2 ∈ Icc l₀ l₁ →
        e.val.2.2 ∈ Icc r₀ r₁ → (M:ℝ) ≤ |e.val.2.1| →
        |landscapeParabolicField (L ω) e| ≤ B*(|e.val.2.1|+1) := by
  classical
  let K := landscapeShearReference (R+1+1/(r₀-l₁)) l₀ l₁ r₀ r₁
  have hK : IsCompact K := isCompact_landscapeShearReference _ _ _ _ _ hSep
  obtain ⟨B,hB,C,hC,hTail⟩ := exists_landscapeParabolicField_compact_exp_tail_of_tendstoInDistribution
    Z mZ hLaw T hT hScale X hX L hL K hK
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hTail
  let J (n : ℕ) := Bool × Fin (n+2) × Fin (n+2)
  let j (n : ℕ) (b : Bool) : ℝ := if b then n else -((n:ℝ)+1)
  let p (n : ℕ) (a : J n) := landscapeFarSlabShear l₀ l₁ r₀ r₁ (j n a.1) (n+1) a.2.1 a.2.2
  let A (n : ℕ) : Set C(SHEEndpointDomain univ,ℝ) :=
    {F | ∃ e ∈ K, B*((n:ℝ)+1) < |F e|}
  have mA (n : ℕ) : MeasurableSet (A n) := by
    apply IsOpen.measurableSet
    have he : A n = ⋃ e : K, {F : C(SHEEndpointDomain univ,ℝ) | B*((n:ℝ)+1) < |F e|} := by
      ext F
      rw [mem_iUnion]
      exact ⟨fun ⟨e,he,h⟩ => ⟨⟨e,he⟩,h⟩, fun ⟨e,h⟩ => ⟨e.val,e.property,h⟩⟩
    rw [he]
    exact isOpen_iUnion fun e => isOpen_lt continuous_const
      ((continuous_eval_const e.val).abs)
  let P := landscapeParabolicField ∘ L
  have mP : AEMeasurable P ν := continuous_landscapeParabolicField.measurable.comp_aemeasurable hL.aemeasurable_limit
  let E (n : ℕ) (a : J n) := (landscapeShearedField (-(p n a).1) (-(p n a).2) ∘ P) ⁻¹' A n
  have hE (n : ℕ) (hn : n₀ ≤ n) (a : J n) : ν (E n a) ≤ C*(1/2:ℝ≥0∞)^n := by
    have hEq := map_landscapeParabolicField_shear_eq_of_tendstoInDistribution Z
      (-(p n a).1) (-(p n a).2) T hT X mX hX L hL
    have mQ := (continuous_landscapeShearedField (-(p n a).1) (-(p n a).2)).measurable.comp_aemeasurable mP
    change ν ((landscapeShearedField (-(p n a).1) (-(p n a).2) ∘ P) ⁻¹' A n) ≤ _
    rw [← Measure.map_apply_of_aemeasurable mQ (mA n),hEq,
      Measure.map_apply_of_aemeasurable mP (mA n)]
    exact hn₀ n hn
  let D (n : ℕ) : Set Ω := if n₀ ≤ n then ⋃ a : J n, E n a else ∅
  have hD (n : ℕ) : ν (D n) ≤ (2 : ℝ≥0∞) * (↑(n+2))^2 * (C * (1/2:ℝ≥0∞)^n) := by
    by_cases hn : n₀ ≤ n
    · rw [show D n = ⋃ a : J n, E n a from ite_eq_left hn]
      calc
        _ ≤ ∑' a : J n, ν (E n a) := measure_iUnion_le _
        _ ≤ ∑' _ : J n, C*(1/2:ℝ≥0∞)^n := tsum_le_tsum (hE n hn)
        _ = _ := by
          rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          simp [J,pow_two,mul_assoc]
    · simp [D,hn]
  have hs : (∑' n : ℕ, ν (D n)) ≠ ∞ := ne_top_of_le_ne_top
    (tsum_farSlabEnvelope_ne_top C hC) (tsum_le_tsum hD)
  refine ⟨B,hB,?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hω
  obtain ⟨M,hM⟩ := eventually_atTop.1 hω
  refine ⟨max n₀ M,?_⟩
  intro e hx ht₀ ht₁ hFar
  let n := ⌊|e.val.2.1|⌋₊
  have hn : max n₀ M ≤ n := Nat.le_floor hFar
  have hn₁ : (n:ℝ) ≤ |e.val.2.1| := Nat.floor_le (abs_nonneg _)
  have hn₂ : |e.val.2.1| < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : ∃ b : Bool, e.val.2.1 ∈ Icc (j n b) (j n b+1) ∧ |j n b| ≤ ((n+1:ℕ):ℝ) := by
    by_cases hSign : 0 ≤ e.val.2.1
    · rw [abs_of_nonneg hSign] at hn₁ hn₂
      refine ⟨true,⟨hn₁,hn₂.le⟩,?_⟩
      simp [j]
    · rw [abs_of_neg (lt_of_not_ge hSign)] at hn₁ hn₂
      refine ⟨false,⟨?_,?_⟩,?_⟩
      · simp only [j,Bool.false_eq_true,ite_false]; linarith
      · simp only [j,Bool.false_eq_true,ite_false]; linarith
      · simp only [j,Bool.false_eq_true,ite_false,abs_neg,Nat.cast_add,Nat.cast_one]
        rw [abs_of_nonneg (by positivity)]
  obtain ⟨b,hy,hj⟩ := hb
  obtain ⟨i,k,hK'⟩ := exists_landscapeFarSlabShear_mem_reference hR hSep hl hr
    (Nat.succ_pos n) hj e hx hy ht₀ ht₁
  let a : J n := (b,i,k)
  let e' := spatialAffineSHEEndpoint 1 (p n a).1 (p n a).2 e
  have he' : e' ∈ K := hK'
  have hNo : ω ∉ E n a := by
    intro h
    apply hM n ((le_max_right n₀ M).trans hn)
    rw [show D n = ⋃ a : J n, E n a from ite_eq_left ((le_max_left n₀ M).trans hn)]
    exact mem_iUnion.mpr ⟨a,h⟩
  have hbound : |landscapeParabolicField (L ω) e| ≤ B*((n:ℝ)+1) := by
    by_contra! h
    apply hNo
    refine ⟨e',he',?_⟩
    change B*((n:ℝ)+1) < |landscapeParabolicField (L ω)
      (spatialAffineSHEEndpoint 1 (-(p n a).1) (-(p n a).2) e')|
    rwa [spatialAffineSHEEndpoint_one_inverse]
  exact hbound.trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)

end HalfSpaceKPZ.Polymer
