module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberUniformLimit
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Weak convergence of the actual rank-three hidden fiber measures -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- Lebesgue volume of the descending rank-three interlacing fiber. -/
theorem volume_real_rankThreeHiddenFiber {A B C : ℝ} (hBA : B < A) (hCB : C < B) :
    volume.real (rankThreeHiddenFiber A B C) = (A-B)*(B-C)*(A-C)/2 := by
  let h (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let s (_ : ℕ) : ℝ := 0
  let a (x : ℝ) (n : ℕ) := ⌊x/h n⌋
  have hpos (n : ℕ) : 0 < h n := by unfold h; positivity
  have hInf : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hzero : Tendsto h atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hInf
  have hTop (x : ℝ) : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (a x n)) atTop (𝓝 x) := by
    have hLower : Tendsto (fun n ↦ x-h n) atTop (𝓝 x) := by
      simpa only [sub_zero] using hzero.const_sub x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds ?_ ?_
    · intro n
      have he : x < rankThreeAffineCoordinate (h n) (s n) (a x n)+h n := by
        simpa only [rankThreeAffineHidden,rankThreeFloorArray,s,a,sub_zero] using
          (rankThreeAffineHidden_floorArray_bounds (hpos n) 0 0 0 0 (x,0,0)).1.2
      linarith
    · intro n
      simpa only [rankThreeAffineHidden,rankThreeFloorArray,s,a,sub_zero] using
        (rankThreeAffineHidden_floorArray_bounds (hpos n) 0 0 0 0 (x,0,0)).1.1
  have hCard := tendsto_rankThreeFiber_scaledCard hpos hzero (hTop A) (hTop B) (hTop C) hBA hCB
  have hMass := tendsto_rankThreeFiber_sum_mul_mesh_cube hpos hzero (hTop A) (hTop B) (hTop C)
    (f := fun _ ↦ (1:ℝ)) continuous_const (M := 1) zero_le_one (fun _ ↦ by simp)
  apply tendsto_nhds_unique _ hCard
  simpa [setIntegral_const,smul_eq_mul] using hMass

/-- The normalized finite hidden measure, extended by a point mass at
the origin when the integral fiber is empty. -/
@[expose] def rankThreeDiscreteHiddenMeasure (h s : ℝ) (a b c : ℤ) : Measure RankThreeHidden :=
  let S := RankThreeIntegralArray.fiber a b c
  if S.Nonempty then (S.card:ℝ≥0∞)⁻¹ • ∑ q ∈ S, Measure.dirac (rankThreeAffineHidden h s q)
  else Measure.dirac (0,0,0)

/-- The normalized uniform law on the discrete rank-three fiber. -/
def rankThreeDiscreteHiddenLaw (h s : ℝ) (a b c : ℤ) : ProbabilityMeasure RankThreeHidden := by
  let S := RankThreeIntegralArray.fiber a b c
  refine ⟨rankThreeDiscreteHiddenMeasure h s a b c,⟨?_⟩⟩
  by_cases hS : S.Nonempty
  · have hCard : (S.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    simpa [rankThreeDiscreteHiddenMeasure,S,hS] using
      (ENNReal.inv_mul_cancel hCard (ENNReal.natCast_ne_top S.card))
  · have hS' : ¬(RankThreeIntegralArray.fiber a b c).Nonempty := hS
    simp [rankThreeDiscreteHiddenMeasure,hS']

theorem integral_rankThreeDiscreteHiddenLaw_of_nonempty (h s : ℝ) (a b c : ℤ)
    (hS : (RankThreeIntegralArray.fiber a b c).Nonempty)
    (f : RankThreeHidden →ᵇ ℝ) :
    (∫ z, f z ∂(rankThreeDiscreteHiddenLaw h s a b c : Measure RankThreeHidden)) =
      (∑ q ∈ RankThreeIntegralArray.fiber a b c, f (rankThreeAffineHidden h s q)) /
        ((RankThreeIntegralArray.fiber a b c).card:ℝ) := by
  change (∫ z, f z ∂rankThreeDiscreteHiddenMeasure h s a b c) = _
  simp only [rankThreeDiscreteHiddenMeasure,ite_eq_left hS]
  rw [integral_smul_measure,integral_finsetSum_measure]
  · simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
    rw [div_eq_inv_mul]
  · intro q _
    exact integrable_dirac (by finiteness)

private theorem volume_rankThreeHiddenFiber_ne_top (A B C : ℝ) :
    volume (rankThreeHiddenFiber A B C) ≠ ∞ := by
  let I := Icc C A
  have hsub : rankThreeHiddenFiber A B C ⊆ I ×ˢ (I ×ˢ I) := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hz
    exact ⟨⟨by linarith,h₄⟩,⟨h₁,by linarith⟩,⟨by linarith,by linarith⟩⟩
  apply ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
  simp only [I,Real.volume_Icc]
  finiteness

/-- Uniform probability measure on the hidden continuum fiber. -/
def rankThreeContinuumHiddenLaw {A B C : ℝ} (hBA : B < A) (hCB : C < B) :
    ProbabilityMeasure RankThreeHidden := by
  let S := rankThreeHiddenFiber A B C
  have hS : MeasurableSet S := measurableSet_rankThreeHiddenFiber A B C
  have hPos : 0 < volume.real S := by
    change 0 < volume.real (rankThreeHiddenFiber A B C)
    rw [volume_real_rankThreeHiddenFiber hBA hCB]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hBA) (sub_pos.mpr hCB))
      (sub_pos.mpr (hCB.trans hBA))) (by norm_num)
  have hNZ : volume S ≠ 0 := by
    intro h
    rw [MeasureTheory.measureReal_def,h,ENNReal.toReal_zero] at hPos
    exact lt_irrefl _ hPos
  refine ⟨(volume S)⁻¹ • volume.restrict S,⟨?_⟩⟩
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact ENNReal.inv_mul_cancel hNZ (volume_rankThreeHiddenFiber_ne_top A B C)

theorem integral_rankThreeContinuumHiddenLaw {A B C : ℝ} (hBA : B < A) (hCB : C < B)
    (f : RankThreeHidden → ℝ) :
    (∫ z, f z ∂(rankThreeContinuumHiddenLaw hBA hCB : Measure RankThreeHidden)) =
      (∫ z in rankThreeHiddenFiber A B C,f z) / volume.real (rankThreeHiddenFiber A B C) := by
  rw [rankThreeContinuumHiddenLaw]
  change (∫ z, f z ∂(_ • volume.restrict (rankThreeHiddenFiber A B C))) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
  rfl

/-- The normalized probability measures on the actual scaled lattice
fibers converge weakly to the normalized continuum fiber. -/
theorem tendsto_rankThreeDiscreteHiddenLaw
    {h s : ℕ → ℝ} {a b c : ℕ → ℤ} {A B C : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (a n)) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (b n)) atTop (𝓝 B))
    (hC : Tendsto (fun n ↦ rankThreeAffineCoordinate (h n) (s n) (c n)) atTop (𝓝 C))
    (hBA : B < A) (hCB : C < B) :
    Tendsto (fun n ↦ rankThreeDiscreteHiddenLaw (h n) (s n) (a n) (b n) (c n)) atTop
      (𝓝 (rankThreeContinuumHiddenLaw hBA hCB)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [integral_rankThreeContinuumHiddenLaw hBA hCB]
  have hCard := tendsto_rankThreeFiber_scaledCard hpos hzero hA hB hC hBA hCB
  have hP : 0 < (A-B)*(B-C)*(A-C)/2 :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hBA) (sub_pos.mpr hCB)) (sub_pos.mpr (hCB.trans hBA))) (by norm_num)
  have hMean := tendsto_rankThreeFiber_uniformMean hpos hzero hA hB hC hBA hCB
    f.continuous (norm_nonneg f) f.norm_coe_le_norm
  apply hMean.congr'
  filter_upwards [hCard.eventually_const_lt hP] with n hn
  have hNZ : (RankThreeIntegralArray.fiber (a n) (b n) (c n)).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (pos_of_mul_pos_right hn (pow_nonneg (hpos n).le 3))
  exact (integral_rankThreeDiscreteHiddenLaw_of_nonempty (h n) (s n) (a n) (b n) (c n) hNZ f).symm

end HalfSpaceKPZ.Polymer
