module

public import HalfSpaceKPZ.Polymer.HermiteOUFinitePathLaw

import Mathlib.MeasureTheory.Measure.Continuity

/-! # Compact-cut determinants for the actual OU maxima law -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The scalar Hermite pairing with cuts imposed at each observation time. -/
@[expose] def hermiteCompactPairing (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (S : ℕ → Set ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  compactChainPairing S (ouMehlerPropagator r) (fun i : Fin n ↦ gaussianHermiteFunction i.val)
    k (fun i : Fin n ↦ gaussianHermiteFunction i.val)

/-- The actual OU path mass of compact configuration cuts is the
determinant of the scalar Hermite pairing with those cuts. -/
theorem noncollidingOUChain_real_compactCut (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1)
    (S : ℕ → Set ℝ) (hS : ∀ j, IsCompact (S j)) :
    (noncollidingOUChain n r).real
      {ω | (fun i : Fin (k+1) ↦ ω i.val) ∈ configurationPathCut S} =
      (hermiteCompactPairing n k r S).det / ∏ j : Fin k, ∏ i : Fin n, (r j.val : ℝ)^i.val := by
  let X := Fin (k+1) → Fin n → ℝ
  let C : Set X := configurationPathCut S
  let μ := noncollidingOUChain n r
  let P (ω : ℕ → Fin n → ℝ) (i : Fin (k+1)) := ω i.val
  let f : X → ℝ≥0∞ := C.indicator 1
  let D : X → ℝ := noncollidingOUPathDensity r
  have hC : IsCompact C := isCompact_configurationPathCut hS
  have mC := hC.measurableSet
  have mP : Measurable P := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mF : Measurable f := measurable_const.indicator mC
  have hMass := lintegral_noncollidingOUChain_prefix n k r f mF
  change (∫⁻ ω, f (P ω) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (D x) * f x ∂Measure.pi (fun _ ↦ Measure.pi fun _ ↦ volume) at hMass
  have hf (ω) : f (P ω) = (P ⁻¹' C).indicator 1 ω := by
    by_cases h : P ω ∈ C <;> simp [f, h]
  have hD (x : X) : ENNReal.ofReal (D x) * f x = C.indicator (fun x ↦ ENNReal.ofReal (D x)) x := by
    by_cases h : x ∈ C <;> simp [f,h]
  have hInt : IntegrableOn D C :=
    (continuous_noncollidingOUPathDensity r).continuousOn.integrableOn_compact hC
  have hNonneg : ∀ x, 0 ≤ D x := noncollidingOUPathDensity_nonneg r
  simp_rw [hf, hD] at hMass
  rw [lintegral_indicator_one (mP mC), lintegral_indicator mC] at hMass
  change μ (P ⁻¹' C) = ∫⁻ x in C, ENNReal.ofReal (D x) at hMass
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg)] at hMass
  have hReal : μ.real (P ⁻¹' C) = ∫ x in C, D x := by
    unfold Measure.real
    rw [hMass, ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
  change μ.real (P ⁻¹' C) = _
  rw [hReal]
  unfold D C
  simp_rw [noncollidingOUPathDensity_eq_chainDeterminantProduct, integral_div]
  rw [integral_chainDeterminantProduct_compact k S hS
    (fun i : Fin n ↦ gaussianHermiteFunction i.val) (fun i : Fin n ↦ gaussianHermiteFunction i.val)
    (ouMehlerPropagator r)
    (fun _ ↦ continuous_gaussianHermiteFunction _) (fun _ ↦ continuous_gaussianHermiteFunction _)
    (fun j ↦ continuous_symmetricMehlerKernel (-Real.log (r j)))]
  unfold ouTransitionNormalizer hermiteCompactPairing
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← pow_succ',
    mul_div_mul_left _ _ (by positivity)]

private theorem measurable_set_maxima_le {k : ℕ} (b : Fin (k+1) → ℝ) :
    MeasurableSet (Iic b) := by
  rw [show Iic b = ⋂ i, {x : Fin (k+1) → ℝ | x i ≤ b i} by ext; simp [Pi.le_def]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const

/-- The maxima CDF is the limit of compact-cut determinant probabilities as
the lower cut recedes to minus infinity. -/
theorem tendsto_hermiteCompactPairing_noncollidingOUMaximaLaw (n k : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) (B : ℕ → ℝ) (shift scale : ℝ) (hscale : 0 < scale) :
    Tendsto (fun m : ℕ ↦
      (hermiteCompactPairing (n+1) k r (fun j ↦ Icc (-(m:ℝ)) (B j))).det /
        ∏ j : Fin k, ∏ i : Fin (n+1), (r j.val : ℝ)^i.val) atTop
      (𝓝 ((noncollidingOUMaximaLaw n r (Fin.val : Fin (k+1) → ℕ) shift scale).real
        (Iic fun j ↦ scale*(B j.val-shift)))) := by
  let μ := noncollidingOUChain (n+1) r
  let A (m : ℕ) : Set (ℕ → Fin (n+1) → ℝ) :=
    {ω | (fun i : Fin (k+1) ↦ ω i.val) ∈ configurationPathCut (fun j ↦ Icc (-(m:ℝ)) (B j))}
  let T : Set (ℕ → Fin (n+1) → ℝ) := {ω | ∀ j : Fin (k+1), ∀ i, ω j.val i ≤ B j.val}
  have hA (m : ℕ) (ω) :
      ω ∈ A m ↔ ∀ j : Fin (k+1), ∀ i, -(m:ℝ) ≤ ω j.val i ∧ ω j.val i ≤ B j.val := by
    simp [A, configurationPathCut, Pi.le_def, forall_and]
  have hm : Monotone A := by
    intro u v huv ω hω
    rw [hA] at hω ⊢
    intro j i
    exact ⟨(neg_le_neg (Nat.cast_le.mpr huv)).trans (hω j i).1,(hω j i).2⟩
  have hUnion : (⋃ m, A m) = T := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨m,hm⟩ j i
      exact ((hA m ω).mp hm j i).2
    · intro hω
      obtain ⟨L,hL⟩ := Finite.bddBelow_range (fun p : Fin (k+1) × Fin (n+1) ↦ ω p.1.val p.2)
      obtain ⟨m,hm⟩ := exists_nat_ge (-L)
      have hML : -(m:ℝ) ≤ L := by linarith
      exact ⟨m,(hA m ω).mpr fun j i ↦ ⟨hML.trans (hL (mem_range_self (j,i))), hω j i⟩⟩
  have hLim := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hUnion] at hLim
  have hR := (ENNReal.continuousAt_toReal (measure_ne_top μ T)).tendsto.comp hLim
  have hStep (m : ℕ) : μ.real (A m) =
      (hermiteCompactPairing (n+1) k r (fun j ↦ Icc (-(m:ℝ)) (B j))).det /
        ∏ j : Fin k, ∏ i : Fin (n+1), (r j.val : ℝ)^i.val :=
    noncollidingOUChain_real_compactCut _ _ r _ (fun _ ↦ isCompact_Icc)
  let M (ω : ℕ → Fin (n+1) → ℝ) (j : Fin (k+1)) :=
    scale*(configurationMaximum (ω j.val)-shift)
  have mM : Measurable M := Measurable.of_eval fun _ ↦
    (((measurable_configurationMaximum n).comp (measurable_pi_apply _)).sub_const _).const_mul _
  have heq : M ⁻¹' Iic (fun j ↦ scale*(B j.val-shift)) = T := by
    ext ω
    simp only [mem_preimage, mem_Iic, Pi.le_def, T, Set.mem_ofPred_eq, M, mul_le_mul_iff_right₀ hscale,
      sub_le_sub_iff_right, configurationMaximum_le_iff]
  have hMax : (noncollidingOUMaximaLaw n r (Fin.val : Fin (k+1) → ℕ) shift scale).real
      (Iic fun j ↦ scale*(B j.val-shift)) = μ.real T := by
    unfold Measure.real
    change (μ.map M (Iic fun j ↦ scale*(B j.val-shift))).toReal = _
    rw [Measure.map_apply mM (measurable_set_maxima_le _),heq]
  rw [hMax]
  exact hR.congr' (Eventually.of_forall hStep)

/-- The determinant used to normalize a symmetric compact cut converges to
the uncut OU normalizer. -/
theorem tendsto_det_hermiteCompactPairing_symmetric_cut (n k : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (hermiteCompactPairing n k r (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))).det)
      atTop (𝓝 (∏ j : Fin k, ∏ i : Fin n, (r j.val : ℝ)^i.val)) := by
  let μ := noncollidingOUChain n r
  let A (m : ℕ) : Set (ℕ → Fin n → ℝ) :=
    {ω | (fun i : Fin (k+1) ↦ ω i.val) ∈ configurationPathCut (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))}
  let Z := ∏ j : Fin k, ∏ i : Fin n, (r j.val : ℝ)^i.val
  have hAZ (m : ℕ) (ω : ℕ → Fin n → ℝ) :
      ω ∈ A m ↔ ∀ j : Fin (k+1), ∀ i : Fin n, |ω j.val i| ≤ (m:ℝ) := by
    simp [A, configurationPathCut, Pi.le_def, forall_and, abs_le]
  have hm : Monotone A := by
    intro u v huv ω hω
    rw [hAZ] at hω ⊢
    exact fun j i ↦ (hω j i).trans (Nat.cast_le.mpr huv)
  have hUnion : (⋃ m, A m) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun p : Fin (k+1) × Fin n ↦ |ω p.1.val p.2|)
    obtain ⟨m,hm⟩ := exists_nat_ge L
    exact mem_iUnion.mpr ⟨m,(hAZ m ω).mpr fun j i ↦ (hL (mem_range_self (j,i))).trans hm⟩
  have hLim := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hUnion, measure_univ] at hLim
  have hR : Tendsto (fun m ↦ μ.real (A m)) atTop (𝓝 1) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hLim
  have hZ : 0 < Z := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (r j.val).property.1 _
  have hStep (m : ℕ) :
      μ.real (A m) * Z = (hermiteCompactPairing n k r (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))).det := by
    change (noncollidingOUChain n r).real
      {ω | (fun i : Fin (k+1) ↦ ω i.val) ∈ configurationPathCut (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))} * Z = _
    rw [noncollidingOUChain_real_compactCut n k r _ (fun _ ↦ isCompact_Icc)]
    exact div_mul_cancel₀ _ hZ.ne'
  exact (by simpa only [one_mul] using hR.mul_const Z :
    Tendsto (fun m ↦ μ.real (A m) * Z) atTop (𝓝 Z)).congr' (Eventually.of_forall hStep)

/-- Sufficiently large symmetric compact cuts have a nonsingular normalization matrix. -/
theorem eventually_det_hermiteCompactPairing_symmetric_cut_pos (n k : ℕ)
    (r : ℕ → Ioo (0:ℝ) 1) :
    ∀ᶠ m : ℕ in atTop, 0 < (hermiteCompactPairing n k r (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))).det :=
  (tendsto_det_hermiteCompactPairing_symmetric_cut n k r).eventually_const_lt
    (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (r j.val).property.1 i.val)

end HalfSpaceKPZ.Polymer
