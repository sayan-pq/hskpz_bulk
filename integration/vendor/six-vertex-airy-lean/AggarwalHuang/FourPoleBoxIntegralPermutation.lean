import AggarwalHuang.SimplePoleBoxIntegral
import AggarwalHuang.FourPolePairDomination

/-!
# All six pairings of the four native planar box poles

Measure-preserving associators, swaps and transposition place each
shared-coordinate pairing in the proved three-variable form. The two
disjoint pairings factor into the actual planar integrals.
-/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

abbrev FourPoleBoxPoint := (ℝ × ℝ) × (ℝ × ℝ)

def fourPoleBoxK11 (a b : ℝ) (p : FourPoleBoxPoint) : ℝ := simplePoleBoxKernel a b p.1

def fourPoleBoxK12 (a b : ℝ) (p : FourPoleBoxPoint) : ℝ := simplePoleBoxKernel a b (p.1.1,p.2.2)

def fourPoleBoxK21 (a b : ℝ) (p : FourPoleBoxPoint) : ℝ := simplePoleBoxKernel a b (p.2.1,p.1.2)

def fourPoleBoxK22 (a b : ℝ) (p : FourPoleBoxPoint) : ℝ := simplePoleBoxKernel a b p.2

def sharedPoleBoxCoordinateEquiv : FourPoleBoxPoint ≃ᵐ ((ℝ × (ℝ × ℝ)) × ℝ) where
  toFun p := ((p.1.1,(p.1.2,p.2.2)),p.2.1)
  invFun p := ((p.1.1,p.1.2.1),(p.2,p.1.2.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable (fun p : FourPoleBoxPoint => ((p.1.1,(p.1.2,p.2.2)),p.2.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (ℝ × (ℝ × ℝ)) × ℝ => ((p.1.1,p.1.2.1),(p.2,p.1.2.2)))
    fun_prop

theorem measurePreserving_sharedPoleBoxCoordinateEquiv (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving sharedPoleBoxCoordinateEquiv ((μ.prod μ).prod (μ.prod μ))
      ((μ.prod (μ.prod μ)).prod μ) := by
  have h₁ := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have h₂ := (MeasurePreserving.id μ).prod
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ)))
  have h₃ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc μ μ μ).symm MeasurableEquiv.prodAssoc)
  have h₄ := (measurePreserving_prodAssoc μ (μ.prod μ) μ).symm MeasurableEquiv.prodAssoc
  exact h₄.comp (h₃.comp (h₂.comp h₁))

def poleBoxTranspose : FourPoleBoxPoint ≃ᵐ FourPoleBoxPoint :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm MeasurableEquiv.prodComm

@[simp] theorem poleBoxTranspose_apply (p : FourPoleBoxPoint) :
    poleBoxTranspose p=((p.1.2,p.1.1),(p.2.2,p.2.1)) := rfl

@[simp] theorem poleBox_swap_apply (p : FourPoleBoxPoint) :
    (MeasurableEquiv.prodComm : FourPoleBoxPoint ≃ᵐ FourPoleBoxPoint) p=(p.2,p.1) := rfl

theorem measurePreserving_poleBoxTranspose (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving poleBoxTranspose ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) :=
  (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod
    (Measure.measurePreserving_swap (μ := μ) (ν := μ))

theorem poleBox_reindex_integral_bound (μ : Measure ℝ) [SFinite μ]
    (e : FourPoleBoxPoint ≃ᵐ FourPoleBoxPoint)
    (he : MeasurePreserving e ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)))
    (F G : FourPoleBoxPoint → ℝ) {C : ℝ} (hEq : ∀ p,F p=G (e p))
    (hG : Integrable G ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,G p ∂((μ.prod μ).prod (μ.prod μ))) ≤ C) :
    Integrable F ((μ.prod μ).prod (μ.prod μ)) ∧ (∫ p,F p ∂((μ.prod μ).prod (μ.prod μ))) ≤ C := by
  have hFEq : F=(fun p => G (e p)) := funext hEq
  rw [hFEq]
  exact ⟨he.integrable_comp_of_integrable hG.1,(he.integral_comp' G).le.trans hG.2⟩

theorem integrable_fourPoleBox_pair11_12 {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p => fourPoleBoxK11 a b p*fourPoleBoxK12 c d p) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxK11 a b p*fourPoleBoxK12 c d p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 := by
  intro μ
  let B (q : (ℝ × (ℝ × ℝ)) × ℝ) := sharedVariablePoleBoxKernel a b c d q.1
  obtain ⟨hI,hB⟩ := integrable_sharedVariablePoleBox_four_and_integral_le hR a b c d
  have hMP := measurePreserving_sharedPoleBoxCoordinateEquiv μ
  have hInt := hMP.integrable_comp_of_integrable hI
  have hEq : (fun p => fourPoleBoxK11 a b p*fourPoleBoxK12 c d p)=
      (fun p => B (sharedPoleBoxCoordinateEquiv p)) := rfl
  rw [hEq]
  refine ⟨hInt,?_⟩
  rw [hMP.integral_comp' B]
  exact hB.trans (by nlinarith only [sq_nonneg R])

theorem integrable_fourPoleBox_pair11_21 {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p => fourPoleBoxK11 a b p*fourPoleBoxK21 c d p) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxK11 a b p*fourPoleBoxK21 c d p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 := by
  intro μ
  apply poleBox_reindex_integral_bound μ poleBoxTranspose (measurePreserving_poleBoxTranspose μ)
    _ _ (C := 2500*R^2) _ (integrable_fourPoleBox_pair11_12 hR b a d c)
  intro p
  simp only [fourPoleBoxK11,fourPoleBoxK12,fourPoleBoxK21,poleBoxTranspose_apply,simplePoleBoxKernel,verticalPoleSlice,
    add_comm]

theorem integrable_fourPoleBox_pair21_22 {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p => fourPoleBoxK21 a b p*fourPoleBoxK22 c d p) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxK21 a b p*fourPoleBoxK22 c d p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 := by
  intro μ
  apply poleBox_reindex_integral_bound μ MeasurableEquiv.prodComm
    (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ.prod μ))
    _ _ (C := 2500*R^2) _ (integrable_fourPoleBox_pair11_12 hR c d a b)
  intro p
  simp only [fourPoleBoxK11,fourPoleBoxK12,fourPoleBoxK21,fourPoleBoxK22,
    poleBox_swap_apply,mul_comm]

theorem integrable_fourPoleBox_pair12_22 {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p => fourPoleBoxK12 a b p*fourPoleBoxK22 c d p) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxK12 a b p*fourPoleBoxK22 c d p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 := by
  intro μ
  apply poleBox_reindex_integral_bound μ MeasurableEquiv.prodComm
    (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ.prod μ))
    _ _ (C := 2500*R^2) _ (integrable_fourPoleBox_pair11_21 hR c d a b)
  intro p
  simp only [fourPoleBoxK11,fourPoleBoxK12,fourPoleBoxK21,fourPoleBoxK22,
    poleBox_swap_apply,mul_comm]

theorem integrable_fourPoleBox_pair11_22 {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p => fourPoleBoxK11 a b p*fourPoleBoxK22 c d p) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxK11 a b p*fourPoleBoxK22 c d p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 :=
  integrable_disjointPoleBoxKernel_and_integral_le hR a b c d

theorem integrable_fourPoleBox_pair12_21 {R : ℝ} (hR : 0 < R) (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p => fourPoleBoxK12 a b p*fourPoleBoxK21 c d p) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxK12 a b p*fourPoleBoxK21 c d p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 2500*R^2 := by
  intro μ
  apply poleBox_reindex_integral_bound μ crossedPairEquiv (measurePreserving_crossedPairEquiv μ μ μ μ)
    _ _ (C := 2500*R^2) _ (integrable_fourPoleBox_pair11_22 hR a b c d)
  intro p
  rfl

def fourPoleBoxSixPairs (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ) (p : FourPoleBoxPoint) : ℝ :=
  fourPoleBoxK11 a11 b11 p*fourPoleBoxK12 a12 b12 p+
  fourPoleBoxK11 a11 b11 p*fourPoleBoxK21 a21 b21 p+
  fourPoleBoxK11 a11 b11 p*fourPoleBoxK22 a22 b22 p+
  fourPoleBoxK12 a12 b12 p*fourPoleBoxK21 a21 b21 p+
  fourPoleBoxK12 a12 b12 p*fourPoleBoxK22 a22 b22 p+
  fourPoleBoxK21 a21 b21 p*fourPoleBoxK22 a22 b22 p

theorem fourPoleBoxSixPairs_nonneg (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ) (p : FourPoleBoxPoint) :
    0 ≤ fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p := by
  unfold fourPoleBoxSixPairs fourPoleBoxK11 fourPoleBoxK12 fourPoleBoxK21 fourPoleBoxK22
    simplePoleBoxKernel verticalPoleSlice
  positivity

/-- Every pole has its own independent pair of real shifts. The sum of
all six distinct pole pairings is genuinely integrable on the native box. -/
theorem integrable_fourPoleBox_sixPairs_and_integral_le {R : ℝ} (hR : 0 < R)
    (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22)
      ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p
        ∂((μ.prod μ).prod (μ.prod μ))) ≤ 15000*R^2 := by
  intro μ
  let A (p : FourPoleBoxPoint) := fourPoleBoxK11 a11 b11 p*fourPoleBoxK12 a12 b12 p
  let B (p : FourPoleBoxPoint) := fourPoleBoxK11 a11 b11 p*fourPoleBoxK21 a21 b21 p
  let C (p : FourPoleBoxPoint) := fourPoleBoxK11 a11 b11 p*fourPoleBoxK22 a22 b22 p
  let D (p : FourPoleBoxPoint) := fourPoleBoxK12 a12 b12 p*fourPoleBoxK21 a21 b21 p
  let E (p : FourPoleBoxPoint) := fourPoleBoxK12 a12 b12 p*fourPoleBoxK22 a22 b22 p
  let F (p : FourPoleBoxPoint) := fourPoleBoxK21 a21 b21 p*fourPoleBoxK22 a22 b22 p
  obtain ⟨hA,hABound⟩ := integrable_fourPoleBox_pair11_12 hR a11 b11 a12 b12
  obtain ⟨hB,hBBound⟩ := integrable_fourPoleBox_pair11_21 hR a11 b11 a21 b21
  obtain ⟨hC,hCBound⟩ := integrable_fourPoleBox_pair11_22 hR a11 b11 a22 b22
  obtain ⟨hD,hDBound⟩ := integrable_fourPoleBox_pair12_21 hR a12 b12 a21 b21
  obtain ⟨hE,hEBound⟩ := integrable_fourPoleBox_pair12_22 hR a12 b12 a22 b22
  obtain ⟨hF,hFBound⟩ := integrable_fourPoleBox_pair21_22 hR a21 b21 a22 b22
  have hAB : Integrable (fun p => A p+B p) ((μ.prod μ).prod (μ.prod μ)) := hA.add hB
  have hABC : Integrable (fun p => A p+B p+C p) ((μ.prod μ).prod (μ.prod μ)) := hAB.add hC
  have hABCD : Integrable (fun p => A p+B p+C p+D p) ((μ.prod μ).prod (μ.prod μ)) := hABC.add hD
  have hABCDE : Integrable (fun p => A p+B p+C p+D p+E p) ((μ.prod μ).prod (μ.prod μ)) := hABCD.add hE
  have hAll : Integrable (fun p => A p+B p+C p+D p+E p+F p) ((μ.prod μ).prod (μ.prod μ)) := hABCDE.add hF
  change Integrable (fun p => A p+B p+C p+D p+E p+F p) ((μ.prod μ).prod (μ.prod μ)) ∧
    (∫ p,A p+B p+C p+D p+E p+F p ∂((μ.prod μ).prod (μ.prod μ))) ≤ 15000*R^2
  refine ⟨hAll,?_⟩
  rw [integral_add hABCDE hF,integral_add hABCD hE,integral_add hABC hD,
    integral_add hAB hC,integral_add hA hB]
  linarith only [hABound,hBBound,hCBound,hDBound,hEBound,hFBound]

end
end AggarwalHuang
