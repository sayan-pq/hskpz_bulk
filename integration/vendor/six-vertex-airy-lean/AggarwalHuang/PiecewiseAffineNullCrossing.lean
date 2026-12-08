import AggarwalHuang.DysonAffineNativeArc
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Almost-everywhere nonvanishing of a piecewise affine crossing

An injective core coordinate contributes at most one zero. Finite
exceptional points and that core fiber are null for real volume.
-/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem ae_ne_zero_of_finite_exceptions_and_injective_core
    (f g : ℝ → ℝ) (A B c d : ℝ) (E : Set ℝ) (hE : E.Finite)
    (hg : InjOn g (Icc c d))
    (hZero : ∀ q ∈ Ioc A B,f q=0 → q ∈ E ∨ (q ∈ Icc c d ∧ g q=0)) :
    ∀ᵐ q ∂volume.restrict (Ioc A B),f q ≠ 0 := by
  let S : Set ℝ := {q | q ∈ Icc c d ∧ g q=0}
  have hS : S.Subsingleton := by
    intro q hq r hr
    exact hg hq.1 hr.1 (hq.2.trans hr.2.symm)
  have hFinite : (E ∪ S).Finite := hE.union hS.finite
  have hNull : ∀ᵐ q ∂volume.restrict (Ioc A B),q ∉ E ∪ S := by
    apply ae_iff.mpr
    simp only [not_not]
    exact hFinite.measure_zero (volume.restrict (Ioc A B))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hNull] with q hq hNo
  intro hf
  exact hNo (hZero q hq hf)

theorem injective_affineIntervalParameter {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    Function.Injective (affineIntervalParameter a b c d) := by
  intro q r h
  unfold affineIntervalParameter at h
  have h1 : (b-a)*(q-c)/(d-c)=(b-a)*(r-c)/(d-c) := add_left_cancel h
  have h2 : (b-a)*(q-c)=(b-a)*(r-c) :=
    (div_left_inj' (sub_ne_zero.mpr hcd.symm)).mp h1
  have h3 : q-c=r-c := mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) h2
  linarith

/-- The two exterior pieces avoid zero and the affine core has a
nonzero slope, so its complete zero set is null. -/
theorem ae_ne_zero_of_three_piece_affine_core
    (f : ℝ → ℝ) {A B c d a b : ℝ}
    (hab : a < b) (hcd : c < d)
    (hLeft : ∀ q ∈ Icc A c,f q ≠ 0)
    (hRight : ∀ q ∈ Icc d B,f q ≠ 0)
    (hCore : ∀ q ∈ Icc c d,f q=0 ↔ affineIntervalParameter a b c d q=0) :
    ∀ᵐ q ∂volume.restrict (Ioc A B),f q ≠ 0 := by
  apply ae_ne_zero_of_finite_exceptions_and_injective_core f
    (affineIntervalParameter a b c d) A B c d ∅ finite_empty
    (injective_affineIntervalParameter hab.ne hcd.ne).injOn
  intro q hq hZero
  by_cases hqc : q ≤ c
  · exact False.elim (hLeft q ⟨hq.1.le,hqc⟩ hZero)
  · by_cases hdq : d ≤ q
    · exact False.elim (hRight q ⟨hdq,hq.2⟩ hZero)
    · exact Or.inr ⟨⟨(lt_of_not_ge hqc).le,(lt_of_not_ge hdq).le⟩,
        (hCore q ⟨(lt_of_not_ge hqc).le,(lt_of_not_ge hdq).le⟩).mp hZero⟩

/-- The usual negative-to-positive affine core is a specialization. -/
theorem ae_ne_zero_of_negative_positive_affine_core
    (f : ℝ → ℝ) {A B c d a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hcd : c < d)
    (hLeft : ∀ q ∈ Icc A c,f q ≠ 0)
    (hRight : ∀ q ∈ Icc d B,f q ≠ 0)
    (hCore : ∀ q ∈ Icc c d,f q=0 ↔ affineIntervalParameter a b c d q=0) :
    ∀ᵐ q ∂volume.restrict (Ioc A B),f q ≠ 0 :=
  ae_ne_zero_of_three_piece_affine_core f (ha.trans hb) hcd hLeft hRight hCore

end
end AggarwalHuang
