import AggarwalHuang.FourPolePlanarDomination
import AggarwalHuang.FourPoleBoxAmbientIntegral

/-! # Uniform integral bounds on one four-pole scale annulus -/

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem ae_fourPole_first_coordinates_ne (a b c d : ℝ) :
    ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume,
      p.1.1 ≠ a ∧ p.1.1 ≠ b ∧ p.2.1 ≠ c ∧ p.2.1 ≠ d := by
  have hNe (v : ℝ) : ∀ᵐ q : ℝ ∂volume,q ≠ v := by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton v).ae_notMem (volume : Measure ℝ)
  have hA : ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume,p.1.1 ≠ a :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (hNe a))
  have hB : ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume,p.1.1 ≠ b :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (hNe b))
  have hC : ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume,p.2.1 ≠ c :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hNe c))
  have hD : ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume,p.2.1 ≠ d :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hNe d))
  filter_upwards [hA,hB,hC,hD] with p ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

theorem integrableOn_fourPole_planar_annulus_and_integral_le
    {r : ℝ} (hr : 0 < r) {S : Set FourPoleBoxPoint} (hS : MeasurableSet S)
    (hBox : S ⊆ fourPoleRealBox (4*r)) (K : FourPoleBoxPoint → ℂ)
    (hK : AEStronglyMeasurable K (fourPoleRealVolume.restrict S))
    (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ)
    (hBound : ∀ p ∈ S,p.1.1 ≠ a11 → p.1.1 ≠ a12 → p.2.1 ≠ a21 → p.2.1 ≠ a22 →
      ‖K p‖ ≤ (18225/r^2)*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p) :
    IntegrableOn K S fourPoleRealVolume ∧
      (∫ p in S,‖K p‖ ∂fourPoleRealVolume) ≤ 4374000000 := by
  have hc : 0 ≤ (18225:ℝ)/r^2 := by positivity
  obtain ⟨hD,hDB⟩ := integrableOn_mul_fourPoleBox_sixPairs_subset_and_integral_le
    (by positivity : 0 < 4*r) hc hBox a11 b11 a12 b12 a21 b21 a22 b22
  have hDom : ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume.restrict S,
      ‖K p‖ ≤ (18225/r^2)*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p := by
    filter_upwards [ae_restrict_mem hS,
      ae_restrict_of_ae (ae_fourPole_first_coordinates_ne a11 a12 a21 a22)] with p hp hNe
    exact hBound p hp hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2
  have hI : IntegrableOn K S fourPoleRealVolume := hD.mono' hK hDom
  refine ⟨hI,(integral_mono_ae hI.norm hD hDom).trans (hDB.trans ?_)⟩
  have hEq : ((18225:ℝ)/r^2)*(15000*(4*r)^2)=4374000000 := by field_simp;ring
  exact hEq.le

end
end AggarwalHuang
