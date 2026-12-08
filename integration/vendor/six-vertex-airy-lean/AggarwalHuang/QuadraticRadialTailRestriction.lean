import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Finite closed radial boxes inherit the genuine open quadratic-tail integral bound -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem quadratic_radial_tail_box_integrable_norm_le
    {κ r ε a b T B : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hScale : κ*r^2/2=ε)
    (K : ℝ × ℝ → ℂ)
    (hI : IntegrableOn K {p | ε < κ*p.2^2/2} (volume.prod volume))
    (hB : (∫ p in {p : ℝ × ℝ | ε < κ*p.2^2/2},‖K p‖ ∂volume.prod volume) ≤ B) (left : Bool) :
    let J := if left then Icc (-T) (-r) else Icc r T
    IntegrableOn K (Icc a b ×ˢ J) (volume.prod volume) ∧
      (∫ p in Icc a b ×ˢ J,‖K p‖ ∂volume.prod volume) ≤ B := by
  intro J
  have hNoBase : ∀ᵐ q : ℝ ∂volume,q ≠ (if left then -r else r) := by
    simpa only [Set.mem_singleton_iff] using
      (Set.countable_singleton (if left then -r else r)).ae_notMem (volume : Measure ℝ)
  have hNo : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume,p.2 ≠ (if left then -r else r) :=
    Measure.quasiMeasurePreserving_snd.ae hNoBase
  have hSub : (Icc a b ×ˢ J) ≤ᵐ[volume.prod volume] {p : ℝ × ℝ | ε < κ*p.2^2/2} := by
    filter_upwards [hNo] with p hNe hp
    have hSq : r^2 < p.2^2 := by
      cases left
      · have hq : r < p.2 := lt_of_le_of_ne hp.2.1 hNe.symm
        exact (sq_lt_sq₀ hr.le (hr.le.trans hq.le)).mpr hq
      · have hq : p.2 < -r := lt_of_le_of_ne hp.2.2 hNe
        have h := (sq_lt_sq₀ hr.le (by linarith only [hr,hq] : 0 ≤ -p.2)).mpr (by linarith only [hq])
        simpa only [neg_sq] using h
    have hMul := mul_lt_mul_of_pos_left hSq hκ
    change ε < κ*p.2^2/2
    nlinarith only [hMul,hScale]
  exact ⟨hI.mono_set_ae hSub,(setIntegral_mono_set hI.norm (ae_of_all _ fun _ => norm_nonneg _) hSub).trans hB⟩

end
end AggarwalHuang
