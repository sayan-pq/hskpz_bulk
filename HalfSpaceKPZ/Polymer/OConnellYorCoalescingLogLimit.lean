module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingInverseMoments
public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeWick
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLog

/-! # Positive coalescing limits and adjacent log differences on common noise -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

theorem tendstoInMeasure_log_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hM : ∀ n, AEMeasurable (F n) μ) (h : TendstoInMeasure μ F atTop G)
    (hG : ∀ᵐ ω ∂μ, 0 < G ω) :
    TendstoInMeasure μ (fun n ω ↦ log (F n ω)) atTop (fun ω ↦ log (G ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n ↦
    (Real.measurable_log.comp_aemeasurable (hM n)).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨is,his,he⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨is,his,?_⟩
  filter_upwards [he,hG] with ω hω hPos
  exact (Real.continuousAt_log hPos.ne').tendsto.comp hω

theorem tendstoInMeasure_sub_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F₁ F₂ : ℕ → Ω → ℝ} {G₁ G₂ : Ω → ℝ}
    (hM₁ : ∀ n, AEMeasurable (F₁ n) μ) (hM₂ : ∀ n, AEMeasurable (F₂ n) μ)
    (h₁ : TendstoInMeasure μ F₁ atTop G₁) (h₂ : TendstoInMeasure μ F₂ atTop G₂) :
    TendstoInMeasure μ (fun n ω ↦ F₁ n ω-F₂ n ω) atTop (fun ω ↦ G₁ ω-G₂ ω) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ ((hM₁ n).sub (hM₂ n)).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨is,his,he₁⟩ := (h₁.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨js,hjs,he₂⟩ := (h₂.comp (hns.comp his).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨is ∘ js,his.comp hjs,?_⟩
  filter_upwards [he₁,he₂] with ω hω₁ hω₂
  exact (hω₁.comp hjs.tendsto_atTop).sub hω₂

/-- A fixed-pin L² limit of the normalized coalescing partition is strictly
positive on the same white-noise space. -/
theorem ae_pos_of_tendsto_oyCoalescingWickPartition (m : ℕ)
    {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (Y : Lp ℝ 2 whiteNoiseLaw)
    (hY : Tendsto (fun N : ℕ ↦ oyCoalescingWickPartition m N (k N) t) atTop (𝓝 Y)) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < Y ω := by
  have hL : ∀ᶠ N : ℕ in atTop, k N+((m+1)-1) ≤ N^2 := by
    simpa only [Nat.add_sub_cancel] using eventually_oyPoissonTerminalBox_le_sq m hk
  exact ae_pos_of_tendsto_oyRescaledNonintersectingWickPartitionL2 (Nat.succ_pos m)
    ht hk hx hL Y hY

/-- The canonical fixed-pin Gaussian bridge chaos is almost surely positive
at each deterministic pair of endpoints and rank. -/
theorem ae_pos_oyGaussianCoalescingWickLimit (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < oyGaussianCoalescingWickLimit m t x ht ω :=
  ae_pos_of_tendsto_oyCoalescingWickPartition m ht hk hx _
    (tendsto_oyCoalescingWickPartition m ht hk hx)

/-- Multiplying along a convergent deterministic scale preserves logarithmic
convergence in probability at a positive L² limit. -/
theorem tendstoInMeasure_log_mul_of_tendsto_Lp
    {A : ℕ → ℝ} {B : ℝ} (hA : Tendsto A atTop (𝓝 B)) (hB : 0 < B)
    {Z : ℕ → Lp ℝ 2 whiteNoiseLaw} {Y : Lp ℝ 2 whiteNoiseLaw}
    (hZ : Tendsto Z atTop (𝓝 Y)) (hY : ∀ᵐ ω ∂whiteNoiseLaw, 0 < Y ω) :
    TendstoInMeasure whiteNoiseLaw (fun N ω ↦ log (A N*Z N ω)) atTop (fun ω ↦ log (B*Y ω)) := by
  have hLp : Tendsto (fun N ↦ A N • Z N) atTop (𝓝 (B • Y)) := hA.smul hZ
  have hPos : ∀ᵐ ω ∂whiteNoiseLaw, 0 < (B • Y) ω := by
    filter_upwards [Lp.coeFn_smul B Y,hY] with ω hω hPos
    rw [hω,Pi.smul_apply,smul_eq_mul]
    exact mul_pos hB hPos
  have hLog := tendstoInMeasure_log_of_ae_pos (fun N ↦
    (Lp.stronglyMeasurable (A N • Z N)).measurable.aemeasurable) (tendstoInMeasure_of_tendsto_Lp hLp) hPos
  apply hLog.congr
  · intro N
    exact (Lp.coeFn_smul (A N) (Z N)).mono fun ω hω ↦
      congrArg log (by simpa only [Pi.smul_apply,smul_eq_mul] using hω)
  · exact (Lp.coeFn_smul B Y).mono fun ω hω ↦
      congrArg log (by simpa only [Pi.smul_apply,smul_eq_mul] using hω)

end HalfSpaceKPZ.Polymer
