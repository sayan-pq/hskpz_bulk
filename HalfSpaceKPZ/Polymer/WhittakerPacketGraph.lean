module

public import HalfSpaceKPZ.Polymer.WhittakerPhysicalDensity

/-! # The graph of smooth Whittaker packet synthesis -/

public section

open Finset MeasureTheory Filter Real Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def whittakerNormalization (n : ℕ) : ℝ :=
  ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)

theorem whittakerNormalization_pos (n : ℕ) : 0 < whittakerNormalization n := by
  unfold whittakerNormalization
  positivity

theorem whittakerSpectralWeight_nonneg {n : ℕ} (x : WhittakerSpectrum n) :
    0 ≤ whittakerSpectralWeight x := by
  unfold whittakerSpectralWeight
  exact prod_nonneg fun _ _ ↦ ite_nonneg zero_le_one (inv_nonneg.mpr (norm_nonneg _))

/-- Sklyanin measure in the Euclidean coordinates used by the smooth packets. -/
@[expose] noncomputable def whittakerEuclideanMeasure (n : ℕ) : Measure (WhittakerSpectrum n) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (whittakerSpectralWeight x/whittakerNormalization n)

instance (n : ℕ) : IsLocallyFiniteMeasure (whittakerEuclideanMeasure n) :=
  IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_whittakerSpectralWeight.div_const (whittakerNormalization n))

theorem integral_whittakerEuclideanMeasure {n : ℕ} {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [CompleteSpace T] (f : WhittakerSpectrum n → T) :
    (∫ x, f x ∂whittakerEuclideanMeasure n) =
      (whittakerNormalization n)⁻¹ • ∫ x, whittakerSpectralWeight x • f x := by
  rw [whittakerEuclideanMeasure,integral_withDensity_eq_integral_toReal_smul
    (continuous_whittakerSpectralWeight.div_const _).measurable.ennreal_ofReal
    (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (whittakerSpectralWeight_nonneg x)
    (whittakerNormalization_pos n).le),smul_smul,div_eq_inv_mul]

/-- The test functions for the inverse packets form a complex submodule. -/
@[expose] def whittakerSmoothTests (n : ℕ) : Submodule ℂ (WhittakerSpectrum n → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ (σ : Equiv.Perm (Fin (n+1))) x, f (whittakerSpectrumPerm σ x) = f x}
  zero_mem' := ⟨contDiff_const,(by simp [HasCompactSupport]),fun _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,
    fun σ x ↦ by simp only [Pi.add_apply,hf.2.2 σ x,hg.2.2 σ x]⟩
  smul_mem' := fun c f hf ↦ ⟨hf.1.const_smul c,hf.2.1.smul_left,
    fun σ x ↦ by simp only [Pi.smul_apply,hf.2.2 σ x]⟩

theorem memLp_whittakerSmoothTest {n : ℕ} (f : whittakerSmoothTests n) :
    MemLp (f : WhittakerSpectrum n → ℂ) 2 (whittakerEuclideanMeasure n) :=
  f.property.1.continuous.memLp_of_hasCompactSupport f.property.2.1

theorem memLp_whittakerSmoothPacket {n : ℕ} (f : whittakerSmoothTests n) :
    MemLp (grskWhittakerWavePacket (whittakerWeightedTest f.val)) 2 volume := by
  have mF := (continuous_integrable_whittakerWeightedTest f.property.1.continuous f.property.2.1).1.measurable
  exact (memLp_two_iff_integrable_sq_norm (measurable_grskWhittakerWavePacket mF).aestronglyMeasurable).mpr
    (integral_norm_sq_grskWhittakerWeightedPacket f.property.1 f.property.2.1 f.property.2.2).1

/-- The physical inverse transform of a smooth symmetric test. -/
@[expose] noncomputable def whittakerPacketToLp {n : ℕ} (f : whittakerSmoothTests n) :
    Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+1))) :=
  ((whittakerNormalization n : ℝ)⁻¹ : ℂ) •
    (memLp_whittakerSmoothPacket f).toLp (grskWhittakerWavePacket (whittakerWeightedTest f.val))

/-- The spectral `L²` class of a smooth test. -/
@[expose] noncomputable def whittakerTestToLp {n : ℕ} (f : whittakerSmoothTests n) :
    Lp ℂ 2 (whittakerEuclideanMeasure n) := (memLp_whittakerSmoothTest f).toLp f.val

theorem coeFn_whittakerPacketToLp {n : ℕ} (f : whittakerSmoothTests n) :
    ⇑(whittakerPacketToLp f) =ᵐ[volume]
      fun d ↦ ((whittakerNormalization n : ℝ)⁻¹ : ℂ) *
        grskWhittakerWavePacket (whittakerWeightedTest f.val) d := by
  unfold whittakerPacketToLp
  filter_upwards [Lp.coeFn_smul ((whittakerNormalization n : ℝ)⁻¹ : ℂ)
    ((memLp_whittakerSmoothPacket f).toLp _), (memLp_whittakerSmoothPacket f).coeFn_toLp]
    with d hd he
  simpa only [Pi.smul_apply,smul_eq_mul,he] using hd

theorem coeFn_whittakerTestToLp {n : ℕ} (f : whittakerSmoothTests n) :
    ⇑(whittakerTestToLp f) =ᵐ[whittakerEuclideanMeasure n] (f : WhittakerSpectrum n → ℂ) :=
  (memLp_whittakerSmoothTest f).coeFn_toLp

private theorem integrable_whittakerPacketIntegrand {n : ℕ} (f : whittakerSmoothTests n)
    (d : GRSKAnchorDiag (n+1)) :
    Integrable (fun x ↦ whittakerWeightedTest f.val x * grskImaginaryWhittaker x d) := by
  let X := Fin (n+1) → ℝ
  let W : X → ℂ := whittakerWeightedTest f.val
  obtain ⟨mW,hW⟩ : Continuous W ∧ Integrable W :=
    continuous_integrable_whittakerWeightedTest f.property.1.continuous f.property.2.1
  let F (x : X) := W x * grskImaginaryWhittaker x d
  have mK : Measurable (fun x : X ↦ grskImaginaryWhittaker x d) := by
    change Measurable (Function.uncurry (grskImaginaryWhittaker (n := n)) ∘ (fun x : X ↦ (x,d)))
    exact measurable_uncurry_grskImaginaryWhittaker.comp
      (measurable_id.prodMk (measurable_const (a := d)))
  have mF : Measurable F := mW.measurable.mul mK
  change Integrable F
  refine (hW.norm.mul_const ‖grskImaginaryWhittaker (fun _ ↦ 0) d‖).mono'
    mF.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [F]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_grskImaginaryWhittaker_le_zero x d) (norm_nonneg _)

theorem whittakerPacketToLp_add {n : ℕ} (f g : whittakerSmoothTests n) :
    whittakerPacketToLp (f+g) = whittakerPacketToLp f + whittakerPacketToLp g := by
  apply Lp.ext
  filter_upwards [coeFn_whittakerPacketToLp (f+g),coeFn_whittakerPacketToLp f,
    coeFn_whittakerPacketToLp g,Lp.coeFn_add (whittakerPacketToLp f) (whittakerPacketToLp g)]
    with d hfg hf hg hAdd
  rw [hfg,hAdd,Pi.add_apply,hf,hg]
  have h (x : Fin (n+1) → ℝ) :
      whittakerWeightedTest (f+g).val x * grskImaginaryWhittaker x d =
        whittakerWeightedTest f.val x * grskImaginaryWhittaker x d +
          whittakerWeightedTest g.val x * grskImaginaryWhittaker x d := by
    simp only [whittakerWeightedTest,Submodule.coe_add,Pi.add_apply,add_mul]
  unfold grskWhittakerWavePacket
  simp_rw [h]
  rw [integral_add (integrable_whittakerPacketIntegrand f d) (integrable_whittakerPacketIntegrand g d),mul_add]

theorem whittakerPacketToLp_smul {n : ℕ} (c : ℂ) (f : whittakerSmoothTests n) :
    whittakerPacketToLp (c • f) = c • whittakerPacketToLp f := by
  apply Lp.ext
  filter_upwards [coeFn_whittakerPacketToLp (c • f),coeFn_whittakerPacketToLp f,
    Lp.coeFn_smul c (whittakerPacketToLp f)] with d hcf hf hSmul
  rw [hcf,hSmul,Pi.smul_apply,hf,smul_eq_mul]
  have h (x : Fin (n+1) → ℝ) :
      whittakerWeightedTest (c • f).val x * grskImaginaryWhittaker x d =
        c * (whittakerWeightedTest f.val x * grskImaginaryWhittaker x d) := by
    simp only [whittakerWeightedTest,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  unfold grskWhittakerWavePacket
  simp_rw [h]
  rw [integral_const_mul]
  ring

theorem whittakerTestToLp_add {n : ℕ} (f g : whittakerSmoothTests n) :
    whittakerTestToLp (f+g) = whittakerTestToLp f + whittakerTestToLp g := by
  apply Lp.ext
  filter_upwards [coeFn_whittakerTestToLp (f+g),coeFn_whittakerTestToLp f,
    coeFn_whittakerTestToLp g,Lp.coeFn_add (whittakerTestToLp f) (whittakerTestToLp g)]
    with x hfg hf hg hAdd
  rw [hfg,hAdd,Pi.add_apply,hf,hg,Submodule.coe_add,Pi.add_apply]

theorem whittakerTestToLp_smul {n : ℕ} (c : ℂ) (f : whittakerSmoothTests n) :
    whittakerTestToLp (c • f) = c • whittakerTestToLp f := by
  apply Lp.ext
  filter_upwards [coeFn_whittakerTestToLp (c • f),coeFn_whittakerTestToLp f,
    Lp.coeFn_smul c (whittakerTestToLp f)] with x hcf hf hSmul
  rw [hcf,hSmul,Pi.smul_apply,hf,Submodule.coe_smul,Pi.smul_apply]

/-- Normalized inverse packets preserve the test norm. -/
theorem norm_whittakerPacketToLp {n : ℕ} (f : whittakerSmoothTests n) :
    ‖whittakerPacketToLp f‖ = ‖whittakerTestToLp f‖ := by
  let c := whittakerNormalization n
  have hc := whittakerNormalization_pos n
  have hP := norm_sq_toLp_eq_integral (memLp_whittakerSmoothPacket f)
  have hS := norm_sq_toLp_eq_integral (memLp_whittakerSmoothTest f)
  have hi := (integral_norm_sq_grskWhittakerWeightedPacket f.property.1 f.property.2.1 f.property.2.2).2
  change (∫ d, ‖grskWhittakerWavePacket (whittakerWeightedTest f.val) d‖^2) =
    c * ∫ x, ‖f.val x‖^2 * whittakerSpectralWeight x at hi
  rw [hi] at hP
  rw [integral_whittakerEuclideanMeasure] at hS
  change _ = c⁻¹ * ∫ x, whittakerSpectralWeight x * ‖f.val x‖^2 at hS
  have hEq (x : WhittakerSpectrum n) : whittakerSpectralWeight x * ‖f.val x‖^2 =
      ‖f.val x‖^2 * whittakerSpectralWeight x := mul_comm _ _
  simp_rw [hEq] at hS
  have hSq : ‖whittakerPacketToLp f‖^2 = ‖whittakerTestToLp f‖^2 := by
    unfold whittakerPacketToLp
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,
      mul_pow,hP,whittakerTestToLp,hS]
    change c⁻¹ ^ 2 * (c * _) = c⁻¹ * _
    field_simp
  nlinarith [norm_nonneg (whittakerPacketToLp f),norm_nonneg (whittakerTestToLp f)]

/-- The unnormalized packet set and the range of normalized packets
have the same span. -/
theorem denseRange_whittakerPacketToLp_of_density {n : ℕ}
    (hDense : (Submodule.span ℂ (whittakerSmoothPacketSet n)).topologicalClosure = ⊤) :
    DenseRange (whittakerPacketToLp (n := n)) := by
  let T : whittakerSmoothTests n →ₗ[ℂ] Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+1))) :=
    ⟨⟨whittakerPacketToLp,whittakerPacketToLp_add⟩,whittakerPacketToLp_smul⟩
  have hP : whittakerSmoothPacketSet n ⊆ LinearMap.range T := by
    rintro a ⟨f,hf,hK,hSym,hMem,rfl⟩
    let F : whittakerSmoothTests n := ⟨f,hf,hK,hSym⟩
    let c := whittakerNormalization n
    have hc : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (whittakerNormalization_pos n).ne'
    refine ⟨(c:ℂ) • F,?_⟩
    change whittakerPacketToLp ((c:ℂ) • F) = _
    rw [whittakerPacketToLp_smul,whittakerPacketToLp,smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hTop := Submodule.topologicalClosure_mono (Submodule.span_le.mpr hP)
  rw [hDense] at hTop
  have hAll := top_unique hTop
  intro x
  change x ∈ (LinearMap.range T).topologicalClosure
  rw [hAll]
  exact Submodule.mem_top

/-- Every physical class admits simultaneous physical and spectral
`L²` approximation by smooth test packets. -/
theorem exists_tendsto_whittakerPacketToLp_and_test {n : ℕ}
    (hDense : DenseRange (whittakerPacketToLp (n := n)))
    (H : Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+1)))) :
    ∃ f : ℕ → whittakerSmoothTests n, ∃ g : Lp ℂ 2 (whittakerEuclideanMeasure n),
      Tendsto (fun m ↦ whittakerPacketToLp (f m)) atTop (𝓝 H) ∧
      Tendsto (fun m ↦ whittakerTestToLp (f m)) atTop (𝓝 g) ∧ ‖H‖ = ‖g‖ := by
  obtain ⟨p,hp,hP⟩ := mem_closure_iff_seq_limit.mp (hDense H)
  choose f hF using hp
  have hPF : Tendsto (fun m ↦ whittakerPacketToLp (f m)) atTop (𝓝 H) := by
    simpa only [hF] using hP
  have hEq (a b : whittakerSmoothTests n) :
      dist (whittakerTestToLp a) (whittakerTestToLp b) =
        dist (whittakerPacketToLp a) (whittakerPacketToLp b) := by
    rw [dist_eq_norm,dist_eq_norm]
    have h := (norm_whittakerPacketToLp (a-b)).symm
    rw [sub_eq_add_neg, ← neg_one_smul ℂ b,whittakerPacketToLp_add,whittakerTestToLp_add,
      whittakerPacketToLp_smul,whittakerTestToLp_smul,neg_one_smul,neg_one_smul,← sub_eq_add_neg,
      ← sub_eq_add_neg] at h
    exact h
  have hC : CauchySeq (fun m ↦ whittakerTestToLp (f m)) := by
    rw [Metric.cauchySeq_iff]
    exact fun ε hε ↦ by
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hPF.cauchySeq) ε hε
      exact ⟨N,fun a ha b hb ↦ (hEq _ _).trans_lt (hN a ha b hb)⟩
  obtain ⟨g,hG⟩ := cauchySeq_tendsto_of_complete hC
  have ht := hPF.norm
  simp_rw [norm_whittakerPacketToLp] at ht
  exact ⟨f,g,hPF,hG,tendsto_nhds_unique ht hG.norm⟩

end HalfSpaceKPZ.Polymer
