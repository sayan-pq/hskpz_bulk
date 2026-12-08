import AggarwalHuang.HermiteWeakCorrelation

/-!
# The extended Airy factorial intensities of a continuous edge limit

Right-bounded tests determine each finite weighted intensity. The
weights increase to one, giving the identity on all measurable tests.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson Airy LineEnsemble
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable section

def rankFactorialIntensity (T : Finset ℝ) (k : ℕ) (A : Measure Ensemble) :
    Measure (Fin k → T × ℝ) := by
  classical
  exact Measure.sum fun z : Fin k → T × ℕ =>
    if Function.Injective z then A.map (evaluateRankTuple z) else 0

theorem lintegral_rankFactorialIntensity (T : Finset ℝ) (k : ℕ) (A : Measure Ensemble)
    {f : (Fin k → T × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂rankFactorialIntensity T k A) = ∫⁻ L, sumDistinctPoints T k L f ∂A := by
  classical
  let F (z : Fin k → T × ℕ) (L : Ensemble) :=
    if Function.Injective z then f (evaluateRankTuple z L) else 0
  have hm (z : Fin k → T × ℕ) : Measurable (F z) := by
    by_cases h : Function.Injective z
    · simpa only [F,if_pos h,Function.comp_def] using
        (hf.comp (continuous_evaluateRankTuple z).measurable)
    · simp only [F,if_neg h]
      exact measurable_const
  change (∫⁻ z, f z ∂rankFactorialIntensity T k A) = ∫⁻ L, ∑' z, F z L ∂A
  rw [rankFactorialIntensity,lintegral_sum_measure,lintegral_tsum (fun z => (hm z).aemeasurable)]
  congr 1
  funext z
  by_cases h : Function.Injective z
  · simp only [F,if_pos h]
    rw [lintegral_map hf (continuous_evaluateRankTuple z).measurable]
  · simp [F,h]

def airyCorrelationMeasure (T : Finset ℝ) (k : ℕ) : Measure (Fin k → T × ℝ) :=
  (Measure.pi fun _ : Fin k => finiteTimeIntensity T).withDensity
    (fun z => ENNReal.ofReal (correlationDensity T k z))

private def lowerCutoff {T : Finset ℝ} {k : ℕ} (b : ℕ) (z : Fin k → T × ℝ) : ℝ :=
  ∏ i, min 1 (max 0 ((z i).2+(b:ℝ)))

private theorem lowerCutoff_nonneg {T : Finset ℝ} {k : ℕ} (b : ℕ) (z : Fin k → T × ℝ) :
    0 ≤ lowerCutoff b z := Finset.prod_nonneg fun _ _ => le_min zero_le_one (le_max_left _ _)

private theorem lowerCutoff_le_one {T : Finset ℝ} {k : ℕ} (b : ℕ) (z : Fin k → T × ℝ) :
    lowerCutoff b z ≤ 1 := Finset.prod_le_one₀ (fun _ _ => le_min zero_le_one (le_max_left _ _))
      (fun _ _ => min_le_left _ _)

private theorem lowerCutoff_mono {T : Finset ℝ} {k : ℕ} (z : Fin k → T × ℝ) :
    Monotone (fun b : ℕ => lowerCutoff b z) := by
  intro b c hbc
  unfold lowerCutoff
  apply Finset.prod_le_prod₀ (fun _ _ => le_min zero_le_one (le_max_left _ _))
  intro i _
  exact min_le_min_left _ (max_le_max_left _ (add_le_add_right (by exact_mod_cast hbc) _))

private theorem lowerCutoff_eq_one_at_some_index {T : Finset ℝ} {k : ℕ} (z : Fin k → T × ℝ) :
    ∃ b : ℕ, lowerCutoff b z = 1 := by
  choose N hN using fun i : Fin k => exists_nat_gt (1-(z i).2)
  let b := Finset.univ.sup N
  refine ⟨b,?_⟩
  unfold lowerCutoff
  rw [Finset.prod_eq_one]
  intro i _
  have hi : (N i:ℝ) ≤ b := by exact_mod_cast Finset.le_sup (f := N) (Finset.mem_univ i)
  have h1 : 1 ≤ (z i).2+(b:ℝ) := by linarith only [hi,hN i]
  exact min_eq_left (h1.trans (le_max_right _ _))

private theorem lowerCutoff_support {T : Finset ℝ} {k : ℕ} (b : ℕ) (z : Fin k → T × ℝ)
    (hz : z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T (-(b:ℝ)))) :
    lowerCutoff b z = 0 := by
  classical
  simp only [mem_univ_pi,verticalRegionAbove,mem_setOf_eq,not_forall,not_le] at hz
  obtain ⟨i,hi⟩ := hz
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [max_eq_left (by linarith only [hi]),min_eq_right zero_le_one]

private def lowerCutoffBCF (T : Finset ℝ) (k b : ℕ) : (Fin k → T × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨lowerCutoff b,continuous_finsetProd _ fun _ _ => continuous_const.min
      (continuous_const.max ((continuous_snd.comp (continuous_apply _)).add continuous_const))⟩ 1
    (fun z w => by
      change |lowerCutoff b z-lowerCutoff b w| ≤ 1
      rw [abs_le]
      exact ⟨by linarith only [lowerCutoff_nonneg b z,lowerCutoff_le_one b w],
        by linarith only [lowerCutoff_le_one b z,lowerCutoff_nonneg b w]⟩)

private theorem lowerCutoffBCF_apply {T : Finset ℝ} {k b : ℕ} (z : Fin k → T × ℝ) :
    lowerCutoffBCF T k b z = lowerCutoff b z := rfl

private theorem withDensity_lowerCutoff_eq_of_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    {T : Finset ℝ} {m : ℕ} (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    (k b : ℕ) :
    let w := fun z : Fin k → T × ℝ => ENNReal.ofReal (lowerCutoff b z)
    (rankFactorialIntensity T k A).withDensity w = (airyCorrelationMeasure T k).withDensity w := by
  let X := Fin k → T × ℝ
  let c := lowerCutoffBCF T k b
  let w (z : X) := ENNReal.ofReal (c z)
  let μ := rankFactorialIntensity T k (A : Measure Ensemble)
  let ν := airyCorrelationMeasure T k
  let κ := Measure.pi fun _ : Fin k => finiteTimeIntensity T
  let d (z : X) := ENNReal.ofReal (correlationDensity T k z)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp c.continuous.measurable
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (measurable_correlationDensity T k)
  have hc (z : X) : 0 ≤ c z := lowerCutoff_nonneg b z
  have hSupport := lowerCutoff_support (T := T) (k := k) b
  have hId (g : X →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z)
      (hS : ∀ z, z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T (-(b:ℝ))) → g z = 0) :
      (∫⁻ z, ENNReal.ofReal (g z) ∂μ) = ∫⁻ z, ENNReal.ofReal (g z) ∂ν := by
    have hgM := ENNReal.measurable_ofReal.comp g.continuous.measurable
    change (∫⁻ z, (ENNReal.ofReal ∘ g) z ∂rankFactorialIntensity T k (A : Measure Ensemble)) = _
    rw [lintegral_rankFactorialIntensity T k _ hgM]
    change _ = ∫⁻ z, (ENNReal.ofReal ∘ g) z ∂κ.withDensity d
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hgM]
    rw [lintegral_weakSoftEdge_eq_correlation_of_rightBounded hφ hWeak e ht g hg hS]
    exact lintegral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hFin : (∫⁻ z, w z ∂ν) < ∞ := by
    change (∫⁻ z, ENNReal.ofReal (c z) ∂κ.withDensity d) < ∞
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hw]
    have hI := (integrable_and_tendsto_weightedHermiteCorrelation c.continuous.measurable
      (norm_nonneg c) c.norm_coe_le_norm hSupport).1
    have hNonneg (z : X) : 0 ≤ c z*correlationDensity T k z :=
      mul_nonneg (hc z) (extendedAiryCorrelationDensity_nonneg e ht z)
    have h := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all κ hNonneg)
    have he : (∫⁻ z, (d*w) z ∂κ) =
        ∫⁻ z, ENNReal.ofReal (c z*correlationDensity T k z) ∂κ := by
      apply lintegral_congr_ae (ae_of_all _ fun z => ?_)
      change d z*w z = _
      rw [mul_comm,ENNReal.ofReal_mul (hc z)]
    exact (he.trans h.symm).trans_lt ENNReal.ofReal_lt_top
  change μ.withDensity w = ν.withDensity w
  letI : IsFiniteMeasure (ν.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hFin⟩
  letI : IsFiniteMeasure (μ.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (hId c hc hSupport).symm ▸ hFin⟩
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have hLip : LipschitzWith 1 (fun x : ℝ≥0 => (x:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact le_rfl
  let g := c * BoundedContinuousFunction.comp (fun x : ℝ≥0 => (x:ℝ)) hLip f
  have hG (z : X) : g z = c z*(f z:ℝ) := rfl
  have hgM : Measurable (fun z => (f z:ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hgM,
    lintegral_withDensity_eq_lintegral_mul _ hw hgM]
  have he (z : X) : (w * fun z => (f z:ℝ≥0∞)) z = ENNReal.ofReal (g z) := by
    rw [Pi.mul_apply,hG,ENNReal.ofReal_mul (hc z),ENNReal.ofReal_coe_nnreal]
  simp_rw [he]
  apply hId g (fun z => by rw [hG]; exact mul_nonneg (hc z) (NNReal.coe_nonneg _))
  intro z hz
  rw [hG,show c z = 0 from hSupport z hz,zero_mul]

theorem rankFactorialIntensity_eq_of_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    {T : Finset ℝ} {m : ℕ} (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    (k : ℕ) :
    rankFactorialIntensity T k A = airyCorrelationMeasure T k := by
  let μ := rankFactorialIntensity T k (A : Measure Ensemble)
  let ν := airyCorrelationMeasure T k
  let w (b : ℕ) (z : Fin k → T × ℝ) := ENNReal.ofReal (lowerCutoff b z)
  have hw (b : ℕ) : Measurable (w b) :=
    ENNReal.measurable_ofReal.comp (lowerCutoffBCF T k b).continuous.measurable
  have hm : Monotone w := fun _ _ h z => ENNReal.ofReal_le_ofReal (lowerCutoff_mono z h)
  have hSup (z : Fin k → T × ℝ) : (⨆ b, w b z) = 1 := by
    obtain ⟨b,hb⟩ := lowerCutoff_eq_one_at_some_index z
    have ho : w b z = 1 := by simp [w,hb]
    refine le_antisymm (iSup_le fun b => ?_) (ho ▸ le_iSup (fun b => w b z) b)
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (lowerCutoff_le_one b z)
  ext S hS
  have h (ξ : Measure (Fin k → T × ℝ)) :
      ξ S = ⨆ b, (ξ.withDensity (w b)) S := by
    simp_rw [withDensity_apply _ hS]
    rw [← lintegral_iSup hw hm]
    simp_rw [hSup]
    simp
  change μ S = ν S
  rw [h μ,h ν]
  congr 1
  funext b
  exact congrArg (fun ξ : Measure (Fin k → T × ℝ) => ξ S)
    (withDensity_lowerCutoff_eq_of_weakSoftEdge hφ hWeak e ht k b)

end

end AggarwalHuang
