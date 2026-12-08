import AggarwalHuang.DysonAiryNormalizedKernel
import AggarwalHuang.AiryGridErrorBound
import AggarwalHuang.HermiteCorrelationLimit
import SixVertexJams.AiryTracyWidom

/-!
# Correlation integrals at the deformed Dyson edge
-/

namespace AggarwalHuang

open Filter Function Matrix MeasureTheory Set SixVertexJams.Airy
open scoped Topology

noncomputable section

def oneTimeCorrelationDensity (K : ℝ → ℝ → ℝ) (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j => K (z i) (z j)).det

def oneTimeCorrelationIntegral (K : ℝ → ℝ → ℝ) (S : Set ℝ) (k : ℕ) : ℝ :=
  ∫ z : Fin k → ℝ in univ.pi (fun _ : Fin k => S), oneTimeCorrelationDensity K k z
    ∂Measure.pi (fun _ : Fin k => (volume : Measure ℝ))

theorem oneTimeCorrelationIntegral_airy_eq {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    oneTimeCorrelationIntegral (fun u v => extendedKernel 0 u 0 v) S k =
      regionCorrelationIntegral ({0} : Finset ℝ) (verticalRegion ({0} : Finset ℝ) S) k := by
  let T : Finset ℝ := {0}
  let q := Measure.pi (fun _ : Fin k => finiteTimeIntensity T)
  let m := Measure.pi (fun _ : Fin k => (volume : Measure ℝ))
  let E (z : Fin k → T × ℝ) (i : Fin k) := (z i).2
  let J := univ.pi (fun _ : Fin k => S)
  let B := univ.pi (fun _ : Fin k => verticalRegion T S)
  have hE : Measurable E := Measurable.of_eval fun _ => measurable_snd.comp (measurable_pi_apply _)
  have hJ : MeasurableSet J := MeasurableSet.univ_pi fun _ => hS
  have hPre : E ⁻¹' J = B := by ext z; simp [E,J,B,verticalRegion]
  have hFinite (i : Fin k) :
      SigmaFinite ((finiteTimeIntensity T).map (Prod.snd : T × ℝ → ℝ)) := by
    rw [show (finiteTimeIntensity T).map (Prod.snd : T × ℝ → ℝ) = volume from
      map_finiteTimeIntensity_singleton 0]
    infer_instance
  have hMap : q.map E = m := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin k => finiteTimeIntensity T)
      (hμ := hFinite) (f := fun _ => (Prod.snd : T × ℝ → ℝ))
      (fun _ => measurable_snd.aemeasurable)
    simpa only [T,q,E,m,map_finiteTimeIntensity_singleton] using h
  have hMapRes : (q.restrict B).map E = m.restrict J := by
    rw [← hPre,← Measure.restrict_map hE hJ,hMap]
  let K := fun u v => extendedKernel 0 u 0 v
  have hMeas : Measurable (oneTimeCorrelationDensity K k) := by
    have h (i j : Fin k) : Measurable (fun z : Fin k → ℝ => K (z i) (z j)) := by
      let p (z : Fin k → ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((0,z i),(0,z j))
      have hp : Measurable p := (measurable_const.prodMk (measurable_pi_apply i)).prodMk
        (measurable_const.prodMk (measurable_pi_apply j))
      change Measurable ((fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        extendedKernel z.1.1 z.1.2 z.2.1 z.2.2) ∘ p)
      exact measurable_extendedKernel.comp hp
    unfold oneTimeCorrelationDensity
    simp only [Matrix.det_apply',Matrix.of_apply]
    refine Finset.measurable_sum Finset.univ (fun σ _ => ?_)
    have hProd : Measurable (fun z : Fin k → ℝ => ∏ i, K (z (σ i)) (z i)) :=
      Finset.measurable_prod Finset.univ (fun i _ => h (σ i) i)
    exact measurable_const.mul hProd
  change (∫ z, oneTimeCorrelationDensity K k z ∂m.restrict J) =
    ∫ z, correlationDensity T k z ∂q.restrict B
  rw [← hMapRes,integral_map hE.aemeasurable hMeas.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have hTime (i : Fin k) : (z i).1.val = 0 := Finset.mem_singleton.mp (z i).1.property
  unfold correlationDensity oneTimeCorrelationDensity K E
  simp only [hTime]

theorem oneTimeCorrelationIntegral_L1_limit
    (K : ℕ → ℝ → ℝ → ℝ) (hK : ∀ n, Measurable (fun uv : ℝ × ℝ => K n uv.1 uv.2))
    (hPoint : ∀ u v, Tendsto (fun n => K n u v) atTop (𝓝 (extendedKernel 0 u 0 v)))
    {S : Set ℝ} (hS : MeasurableSet S) {a c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hAbove : ∀ s ∈ S, a ≤ s)
    (hBound : ∀ᶠ n in atTop, ∀ u v : ℝ, a ≤ v → |K n u v| ≤ D*Real.exp (-c*u)) :
    (∀ k, Tendsto (fun n => oneTimeCorrelationIntegral (K n) S k) atTop
      (𝓝 (regionCorrelationIntegral ({0} : Finset ℝ) (verticalRegion ({0} : Finset ℝ) S) k))) ∧
    (∃ B ≥ 0, ∀ᶠ n in atTop, ∀ k,
      let μ := Measure.pi fun _ : Fin k => (volume : Measure ℝ)
      let f := (univ.pi fun _ : Fin k => S).indicator (oneTimeCorrelationDensity (K n) k)
      Integrable f μ ∧ (∫ z, ‖f z‖ ∂μ) ≤ (Real.sqrt k*B)^k) := by
  let w := S.indicator (fun u : ℝ => Real.exp (-c*u))
  have hw (u : ℝ) : 0 ≤ w u := Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  have hWM : Measurable w := (by fun_prop : Measurable (fun u : ℝ => Real.exp (-c*u))).indicator hS
  have hW : Integrable w volume := by
    apply (integrable_indicator_iff hS).mpr
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) (a-1)).mono_set
      fun u hu => (sub_lt_self a zero_lt_one).trans_le (hAbove u hu)
  let J (k : ℕ) := univ.pi (fun _ : Fin k => S)
  let μ (k : ℕ) := Measure.pi (fun _ : Fin k => (volume : Measure ℝ))
  let F (n k : ℕ) := (J k).indicator (oneTimeCorrelationDensity (K n) k)
  let G (k : ℕ) (z : Fin k → ℝ) := (Real.sqrt k*D)^k * ∏ i, w (z i)
  have hJ (k : ℕ) : MeasurableSet (J k) := MeasurableSet.univ_pi fun _ => hS
  have hG (k : ℕ) : Integrable (G k) (μ k) :=
    (Integrable.fintype_prod (fun _ : Fin k => hW)).const_mul _
  have hF (n k : ℕ) : AEStronglyMeasurable (F n k) (μ k) := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ (hJ k)
    have h (i j : Fin k) : Measurable (fun z : Fin k → ℝ => K n (z i) (z j)) := by
      let p (z : Fin k → ℝ) : ℝ × ℝ := (z i,z j)
      have hp : Measurable p := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      change Measurable ((fun uv : ℝ × ℝ => K n uv.1 uv.2) ∘ p)
      exact (hK n).comp hp
    unfold oneTimeCorrelationDensity
    simp only [Matrix.det_apply',Matrix.of_apply]
    fun_prop
  have hDom (n : ℕ) (hn : ∀ u v : ℝ, a ≤ v → |K n u v| ≤ D*Real.exp (-c*u))
      (k : ℕ) (z : Fin k → ℝ) : ‖F n k z‖ ≤ G k z := by
    by_cases hz : z ∈ J k
    · have hs (i : Fin k) : z i ∈ S := hz i (mem_univ i)
      simpa only [F,indicator_of_mem hz,Real.norm_eq_abs,oneTimeCorrelationDensity,G,w,
        indicator_of_mem (hs _)] using
        abs_det_le_of_row_bound (Matrix.of fun i j : Fin k => K n (z i) (z j))
          (fun i => Real.exp (-c*z i)) (fun _ => Real.exp_pos _) hD
          (fun i j => hn (z i) (z j) (hAbove _ (hs j)))
    · simp only [F,indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hD) _)
        (Finset.prod_nonneg fun i _ => hw (z i))
  refine ⟨?_,?_⟩
  · intro k
    rw [← oneTimeCorrelationIntegral_airy_eq hS k]
    change Tendsto (fun n => ∫ z in J k, oneTimeCorrelationDensity (K n) k z ∂μ k) atTop
      (𝓝 (∫ z in J k, oneTimeCorrelationDensity (fun u v => extendedKernel 0 u 0 v) k z ∂μ k))
    simp_rw [← integral_indicator (hJ k)]
    apply tendsto_integral_filter_of_dominated_convergence (μ := μ k) (G k)
    · exact Eventually.of_forall fun n => hF n k
    · exact hBound.mono fun n hn => ae_of_all _ (hDom n hn k)
    · exact hG k
    · apply ae_of_all
      intro z
      by_cases hz : z ∈ J k
      · simp only [indicator_of_mem hz,oneTimeCorrelationDensity]
        apply continuous_id.matrix_det.continuousAt.tendsto.comp
        exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hPoint (z i) (z j)
      · simp only [indicator_of_notMem hz,tendsto_const_nhds]
  · let B := D*(∫ u, w u)
    refine ⟨B,mul_nonneg hD (integral_nonneg hw),?_⟩
    filter_upwards [hBound] with n hn k
    have hM := ae_of_all (μ k) (hDom n hn k)
    have hI := (hG k).mono' (hF n k) hM
    refine ⟨hI,(integral_mono_ae hI.norm (hG k) hM).trans_eq ?_⟩
    dsimp only [G,μ,B]
    rw [integral_const_mul,integral_fintype_prod_eq_pow,Fintype.card_fin,← mul_pow]
    congr 1
    ring

theorem tendsto_dysonAiryNormalizedKernel
    {m : ℕ → ℕ} {η : ℕ → ℝ} {x : ∀ j, Fin (m j + 1) → ℝ}
    (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j)) (hxMono : ∀ j, StrictMono (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (b : ℕ → ℝ)
    (hSaddle : ∀ j, (∀ i, x j i / criticalCount (m j) < b j) ∧
      finiteDysonReciprocalMoment (fun i => x j i / criticalCount (m j)) (b j) 2 =
        criticalCount (m j) / t) :
    let ell := (squareRootDysonReciprocalMoment a 3) ^ (1/3:ℝ)
    let K (j : ℕ) :=
      let N := criticalCount (m j)
      let T := t/N
      let h := dysonSaddleStep (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let E := b j+T*finiteDysonReciprocalMoment z (b j) 1
      dysonAiryNormalizedKernel z T (b j) E h ell
    (∀ u v, Tendsto (fun j => K j u v) atTop (𝓝 (extendedKernel 0 u 0 v))) ∧
      (∀ lower : ℝ, ∃ C ≥ 0, ∀ᶠ j in atTop, ∀ u v, lower ≤ v →
        |K j u v| ≤ C*Real.exp (-ell*u)) := by
  intro ell K
  have hell : 0 < ell := Real.rpow_pos_of_pos (squareRootDysonReciprocalMoment_pos ha 3) _
  refine ⟨?_,?_⟩
  · intro u v
    have h := tendsto_dysonScaledCenteredKernel_squareRoot hm hη hx hxMono ht ha hRoot b
      hSaddle (ell*u) (ell*v)
    have h' := (Complex.continuous_re.continuousAt.tendsto.comp h).const_mul ell
    change Tendsto (fun j => K j u v) atTop
      (𝓝 (ell*((ell⁻¹*extendedKernel 0 (ell*u/ell) 0 (ell*v/ell):ℝ):ℂ).re)) at h'
    have hu : ell*u/ell = u := by field_simp [hell.ne']
    have hv : ell*v/ell = v := by field_simp [hell.ne']
    simpa only [Complex.ofReal_re,hu,hv,
      ← mul_assoc,mul_inv_cancel₀ hell.ne',one_mul] using h'
  · intro lower
    obtain ⟨D,hD,hBound⟩ := eventually_dysonScaledCenteredKernel_bound hm hη hx hxMono ht ha
      hRoot b hSaddle (ell*lower)
    refine ⟨ell*D,mul_nonneg hell.le hD,?_⟩
    filter_upwards [hBound] with j hj u v hv
    rw [show |K j u v| = ell*|(dysonScaledCenteredKernel
      (fun i => x j i/criticalCount (m j)) (t/criticalCount (m j)) (b j)
      (b j+(t/criticalCount (m j))*finiteDysonReciprocalMoment
        (fun i => x j i/criticalCount (m j)) (b j) 1) (dysonSaddleStep (m j)) (ell*u) (ell*v)).re| by
        dsimp only [K,dysonAiryNormalizedKernel]
        rw [abs_mul,abs_of_pos hell]]
    rw [mul_assoc,neg_mul]
    apply mul_le_mul_of_nonneg_left _ hell.le
    exact (Complex.abs_re_le_norm _).trans (hj (ell*u) (ell*v) (mul_le_mul_of_nonneg_left hv hell.le))

end

end AggarwalHuang
