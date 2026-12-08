import AHPortCompat
import SixVertexJams.RowBridgePathMeasure
import SixVertexJams.ProbeBridgeUniform

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Brownian Probe
open scoped Topology ENNReal

noncomputable section

def affinePath (x c : ℝ) (f : UnitPath) : UnitPath :=
  ContinuousMap.const UnitTime x + c • f

private theorem continuous_joint_affinePath : Continuous (fun z : (ℝ × ℝ) × UnitPath =>
    affinePath z.1.1 z.1.2 z.2) := by
  unfold affinePath
  apply Continuous.add _ ((continuous_snd.comp continuous_fst).smul continuous_snd)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.comp (continuous_fst.comp continuous_fst)

theorem continuous_affinePath (x c : ℝ) : Continuous (affinePath x c) :=
  continuous_const.add (continuous_id.const_smul c)

def affinePathLaw (x c : ℝ) (μ : ProbabilityMeasure UnitPath) : ProbabilityMeasure UnitPath :=
  μ.map (affinePath x c)

private theorem tendsto_affinePathLaw {x c : ℕ → ℝ} {x₀ c₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hc : Tendsto c atTop (𝓝 c₀))
    {μs : ℕ → ProbabilityMeasure UnitPath} {μ : ProbabilityMeasure UnitPath}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun j => affinePathLaw (x j) (c j) (μs j)) atTop (𝓝 (affinePathLaw x₀ c₀ μ)) := by
  have hD := continuous_pointLaw.continuousAt.tendsto.comp (hx.prodMk_nhds hc)
  have hP := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hD.prodMk_nhds hμ)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_joint_affinePath
  have he (x c : ℝ) (ρ : ProbabilityMeasure UnitPath) :
      (((pointLaw (x, c)).prod ρ).map (fun z : (ℝ × ℝ) × UnitPath => affinePath z.1.1 z.1.2 z.2)) =
        affinePathLaw x c ρ := by
    apply Subtype.ext
    change ((Measure.dirac (x, c)).prod (ρ : Measure UnitPath)).map
      (fun z : (ℝ × ℝ) × UnitPath => affinePath z.1.1 z.1.2 z.2) = _
    rw [Measure.dirac_prod, Measure.map_map continuous_joint_affinePath.measurable measurable_prodMk_left]
    rfl
  rw [he] at h
  exact h.congr (fun j => he (x j) (c j) (μs j))

def rescaledScalarBridgeLaw {n B : ℕ} (W : Weights) (o : ℤ) (D : Data 0 n B)
    (hD : 0 < partition W o D.withoutWalls) (a v R : ℝ) : ProbabilityMeasure UnitPath :=
  ⟨(probabilityMeasure W o D.withoutWalls hD).map (rescaledColumnPath a v R ∘ scalarColumns o),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

theorem rescaledScalarBridgeLaw_eq_affine {n B : ℕ} (W : Weights) (o : ℤ) (D : Data 0 n B)
    (hD : 0 < partition W o D.withoutWalls) (hn : 0 < n) (hEnd : D.start 0 ≤ D.finish 0)
    {lam : ℝ} (hLam : 0 < lam) (a R : ℝ) :
    rescaledScalarBridgeLaw W o D hD a (stepMean W lam) R =
      affinePathLaw (((column o (D.start 0) : ℝ) - a) / R) (probeBlockScale W lam n / R)
        (scaledScalarBridgeLaw W hLam hn ((D.finish 0).val - (D.start 0).val)) := by
  apply Subtype.ext
  ext1 G hG
  let μ := probabilityMeasure W o D.withoutWalls hD
  let d := (D.finish 0).val - (D.start 0).val
  let ψ := rescaledColumnPath (n := n) a (stepMean W lam) R
  let F := affinePath (((column o (D.start 0) : ℝ) - a) / R) (probeBlockScale W lam n / R)
  have hF : Measurable F := (continuous_affinePath _ _).measurable
  have hS := measurable_scaledProbePath W lam n
  let left := rescaledScalarBridgeLaw W o D hD a (stepMean W lam) R
  let right := affinePathLaw (((column o (D.start 0) : ℝ) - a) / R) (probeBlockScale W lam n / R)
    (scaledScalarBridgeLaw W hLam hn d)
  change (left : Measure UnitPath) G = (right : Measure UnitPath) G
  haveI : IsProbabilityMeasure (left : Measure UnitPath) := left.prop
  haveI : IsProbabilityMeasure (right : Measure UnitPath) := right.prop
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (left : Measure UnitPath) G)
    (measure_ne_top (right : Measure UnitPath) G)).mp
  change (μ.map (ψ ∘ scalarColumns o)).real G =
    (((scalarBridgeMeasure W hLam n d).map (scaledProbePath W lam)).map F).real G
  simp only [Measure.real]
  rw [Measure.map_apply (measurable_of_countable _) hG, Measure.map_map hF hS,
    Measure.map_apply (hF.comp hS) hG]
  change μ.real ((ψ ∘ scalarColumns o) ⁻¹' G) =
    (scalarBridgeMeasure W hLam n d).real ((F ∘ scaledProbePath W lam) ⁻¹' G)
  have hμ := probabilityMeasure_real_apply W o D.withoutWalls hD ((ψ ∘ scalarColumns o) ⁻¹' G)
  change μ.real ((ψ ∘ scalarColumns o) ⁻¹' G) = scalarEventProbability W o D.withoutWalls (ψ ⁻¹' G) at hμ
  rw [hμ, scalarEventProbability_withoutWalls_eq_probe W hLam o D hEnd, scalarBridgeMeasure_real_apply]
  have hEq : {s : Fin n → ℕ | columnsOfSteps (column o (D.start 0)) s ∈ ψ ⁻¹' G} =
      (F ∘ scaledProbePath W lam) ⁻¹' G := by
    ext s
    change ψ (columnsOfSteps (column o (D.start 0)) s) ∈ G ↔ F (scaledProbePath W lam s) ∈ G
    unfold ψ F affinePath
    rw [rescaledColumnPath_columnsOfSteps W hLam hn a R]
  rw [hEq]

private theorem affinePathLaw_brownianBridgeLaw (x y c : ℝ) (hc : 0 < c) :
    affinePathLaw x c (brownianBridgeLaw ((y - x) / c)) =
      ⟨affineUnitBridgeMeasure c x y, inferInstance⟩ := by
  apply Subtype.ext
  let d := (y - x) / c
  have hg : Measurable (fun f : UnitPath => f + unitChord 0 d) :=
    (continuous_id.add continuous_const).measurable
  have hF := (continuous_affinePath x c).measurable
  change (brownianUnitBridgeMeasure.map (fun f => f + unitChord 0 d)).map (affinePath x c) =
    affineUnitBridgeMeasure c x y
  rw [Measure.map_map hF hg, affineUnitBridgeMeasure]
  apply congrArg (fun f : UnitPath → UnitPath => brownianUnitBridgeMeasure.map f)
  funext f
  ext t
  have he : c * d = y - x := mul_div_cancel₀ _ hc.ne'
  simp only [affinePath, Function.comp_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.smul_apply, smul_eq_mul, unitChord_apply, sub_zero, zero_add]
  rw [mul_add, ← mul_assoc, he]
  ring

set_option maxHeartbeats 1200000 in
/-- Invariance of the actual free scalar row bridge in any affine frame
whose endpoint values and Brownian scale converge. -/
theorem tendsto_rescaledScalarBridgeLaw (W : Weights) {S : Set ℝ}
    (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data 0 (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hEnd : ∀ i, (D i).start 0 ≤ (D i).finish 0)
    (hD : ∀ i, 0 < partition W (o i) (D i).withoutWalls)
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    {x y c : ℝ} (hc : 0 < c)
    (hx : Tendsto (fun i => ((column (o i) ((D i).start 0) : ℝ) - a i) / R i) atTop (𝓝 x))
    (hy : Tendsto (fun i => ((column (o i) ((D i).finish 0) : ℝ) - a i -
      stepMean W (lam i) * (n i : ℝ)) / R i) atTop (𝓝 y))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop (𝓝 c)) :
    Tendsto (fun i => rescaledScalarBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i)) (R i))
      atTop (𝓝 (⟨affineUnitBridgeMeasure c x y, inferInstance⟩ : ProbabilityMeasure UnitPath)) := by
  let d (i : ℕ) := ((D i).finish 0).val - ((D i).start 0).val
  let s (i : ℕ) := probeBlockScale W (lam i) (n i) / R i
  have he (i : ℕ) : standardizedEndpoint W (lam i) (n i) (d i) =
      ((((column (o i) ((D i).finish 0) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i) -
        (((column (o i) ((D i).start 0) : ℝ) - a i) / R i)) / s i := by
    have hd := Nat.cast_sub (R := ℝ) (show ((D i).start 0).val ≤ ((D i).finish 0).val from hEnd i)
    rw [standardizedEndpoint, div_div, mul_comm (Real.sqrt (n i : ℝ))]
    change ((d i : ℝ) - (n i : ℝ) * stepMean W (lam i)) / probeBlockScale W (lam i) (n i) = _
    dsimp only [d, s]
    rw [hd, ← sub_div, div_div_div_cancel_right₀ (hR i).ne']
    congr 1
    simp only [column, Int.cast_add, Int.cast_natCast]
    ring
  have hStd : Tendsto (fun i => standardizedEndpoint W (lam i) (n i) (d i))
      atTop (𝓝 ((y - x) / c)) := ((hy.sub hx).div hScale hc.ne').congr (fun i => (he i).symm)
  have hLaw := tendsto_scaledScalarBridgeLaw W hS hSpos lam n d hLam hn hLamS hN hStd
  have hAffine := tendsto_affinePathLaw hx hScale hLaw
  rw [affinePathLaw_brownianBridgeLaw x y c hc] at hAffine
  exact hAffine.congr (fun i =>
    (rescaledScalarBridgeLaw_eq_affine W (o i) (D i) (hD i) (hn i) (hEnd i) (hLam i) (a i) (R i)).symm)

end

end SixVertexJams.RowBridge
