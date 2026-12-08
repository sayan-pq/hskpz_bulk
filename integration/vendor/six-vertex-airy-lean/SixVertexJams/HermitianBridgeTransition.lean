import AHPortCompat
import SixVertexJams.HermitianBrownianBridge
import SixVertexJams.HermitianRealCoordinates
import SixVertexJams.BrownianBridgeOneStep
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The adapted Gaussian transition of a Hermitian bridge
-/

namespace SixVertexJams.Dyson

open MeasureTheory ProbabilityTheory Set Brownian
open scoped NNReal BoundedContinuousFunction

noncomputable section

private theorem map_pi_precomp_embedding {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (e : κ ↪ ι) :
    (Measure.pi (fun _ : ι => μ)).map (fun f : ι → A => f ∘ e) =
      Measure.pi (fun _ : κ => μ) := by
  classical
  let C := ((Set.range e)ᶜ : Set ι)
  letI : Fintype C := Fintype.ofFinite _
  let d : κ ⊕ C ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => A) d
  let G := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ C => A)
  have hE := (measurePreserving_piCongrLeft (fun _ : ι => μ) d).symm
  have hG := measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ C => A) (fun _ => μ)
  have hF : MeasurePreserving (Prod.fst : (κ → A) × (C → A) → κ → A)
      ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : C => μ))
      (Measure.pi fun _ : κ => μ) := measurePreserving_fst
  have h := hF.comp (hG.comp hE)
  have he : (fun f : ι → A => f ∘ e) = Prod.fst ∘ G ∘ E.symm := by
    funext f i
    change f (e i) = f (d (.inl i))
    congr 1
  rw [he]
  exact h.map_eq

/-- Each normalized Hermitian real coordinate uses a different scalar bridge. -/
def hermitianCoordinateDriver (n : ℕ) : HermitianCoordinate n ↪ Bool × Fin n × Fin n where
  toFun
    | .inl i => (false, i, i)
    | .inr (ij, b) => (b, ij.val.1, ij.val.2)
  inj' := by
    rintro (i | ⟨ij, b⟩) (j | ⟨kl, d⟩) h
    · have hi : i = j := congrArg (fun q : Bool × Fin n × Fin n => q.2.1) h
      rw [hi]
    · have hi : i = kl.val.1 := congrArg (fun q : Bool × Fin n × Fin n => q.2.1) h
      have hj : i = kl.val.2 := congrArg (fun q : Bool × Fin n × Fin n => q.2.2) h
      exact (kl.property.ne (hi.symm.trans hj)).elim
    · have hi : ij.val.1 = j := congrArg (fun q : Bool × Fin n × Fin n => q.2.1) h
      have hj : ij.val.2 = j := congrArg (fun q : Bool × Fin n × Fin n => q.2.2) h
      exact (ij.property.ne (hi.trans hj.symm)).elim
    · have hB : b = d := congrArg (fun q : Bool × Fin n × Fin n => q.1) h
      have hA : ij = kl := Subtype.ext (Prod.ext
        (congrArg (fun q : Bool × Fin n × Fin n => q.2.1) h)
        (congrArg (fun q : Bool × Fin n × Fin n => q.2.2) h))
      rw [hB, hA]

def hermitianBridgeCoordinatePaths {n : ℕ} (f : HermitianBridgeDrivers n) :
    HermitianCoordinate n → UnitPath :=
  f ∘ hermitianCoordinateDriver n

theorem continuous_hermitianBridgeCoordinatePaths {n : ℕ} :
    Continuous (@hermitianBridgeCoordinatePaths n) :=
  continuous_pi fun i => continuous_apply (hermitianCoordinateDriver n i)

theorem hermitianBridgeCoordinatePaths_law (n : ℕ) :
    (hermitianBridgeDriverMeasure n).map hermitianBridgeCoordinatePaths =
      Measure.pi (fun _ : HermitianCoordinate n => brownianUnitBridgeMeasure) :=
  map_pi_precomp_embedding brownianUnitBridgeMeasure (hermitianCoordinateDriver n)

def hermitianBridgeCoordinateAt {n : ℕ} (f : HermitianBridgeDrivers n) (t : UnitTime) :
    HermitianCoordinate n → ℝ :=
  fun i => hermitianBridgeCoordinatePaths f i t

theorem continuous_hermitianBridgeCoordinateAt {n : ℕ} (t : UnitTime) :
    Continuous (fun f : HermitianBridgeDrivers n => hermitianBridgeCoordinateAt f t) := by
  apply continuous_pi
  intro i
  exact (continuous_eval_const (x := t)).comp ((continuous_apply i).comp
    continuous_hermitianBridgeCoordinatePaths)

theorem hermitianBridgeAt_eq_hermitianOfCoordinates {n : ℕ} (f : HermitianBridgeDrivers n) (t : UnitTime) :
    hermitianBridgeAt f t = hermitianOfCoordinates (hermitianBridgeCoordinateAt f t) := by
  apply Subtype.ext
  ext i j
  change (hermitianBridgeAt f t).val i j = _
  unfold hermitianBridgeAt hermitianOfCoordinates
  dsimp only
  split_ifs <;> rfl

def hermitianBridgePrefix {n : ℕ} (s : UnitTime) (f : HermitianBridgeDrivers n) :
    HermitianCoordinate n → UnitPath :=
  fun i => bridgePrefix s (hermitianBridgeCoordinatePaths f i)

theorem continuous_hermitianBridgePrefix {n : ℕ} (s : UnitTime) :
    Continuous (hermitianBridgePrefix (n := n) s) :=
  continuous_pi fun i => (continuous_bridgePrefix s).comp
    ((continuous_apply i).comp continuous_hermitianBridgeCoordinatePaths)

theorem hermitianBridgePrefix_at_one {n : ℕ} (s : UnitTime) (f : HermitianBridgeDrivers n) :
    (fun i => hermitianBridgePrefix s f i unitTimeOne) = hermitianBridgeCoordinateAt f s := by
  funext i
  exact bridgePrefix_one _ _

/-- Recover an earlier matrix coordinate vector from the normalized prefix. -/
theorem hermitianBridgePrefix_recover {n : ℕ} (s u : UnitTime) (hu : u ≤ s)
    (f : HermitianBridgeDrivers n) :
    (fun i => hermitianBridgePrefix s f i (bridgePrefixTime s u hu)) =
      hermitianBridgeCoordinateAt f u := by
  funext i
  exact bridgePrefix_apply_recover _ _ _ _

/-- The next real-coordinate vector is obtained from the whole past
by adding an independent isotropic Gaussian innovation to the scaled
last coordinate vector. -/
theorem hermitianBridge_prefix_next_law {n : ℕ} (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1) :
    (hermitianBridgeDriverMeasure n).map
        (fun f => (hermitianBridgePrefix s f, hermitianBridgeCoordinateAt f t)) =
      (((hermitianBridgeDriverMeasure n).map (hermitianBridgePrefix s)).prod
        (Measure.pi fun _ : HermitianCoordinate n =>
          gaussianReal 0 (bridgeOneStepVariance s t).toNNReal)).map
        (fun z => (z.1, fun i => bridgeOneStepScale s t * z.1 i unitTimeOne + z.2 i)) := by
  let P := HermitianCoordinate n → UnitPath
  let Z := HermitianCoordinate n → ℝ
  let U := hermitianBridgeCoordinatePaths (n := n)
  let μ := hermitianBridgeDriverMeasure n
  let ν := Measure.pi (fun _ : HermitianCoordinate n => brownianUnitBridgeMeasure)
  let B (p : P) : P := fun i => bridgePrefix s (p i)
  let C (p : P) : P × Z :=
    (B p, fun i => p i t - bridgeOneStepScale s t * p i s)
  let J (z : P × Z) : P × Z :=
    (z.1, fun i => bridgeOneStepScale s t * z.1 i unitTimeOne + z.2 i)
  have hU : Measurable U := continuous_hermitianBridgeCoordinatePaths.measurable
  have hE (u : UnitTime) (i : HermitianCoordinate n) : Measurable (fun p : P => p i u) :=
    (show Continuous (fun p : P => p i u) from
      (continuous_eval_const (x := u)).comp (continuous_apply i)).measurable
  have hB : Measurable B := Measurable.of_eval fun i =>
    (continuous_bridgePrefix s).measurable.comp (measurable_pi_apply i)
  have hC : Measurable C := hB.prodMk (Measurable.of_eval fun i =>
    (hE t i).sub ((hE s i).const_mul _))
  have hJ : Measurable J := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (((hE unitTimeOne i).comp measurable_fst).const_mul _).add
      ((measurable_pi_apply i).comp measurable_snd))
  have hCU : (fun f => (hermitianBridgePrefix s f, hermitianBridgeCoordinateAt f t)) =
      J ∘ C ∘ U := by
    funext f
    refine Prod.ext (by rfl) ?_
    funext i
    change U f i t = bridgeOneStepScale s t * B (U f) i unitTimeOne +
      (U f i t - bridgeOneStepScale s t * U f i s)
    rw [show B (U f) i unitTimeOne = U f i s from bridgePrefix_one _ _]
    ring
  have hBμ : μ.map (hermitianBridgePrefix s) =
      (Measure.pi fun _ : HermitianCoordinate n => brownianUnitBridgeMeasure.map (bridgePrefix s)) := by
    change μ.map (B ∘ U) = _
    rw [← Measure.map_map hB hU, show μ.map U = ν from hermitianBridgeCoordinatePaths_law n]
    exact Measure.pi_map_pi (fun _ => (continuous_bridgePrefix s).measurable.aemeasurable)
  have hCν := brownianUnitBridge_product_prefix_innovation (ι := HermitianCoordinate n) s t hst hs
  change ν.map C = _ at hCν
  rw [hCU, ← Measure.map_map hJ (hC.comp hU), ← Measure.map_map hC hU,
    show μ.map U = ν from hermitianBridgeCoordinatePaths_law n, hCν, hBμ]

/-- Test the Gaussian transition against a bounded continuous function
of the entire prefix and the next matrix coordinate vector. -/
theorem integral_hermitianBridge_prefix_next {n : ℕ} (s t : UnitTime) (hst : s ≤ t)
    (hs : (s : ℝ) < 1)
    (F : ((HermitianCoordinate n → UnitPath) × (HermitianCoordinate n → ℝ)) →ᵇ ℝ) :
    (∫ f, F (hermitianBridgePrefix s f, hermitianBridgeCoordinateAt f t)
      ∂hermitianBridgeDriverMeasure n) =
    ∫ f, ∫ w, F (hermitianBridgePrefix s f,
      fun i => bridgeOneStepScale s t * hermitianBridgeCoordinateAt f s i + w i)
      ∂(Measure.pi fun _ : HermitianCoordinate n =>
        gaussianReal 0 (bridgeOneStepVariance s t).toNNReal) ∂hermitianBridgeDriverMeasure n := by
  let P := HermitianCoordinate n → UnitPath
  let Z := HermitianCoordinate n → ℝ
  let μ := hermitianBridgeDriverMeasure n
  let ν := Measure.pi (fun _ : HermitianCoordinate n =>
    gaussianReal 0 (bridgeOneStepVariance s t).toNNReal)
  let πs := μ.map (hermitianBridgePrefix s)
  let O (f : HermitianBridgeDrivers n) : P × Z :=
    (hermitianBridgePrefix s f, hermitianBridgeCoordinateAt f t)
  let J (z : P × Z) : P × Z :=
    (z.1, fun i => bridgeOneStepScale s t * z.1 i unitTimeOne + z.2 i)
  have hP : Measurable (hermitianBridgePrefix (n := n) s) := (continuous_hermitianBridgePrefix s).measurable
  have hO : Measurable O := hP.prodMk (continuous_hermitianBridgeCoordinateAt t).measurable
  have hEval (i : HermitianCoordinate n) : Continuous (fun p : P => p i unitTimeOne) :=
    (continuous_eval_const (x := unitTimeOne)).comp (continuous_apply i)
  have hJC : Continuous J := continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_const.mul ((hEval i).comp continuous_fst)).add
      ((continuous_apply i).comp continuous_snd))
  have hF : StronglyMeasurable (fun z : P × Z => F (J z)) := (F.continuous.comp hJC).stronglyMeasurable
  haveI : IsProbabilityMeasure πs := Measure.isProbabilityMeasure_map hP.aemeasurable
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hFin : Integrable (fun z : P × Z => F (J z)) (πs.prod ν) :=
    ⟨hF.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun z => F.norm_coe_le_norm (J z))⟩
  have hInner : StronglyMeasurable (fun p : P => ∫ w, F (J (p, w)) ∂ν) :=
    hF.integral_prod_right'
  calc
    (∫ f, F (O f) ∂μ) = ∫ z, F z ∂μ.map O :=
      (integral_map hO.aemeasurable F.continuous.measurable.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(πs.prod ν).map J := by
      have h := hermitianBridge_prefix_next_law (n := n) s t hst hs
      change μ.map O = (πs.prod ν).map J at h
      rw [h]
    _ = ∫ z, F (J z) ∂πs.prod ν :=
      integral_map hJC.measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable
    _ = ∫ p, ∫ w, F (J (p, w)) ∂ν ∂πs := integral_prod _ hFin
    _ = ∫ f, ∫ w, F (J (hermitianBridgePrefix s f, w)) ∂ν ∂μ :=
      integral_map hP.aemeasurable hInner.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun f => by
        apply integral_congr_ae
        exact ae_of_all _ fun w => by
          dsimp only [J]
          simp only [hermitianBridgePrefix, bridgePrefix_one, hermitianBridgeCoordinateAt]

/-- Product-test form of the adapted transition. -/
theorem integral_hermitianBridge_prefix_mul_next {n : ℕ} (s t : UnitTime) (hst : s ≤ t)
    (hs : (s : ℝ) < 1)
    (ψ : (HermitianCoordinate n → UnitPath) →ᵇ ℝ)
    (g : (HermitianCoordinate n → ℝ) →ᵇ ℝ) :
    (∫ f, ψ (hermitianBridgePrefix s f) * g (hermitianBridgeCoordinateAt f t)
      ∂hermitianBridgeDriverMeasure n) =
    ∫ f, ψ (hermitianBridgePrefix s f) * (∫ w, g
      (fun i => bridgeOneStepScale s t * hermitianBridgeCoordinateAt f s i + w i)
      ∂(Measure.pi fun _ : HermitianCoordinate n =>
        gaussianReal 0 (bridgeOneStepVariance s t).toNNReal)) ∂hermitianBridgeDriverMeasure n := by
  let F : ((HermitianCoordinate n → UnitPath) × (HermitianCoordinate n → ℝ)) →ᵇ ℝ :=
    ψ.compContinuous ⟨Prod.fst, continuous_fst⟩ * g.compContinuous ⟨Prod.snd, continuous_snd⟩
  change (∫ f, F (hermitianBridgePrefix s f, hermitianBridgeCoordinateAt f t)
    ∂hermitianBridgeDriverMeasure n) = _
  rw [integral_hermitianBridge_prefix_next s t hst hs F]
  apply integral_congr_ae
  exact ae_of_all _ fun f => by
    change (∫ (w : HermitianCoordinate n → ℝ), ψ (hermitianBridgePrefix s f) * g
      (fun i => bridgeOneStepScale s t * hermitianBridgeCoordinateAt f s i + w i) ∂_) = _
    rw [integral_const_mul]

end

end SixVertexJams.Dyson
