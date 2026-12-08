import AggarwalHuang.DysonStationarySnapshot
import AggarwalHuang.HermitianSnapshot
import AggarwalHuang.GaussianEuclideanMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The standardized Hermitian bridge at two times

The Gaussian innovation of a pinned bridge identifies its
standardized coordinate pair with a rotated independent Gaussian
pair. The rotation angle is controlled by the elapsed OU time.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped NNReal

noncomputable section

def standardizedHermitianCoordinates {n : ℕ} (s : UnitTime) (f : HermitianBridgeDrivers n) :
    EuclideanSpace ℝ (HermitianCoordinate n) :=
  WithLp.toLp 2 ((bridgeStationaryScale s)⁻¹ • hermitianBridgeCoordinateAt f s)

theorem continuous_standardizedHermitianCoordinates {n : ℕ} (s : UnitTime) :
    Continuous (standardizedHermitianCoordinates (n := n) s) := by
  unfold standardizedHermitianCoordinates
  have h : Continuous (fun f : HermitianBridgeDrivers n =>
      (bridgeStationaryScale s)⁻¹ • hermitianBridgeCoordinateAt f s) :=
    (continuous_hermitianBridgeCoordinateAt s).const_smul (bridgeStationaryScale s)⁻¹
  exact (PiLp.continuous_toLp 2 _).comp h

private theorem sFinite_of_finiteMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : SFinite μ := inferInstance

private theorem gaussianCoordinates_map_scale {ι : Type*} [Fintype ι] (d : ℝ) :
    (standardGaussianCoordinates ι).map (fun z => d • z) =
      Measure.pi (fun _ : ι => gaussianReal 0 (d^2).toNNReal) := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => d*x) (fun _ => (measurable_const.mul measurable_id).aemeasurable)
  change (standardGaussianCoordinates ι).map (fun z => d • z) = _ at h
  rw [h]
  apply congrArg Measure.pi
  funext i
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  exact (Real.coe_toNNReal _ (sq_nonneg _)).symm

private theorem hermitianBridge_map_standardized_raw {n : ℕ} {s : UnitTime}
    (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) :
    (hermitianBridgeDriverMeasure n).map
      (fun f => (bridgeStationaryScale s)⁻¹ • hermitianBridgeCoordinateAt f s) =
      standardGaussianCoordinates (HermitianCoordinate n) := by
  let a := bridgeStationaryScale s
  let γ := standardGaussianCoordinates (HermitianCoordinate n)
  have hA : 0 < a := bridgeStationaryScale_pos hs
  have hM (c : ℝ) : Measurable (fun z : HermitianCoordinate n → ℝ => c • z) :=
    continuous_id.const_smul c |>.measurable
  change (hermitianBridgeDriverMeasure n).map
    ((fun z : HermitianCoordinate n → ℝ => a⁻¹ • z) ∘ (fun f => hermitianBridgeCoordinateAt f s)) = γ
  rw [← Measure.map_map (hM _) (continuous_hermitianBridgeCoordinateAt s).measurable,
    hermitianBridgeCoordinateAt_map]
  change (γ.map (fun z => a • z)).map (fun z => a⁻¹ • z) = γ
  rw [Measure.map_map (hM _) (hM _)]
  have hO : (fun z : HermitianCoordinate n → ℝ => a⁻¹ • z) ∘ (fun z => a • z) = id := by
    funext z
    simp [smul_smul,inv_mul_cancel₀ hA.ne']
  rw [hO,Measure.map_id]

private theorem hermitianBridge_map_standardized_pair_raw {n : ℕ} {s t : UnitTime}
    (hst : s ≤ t) (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    let γ := standardGaussianCoordinates (HermitianCoordinate n)
    let ρ := bridgeStationaryCorrelation s t
    (hermitianBridgeDriverMeasure n).map (fun f =>
      ((bridgeStationaryScale s)⁻¹ • hermitianBridgeCoordinateAt f s,
        (bridgeStationaryScale t)⁻¹ • hermitianBridgeCoordinateAt f t)) =
      (γ.prod γ).map (fun z => (z.1,ρ • z.1 + Real.sqrt (1-ρ^2) • z.2)) := by
  let Z := HermitianCoordinate n → ℝ
  let P := HermitianCoordinate n → UnitPath
  let γ := standardGaussianCoordinates (HermitianCoordinate n)
  let μ := hermitianBridgeDriverMeasure n
  let a := bridgeStationaryScale s
  let b := bridgeStationaryScale t
  let c := bridgeOneStepScale s t
  let v := bridgeOneStepVariance s t
  let ρ := bridgeStationaryCorrelation s t
  let H (f : HermitianBridgeDrivers n) := (hermitianBridgePrefix s f,hermitianBridgeCoordinateAt f t)
  let J (z : P × Z) := (z.1,fun i => c*z.1 i unitTimeOne+z.2 i)
  let Q (z : P × Z) := (a⁻¹ • (fun i => z.1 i unitTimeOne), b⁻¹ • z.2)
  let F (p : P) : Z := a⁻¹ • (fun i => p i unitTimeOne)
  let G (z : Z) : Z := Real.sqrt v • z
  let R (z : Z × Z) := (z.1,ρ • z.1 + Real.sqrt (1-ρ^2) • z.2)
  have hH : Measurable H := (continuous_hermitianBridgePrefix s).measurable.prodMk
    (continuous_hermitianBridgeCoordinateAt t).measurable
  have hJ : Measurable J := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
    have he := (continuous_eval_const (x := unitTimeOne)).comp
      ((continuous_apply i).comp (continuous_fst (X := P) (Y := Z)))
    exact (he.measurable.const_mul _).add ((measurable_pi_apply i).comp measurable_snd)
  have hF : Measurable F := by
    have hEv : Continuous (fun p : P => fun i : HermitianCoordinate n => p i unitTimeOne) :=
      continuous_pi fun i => (continuous_eval_const (x := unitTimeOne)).comp (continuous_apply i)
    have hC : Continuous F := hEv.const_smul a⁻¹
    exact hC.measurable
  have hB : Continuous (fun z : P × Z => b⁻¹ • z.2) := continuous_snd.const_smul b⁻¹
  have hQ : Measurable Q := (hF.comp measurable_fst).prodMk hB.measurable
  have hGC : Continuous G := continuous_id.const_smul (Real.sqrt v)
  have hG : Measurable G := hGC.measurable
  have hR : Measurable R := by
    have hC : Continuous (fun z : Z × Z => ρ • z.1 + Real.sqrt (1 - ρ ^ 2) • z.2) :=
      (continuous_fst.const_smul ρ).add (continuous_snd.const_smul (Real.sqrt (1 - ρ ^ 2)))
    exact (continuous_fst.prodMk hC).measurable
  have hP : Measurable (hermitianBridgePrefix (n := n) s) :=
    (continuous_hermitianBridgePrefix s).measurable
  have hJlaw := hermitianBridge_prefix_next_law (n := n) s t hst hs.2
  have hV : 0 ≤ v := bridgeOneStepVariance_nonneg hst
  have hNoise : Measure.pi (fun _ : HermitianCoordinate n => gaussianReal 0 v.toNNReal) = γ.map G := by
    change _ = (standardGaussianCoordinates (HermitianCoordinate n)).map (fun z => Real.sqrt v • z)
    rw [gaussianCoordinates_map_scale,Real.sq_sqrt hV]
  have hRaw : (fun f : HermitianBridgeDrivers n =>
      (a⁻¹ • hermitianBridgeCoordinateAt f s,b⁻¹ • hermitianBridgeCoordinateAt f t)) = Q ∘ H := by
    funext f
    change (a⁻¹ • hermitianBridgeCoordinateAt f s,b⁻¹ • hermitianBridgeCoordinateAt f t) =
      (a⁻¹ • (fun i => hermitianBridgePrefix s f i unitTimeOne),b⁻¹ • hermitianBridgeCoordinateAt f t)
    rw [hermitianBridgePrefix_at_one]
  have hA : 0 < a := bridgeStationaryScale_pos hs
  have hB : 0 < b := bridgeStationaryScale_pos ht
  have hVar : Real.sqrt (1-ρ^2) = b⁻¹*Real.sqrt v := by
    rw [← bridgeStationaryVariance_eq hs ht,Real.sqrt_div hV,Real.sqrt_sq hB.le,div_eq_mul_inv,mul_comm]
  have hCoef : ρ*a⁻¹ = b⁻¹*c := by
    change c*a/b*a⁻¹ = b⁻¹*c
    field_simp [hA.ne',hB.ne']
  have hComp : (Q ∘ J) ∘ Prod.map id G = R ∘ Prod.map F id := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      change b⁻¹*(c*z.1 i unitTimeOne+Real.sqrt v*z.2 i) =
        ρ*(a⁻¹*z.1 i unitTimeOne)+Real.sqrt (1-ρ^2)*z.2 i
      rw [hVar,← mul_assoc ρ,hCoef]
      ring
  have hMapF : (μ.map (hermitianBridgePrefix s)).map F = γ := by
    rw [Measure.map_map hF hP]
    have hC : F ∘ hermitianBridgePrefix s =
        fun f : HermitianBridgeDrivers n => a⁻¹ • hermitianBridgeCoordinateAt f s := by
      funext f
      change a⁻¹ • (fun i => hermitianBridgePrefix s f i unitTimeOne) = _
      rw [hermitianBridgePrefix_at_one]
    rw [hC]
    exact hermitianBridge_map_standardized_raw hs
  change μ.map (fun f => (a⁻¹ • hermitianBridgeCoordinateAt f s,b⁻¹ • hermitianBridgeCoordinateAt f t)) =
    (γ.prod γ).map R
  rw [hRaw,← Measure.map_map hQ hH]
  change μ.map H = _ at hJlaw
  rw [hJlaw,Measure.map_map hQ hJ,hNoise]
  let ν := μ.map (hermitianBridgePrefix s)
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ (hermitianBridgePrefix s)
  letI : SFinite ν := sFinite_of_finiteMeasure ν
  letI : SFinite γ := inferInstanceAs (SFinite (standardGaussianCoordinates (HermitianCoordinate n)))
  change (ν.prod (γ.map G)).map (Q ∘ J) = _
  have h₁ := Measure.map_prod_map ν γ measurable_id hG
  have h₂ := Measure.map_prod_map ν γ hF measurable_id
  rw [Measure.map_id] at h₁ h₂
  have hF' : ν.map F = γ := hMapF
  rw [h₁,Measure.map_map (hQ.comp hJ) (measurable_id.prodMap hG),hComp,
    ← Measure.map_map hR (hF.prodMap measurable_id),← h₂,hF']

theorem hermitianBridge_map_standardized_pair {n : ℕ} {s t : UnitTime}
    (hst : s ≤ t) (hs : (s:ℝ) ∈ Ioo (0:ℝ) 1) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1)
    {θ : ℝ} (hCos : Real.cos θ = bridgeStationaryCorrelation s t)
    (hSin : Real.sin θ = Real.sqrt (1-(bridgeStationaryCorrelation s t)^2)) :
    let γ := standardGaussianEuclidean (HermitianCoordinate n)
    (hermitianBridgeDriverMeasure n).map (fun f =>
      (standardizedHermitianCoordinates s f,standardizedHermitianCoordinates t f)) =
      (γ.prod γ).map (fun z => (z.1,(gaussianPairRotation θ z).1)) := by
  let Z := HermitianCoordinate n → ℝ
  let E := EuclideanSpace ℝ (HermitianCoordinate n)
  let F : Z → E := WithLp.toLp 2
  let Q := Prod.map F F
  let γ := standardGaussianCoordinates (HermitianCoordinate n)
  let ρ := bridgeStationaryCorrelation s t
  let O (f : HermitianBridgeDrivers n) :=
    ((bridgeStationaryScale s)⁻¹ • hermitianBridgeCoordinateAt f s,
      (bridgeStationaryScale t)⁻¹ • hermitianBridgeCoordinateAt f t)
  let R (z : Z × Z) := (z.1,ρ • z.1 + Real.sqrt (1-ρ^2) • z.2)
  let R' (z : E × E) := (z.1,(gaussianPairRotation θ z).1)
  have hF : Measurable F := WithLp.measurable_toLp 2 _
  have hQ : Measurable Q := hF.prodMap hF
  have hO : Measurable O := by
    have hS (u : UnitTime) : Continuous (fun f : HermitianBridgeDrivers n =>
        (bridgeStationaryScale u)⁻¹ • hermitianBridgeCoordinateAt f u) :=
      (continuous_hermitianBridgeCoordinateAt u).const_smul (bridgeStationaryScale u)⁻¹
    exact ((hS s).prodMk (hS t)).measurable
  have hR : Measurable R := by
    have hC : Continuous (fun z : Z × Z => ρ • z.1 + Real.sqrt (1 - ρ ^ 2) • z.2) :=
      (continuous_fst.const_smul ρ).add (continuous_snd.const_smul (Real.sqrt (1 - ρ ^ 2)))
    exact (continuous_fst.prodMk hC).measurable
  have hR' : Measurable R' := (continuous_fst.prodMk
    (continuous_fst.comp (continuous_gaussianPairRotation θ))).measurable
  change (hermitianBridgeDriverMeasure n).map (Q ∘ O) = ((γ.map F).prod (γ.map F)).map R'
  rw [← Measure.map_map hQ hO,hermitianBridge_map_standardized_pair_raw hst hs ht,
    Measure.map_map hQ hR,Measure.map_prod_map γ γ hF hF,Measure.map_map hR' hQ]
  congr 1
  funext z
  apply Prod.ext
  · rfl
  · change WithLp.toLp 2 (ρ • z.1+Real.sqrt (1-ρ^2) • z.2) =
      Real.cos θ • WithLp.toLp 2 z.1 + Real.sin θ • WithLp.toLp 2 z.2
    rw [hCos,hSin]
    rfl

theorem arccos_exp_neg_sq_le {x : ℝ} (hx : 0 ≤ x) :
    (Real.arccos (Real.exp (-x)))^2 ≤ (Real.pi^2/2)*x := by
  let θ := Real.arccos (Real.exp (-x))
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hθ : |θ| ≤ Real.pi := by
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  have hC := Real.cos_le_one_sub_mul_cos_sq hθ
  rw [Real.cos_arccos (by linarith [Real.exp_pos (-x)] : -1 ≤ Real.exp (-x)) he] at hC
  have hE : 1-x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
  have h := hE.trans hC
  have hπ : 0 < 2/Real.pi^2 := by positivity
  have hu : (2/Real.pi^2)*θ^2 ≤ x := by linarith
  have hv : θ^2 ≤ x / (2/Real.pi^2) :=
    (le_div_iff₀ hπ).mpr ((mul_comm _ _).trans_le hu)
  exact hv.trans_eq (by field_simp)

end

end AggarwalHuang
