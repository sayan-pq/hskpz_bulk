import AggarwalHuang.GaussianMeshGapReduction
import AggarwalHuang.OneWallMidpointKernel
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# The one-site heat bath on a finite Gaussian mesh
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

abbrev GaussianMesh (k n : ℕ) := Fin k → Fin (n+1) → ℝ

/-- Neighbors in the extended mesh determine the conditional Gaussian mean. -/
def gaussianMeshMidpointMean {k n : ℕ} (x y : Fin (n+1) → ℝ) (j : Fin k)
    (z : GaussianMesh k n) (i : Fin (n+1)) : ℝ :=
  let M := meshWithEndpoints x y z
  (M j.castSucc.castSucc i+M j.succ.succ i)/2

private theorem continuous_meshWithEndpoints {E : Type*} [TopologicalSpace E] {k : ℕ}
    (x y : E) (r : Fin (k+2)) :
    Continuous (fun z : Fin k → E => meshWithEndpoints x y z r) := by
  cases r using Fin.lastCases with
  | last => simpa only [meshWithEndpoints_last] using continuous_const (y := y)
  | cast r =>
    cases r using Fin.cases with
    | zero =>
      rw [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl]
      simpa only [meshWithEndpoints_zero] using continuous_const (y := x)
    | succ r => simpa only [meshWithEndpoints_interior] using continuous_apply r

theorem continuous_gaussianMeshMidpointMean {k n : ℕ}
    (x y : Fin (n+1) → ℝ) (j : Fin k) :
    Continuous (gaussianMeshMidpointMean x y j) := by
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp (continuous_meshWithEndpoints x y _)).add
    ((continuous_apply i).comp (continuous_meshWithEndpoints x y _))).div_const 2

def gaussianMeshMidpointVariance (k : ℕ) : ℝ≥0 := (1/(2*(k+1 : ℝ))).toNNReal

theorem gaussianMeshMidpointVariance_ne_zero (k : ℕ) : gaussianMeshMidpointVariance k ≠ 0 :=
  ne_of_gt (Real.toNNReal_pos.mpr (by positivity))

private theorem heatDensity_twoStep_midpointPDF {s : ℝ} (hs : 0 < s)
    (a b z : ℝ) :
    heatDensity s (z-a) * heatDensity s (b-z) =
      heatDensity (2*s) (b-a) *
        gaussianPDFReal ((a+b)/2) (s/2).toNNReal z := by
  have hs2 : 0 ≤ s/2 := by positivity
  have hs' : s ≠ 0 := hs.ne'
  simp only [heatDensity,gaussianPDFReal_def,Real.coe_toNNReal _ hs2]
  have he :
      -(z-a)^2/(2*s) + -(b-z)^2/(2*s) =
        -(b-a)^2/(2*(2*s)) + -(z-(a+b)/2)^2/(2*(s/2)) := by
    field_simp
    ring
  have hC :
      (Real.sqrt (2*Real.pi*s))⁻¹ * (Real.sqrt (2*Real.pi*s))⁻¹ =
        (Real.sqrt (2*Real.pi*(2*s)))⁻¹ * (Real.sqrt (2*Real.pi*(s/2)))⁻¹ := by
    have hp := Real.pi_pos
    rw [← mul_inv,← mul_inv,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (Real.exp (-(b-a)^2/(2*(2*s)))),
    ← Real.exp_add,← Real.exp_add,hC,he]

private theorem meshWithEndpoints_update_ne {E : Type*} {k : ℕ}
    (x y : E) (z : Fin k → E) (j : Fin k) (w : E)
    (r : Fin (k+2)) (hr : r ≠ j.succ.castSucc) :
    meshWithEndpoints x y (Function.update z j w) r = meshWithEndpoints x y z r := by
  cases r using Fin.lastCases with
  | last => simp
  | cast r =>
    cases r using Fin.cases with
    | zero =>
      rw [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl]
      simp
    | succ r =>
      simp only [meshWithEndpoints_interior]
      exact Function.update_of_ne (by rintro rfl; exact hr rfl) _ _

theorem gaussianMeshMidpointMean_update_self {k n : ℕ}
    (x y : Fin (n+1) → ℝ) (j : Fin k) (z : GaussianMesh k n) (w : Fin (n+1) → ℝ) :
    gaussianMeshMidpointMean x y j (Function.update z j w) = gaussianMeshMidpointMean x y j z := by
  funext i
  unfold gaussianMeshMidpointMean
  dsimp only
  rw [meshWithEndpoints_update_ne,meshWithEndpoints_update_ne]
  · intro h
    have hh := congrArg Fin.val h
    simp at hh
  · intro h
    have hh := congrArg Fin.val h
    simp at hh

theorem continuous_gaussianMeshUpdate {k n : ℕ} (j : Fin k) :
    Continuous (fun p : GaussianMesh k n × (Fin (n+1) → ℝ) => Function.update p.1 j p.2) := by
  apply continuous_pi
  intro r
  by_cases hr : r = j
  · subst r
    simpa only [Function.update_self] using
      (continuous_snd : Continuous (Prod.snd : GaussianMesh k n × (Fin (n+1) → ℝ) → _))
  · simpa only [Function.update_of_ne hr, Function.comp_def] using (continuous_apply r).comp continuous_fst

def gaussianMeshOneSiteProbability {k n : ℕ} (x y : Fin (n+1) → ℝ) (j : Fin k)
    (f : Option ℝ) (z : GaussianMesh k n) : ProbabilityMeasure (GaussianMesh k n) :=
  (lowerMidpointProbability (gaussianMeshMidpointVariance_ne_zero k) f
    (gaussianMeshMidpointMean x y j z)).map
      (Function.update z j)

theorem continuous_gaussianMeshOneSiteProbability {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (j : Fin k) (f : Option ℝ) :
    Continuous (gaussianMeshOneSiteProbability x y j f) := by
  let S (z : GaussianMesh k n) :=
    lowerMidpointProbability (gaussianMeshMidpointVariance_ne_zero k) f
      (gaussianMeshMidpointMean x y j z)
  have hS : Continuous S := (continuous_lowerMidpointLaw _ f).comp
    (continuous_gaussianMeshMidpointMean x y j)
  let D (z : GaussianMesh k n) : ProbabilityMeasure (GaussianMesh k n) := diracProba z
  have hD : Continuous D := continuous_diracProba
  let G (q : GaussianMesh k n × (Fin (n+1) → ℝ)) := Function.update q.1 j q.2
  have hG : Continuous G := continuous_gaussianMeshUpdate j
  have h := (ProbabilityMeasure.continuous_map hG).comp
    ((ProbabilityMeasure.continuous_prod : Continuous (fun p : ProbabilityMeasure (GaussianMesh k n) ×
      ProbabilityMeasure (Fin (n+1) → ℝ) => p.1.prod p.2)).comp (hD.prodMk hS))
  refine h.congr fun z => ?_
  apply Subtype.ext
  change Measure.map G (((D z).prod (S z)).toMeasure) =
      (S z).toMeasure.map (fun w => Function.update z j w)
  rw [ProbabilityMeasure.toMeasure_prod,show (D z).toMeasure = Measure.dirac z from rfl,
    Measure.dirac_prod,Measure.map_map hG.measurable measurable_prodMk_left]
  rfl

def gaussianMeshOneSiteKernel {k n : ℕ} (x y : Fin (n+1) → ℝ) (j : Fin k) (f : Option ℝ) :
    Kernel (GaussianMesh k n) (GaussianMesh k n) :=
  probKernel (gaussianMeshOneSiteProbability x y j f)
    (continuous_probMeasurable _ (continuous_gaussianMeshOneSiteProbability x y j f))

instance gaussianMeshOneSiteKernel_isMarkov {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (j : Fin k) (f : Option ℝ) : IsMarkovKernel (gaussianMeshOneSiteKernel x y j f) := by
  unfold gaussianMeshOneSiteKernel
  infer_instance

theorem gaussianMeshOneSiteKernel_apply {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (j : Fin k) (f : Option ℝ) (z : GaussianMesh k n) :
    gaussianMeshOneSiteKernel x y j f z =
      (lowerMidpointLaw (gaussianMeshMidpointMean x y j z)
        (gaussianMeshMidpointVariance k) f).map (Function.update z j) := rfl

private theorem meshWithEndpoints_apply {n k : ℕ} (x y : Fin (n+1) → ℝ)
    (z : GaussianMesh k n) (r : Fin (k+2)) (i : Fin (n+1)) :
    meshWithEndpoints x y z r i = meshWithEndpoints (x i) (y i) (fun a => z a i) r := by
  cases r using Fin.lastCases with
  | last => simp only [meshWithEndpoints_last]
  | cast r =>
    cases r using Fin.cases with
    | zero => simp only [show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero]
    | succ r => simp only [meshWithEndpoints_interior]

theorem independentBridgeMeshDensity_eq_heatProduct {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (z : GaussianMesh k n) :
    independentBridgeMeshDensity x y z =
      (∏ r : Fin (k+1), diagonalHeatProduct (1/(k+1 : ℝ))
        (meshWithEndpoints x y z r.castSucc) (meshWithEndpoints x y z r.succ)) /
      diagonalHeatProduct 1 x y := by
  unfold independentBridgeMeshDensity bridgeMeshPositionDensity diagonalHeatProduct
  simp only [← meshWithEndpoints_apply,Finset.prod_div_distrib,Nat.cast_succ]
  rw [Finset.prod_comm]

theorem independentBridgeMeshDensity_pos {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (z : GaussianMesh k n) : 0 < independentBridgeMeshDensity x y z := by
  rw [independentBridgeMeshDensity_eq_heatProduct]
  exact div_pos (Finset.prod_pos fun _ _ => diagonalHeatProduct_pos (by positivity) _ _)
    (diagonalHeatProduct_pos zero_lt_one _ _)

/-- The factor of the bridge density that remains after the conditional midpoint density is removed. -/
def gaussianMeshOffSiteDensity {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (j : Fin k) (z : GaussianMesh k n) : ℝ :=
  let s : ℝ := 1/(k+1 : ℝ)
  let a := meshWithEndpoints x y z
  (diagonalHeatProduct (2*s) (a j.castSucc.castSucc) (a j.succ.succ) *
    ∏ r ∈ ({j.castSucc,j.succ} : Finset (Fin (k+1)))ᶜ,
      diagonalHeatProduct s (a r.castSucc) (a r.succ)) /
    diagonalHeatProduct 1 x y

theorem gaussianMeshOffSiteDensity_pos {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (j : Fin k) (z : GaussianMesh k n) : 0 < gaussianMeshOffSiteDensity x y j z :=
  div_pos (mul_pos (diagonalHeatProduct_pos (by positivity) _ _)
    (Finset.prod_pos fun _ _ => diagonalHeatProduct_pos (by positivity) _ _))
    (diagonalHeatProduct_pos zero_lt_one _ _)

theorem independentBridgeMeshDensity_oneSite {k n : ℕ} (x y : Fin (n+1) → ℝ)
    (j : Fin k) (z : GaussianMesh k n) (w : Fin (n+1) → ℝ) :
    independentBridgeMeshDensity x y (Function.update z j w) =
      gaussianMeshOffSiteDensity x y j z *
        midpointDensity (gaussianMeshMidpointMean x y j z) (gaussianMeshMidpointVariance k) w := by
  let s : ℝ := 1/(k+1 : ℝ)
  let a := meshWithEndpoints x y z
  let b := meshWithEndpoints x y (Function.update z j w)
  let steps : Finset (Fin (k+1)) := {j.castSucc,j.succ}
  have hjs : j.castSucc ≠ j.succ := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  have hcentral : b j.succ.castSucc = w := by
    change meshWithEndpoints x y (Function.update z j w) j.succ.castSucc = w
    rw [meshWithEndpoints_interior,Function.update_self]
  have hleft : b j.castSucc.castSucc = a j.castSucc.castSucc :=
    meshWithEndpoints_update_ne x y z j w _ (by
      intro h
      have hh := congrArg Fin.val h
      simp at hh)
  have hright : b j.succ.succ = a j.succ.succ :=
    meshWithEndpoints_update_ne x y z j w _ (by
      intro h
      have hh := congrArg Fin.val h
      simp at hh)
  have hparts : (∏ r ∈ stepsᶜ, diagonalHeatProduct s (b r.castSucc) (b r.succ)) =
      ∏ r ∈ stepsᶜ, diagonalHeatProduct s (a r.castSucc) (a r.succ) := by
    apply Finset.prod_congr rfl
    intro r hr
    have hr' : r ∉ steps := Finset.mem_compl.mp hr
    have h₁ : r.castSucc ≠ j.succ.castSucc := by
      intro h
      have he : r = j.succ := Fin.ext (congrArg (fun q : Fin (k+2) => q.val) h)
      exact hr' (by simp [steps,he])
    have h₂ : r.succ ≠ j.succ.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      have he : r = j.castSucc := Fin.ext (by simpa using hv)
      exact hr' (by simp [steps,he])
    rw [show b r.castSucc = a r.castSucc from meshWithEndpoints_update_ne x y z j w _ h₁,
      show b r.succ = a r.succ from meshWithEndpoints_update_ne x y z j w _ h₂]
  have hpair : diagonalHeatProduct s (a j.castSucc.castSucc) w *
      diagonalHeatProduct s w (a j.succ.succ) =
      diagonalHeatProduct (2*s) (a j.castSucc.castSucc) (a j.succ.succ) *
        midpointDensity (gaussianMeshMidpointMean x y j z) (gaussianMeshMidpointVariance k) w := by
    simp only [diagonalHeatProduct,midpointDensity,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [heatDensity_twoStep_midpointPDF (show 0 < s by dsimp [s]; positivity)]
    congr 2
    unfold gaussianMeshMidpointVariance s
    congr 1
    field_simp
  rw [independentBridgeMeshDensity_eq_heatProduct]
  change (∏ r : Fin (k+1), diagonalHeatProduct s (b r.castSucc) (b r.succ)) /
      diagonalHeatProduct 1 x y = _
  rw [← Finset.prod_mul_prod_compl steps, hparts]
  have hfin : (∏ r ∈ steps, diagonalHeatProduct s (b r.castSucc) (b r.succ)) =
      diagonalHeatProduct s (a j.castSucc.castSucc) w *
        diagonalHeatProduct s w (a j.succ.succ) := by
    simp only [steps,Finset.prod_pair hjs,
      show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,hcentral,hleft,hright]
  rw [hfin,hpair]
  unfold gaussianMeshOffSiteDensity
  change (_ * _ * _) / _ = (_ * _) / _ * _
  ring

end
end AggarwalHuang
