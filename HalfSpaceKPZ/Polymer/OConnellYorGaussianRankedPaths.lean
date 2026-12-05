module

public import HalfSpaceKPZ.Polymer.OConnellYorGaussianWickPathPositivity
public import HalfSpaceKPZ.Polymer.OConnellYorGaussianScalarBridge
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingInterpolationLimit
import HalfSpaceKPZ.Probability.LocalHolderVersions
import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # The continuum ranked log paths on one physical white noise -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A measurable continuous family of all ranked logs, with the exact
pointwise Gaussian bridge realizations on the same white noise. -/
structure OYGaussianRankedPathVersion (t : ℝ) (ht : 0 < t) where
  paths : (NoiseTests → ℝ) → ℕ → C(ℝ,ℝ)
  measurable_paths : Measurable paths
  ae_eq (m : ℕ) (x : ℝ) :
    (fun ω ↦ oyGaussianCoalescingRankedLog m t (-x) ht ω) =ᵐ[whiteNoiseLaw]
      fun ω ↦ paths ω m x

/-- Local Hölder versions of each positive partition field give a single
continuous ranked version on the whole real spatial line. -/
theorem nonempty_oyGaussianRankedPathVersion_of_local_holder {t : ℝ} (ht : 0 < t)
    (hLocal : ∀ m : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ,
      ∃ Y : Icc (-((n:ℝ)+1)) ((n:ℝ)+1) → (NoiseTests → ℝ) → ℝ,
      (∀ x, ⇑(oyGaussianCoalescingWickLimit m t (-x.val) ht) =ᵐ[whiteNoiseLaw] Y x) ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, dist u v ≤ 1 →
        dist (Y u ω) (Y v ω) ≤ C*dist u v ^ α) :
    Nonempty (OYGaussianRankedPathVersion t ht) := by
  have hPart (m : ℕ) : ∃ Y : ℝ → (NoiseTests → ℝ) → ℝ,
      (∀ x, ⇑(oyGaussianCoalescingWickLimit m t (-x) ht) =ᵐ[whiteNoiseLaw] Y x) ∧
      (∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x ↦ Y x ω) ∧ ∀ x, 0 < Y x ω) := by
    obtain ⟨α,hα,hL⟩ := hLocal m
    let U (n : ℕ) := Ioo (-((n:ℝ)+1)) ((n:ℝ)+1)
    have hCov (x : ℝ) : ∃ n, x ∈ U n := by
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      have h := abs_lt.mp hn
      exact ⟨n,by constructor <;> linarith only [h.1,h.2]⟩
    obtain ⟨Y,hY,hH⟩ := exists_locally_holder_modification_of_open_cover
      (fun x ↦ ⇑(oyGaussianCoalescingWickLimit m t (-x) ht)) U (fun _ ↦ isOpen_Ioo) hCov hα (by
        intro n
        obtain ⟨Z,hZ,hHolder⟩ := hL n
        let r (x : U n) : Icc (-((n:ℝ)+1)) ((n:ℝ)+1) := ⟨x.val,Ioo_subset_Icc_self x.property⟩
        exact ⟨fun x ↦ Z (r x),fun x ↦ hZ (r x),
          hHolder.mono fun _ ⟨C,hC,h⟩ ↦ ⟨C,hC,fun u v huv ↦ h (r u) (r v) huv⟩⟩)
    exact ⟨Y,hY,(hH.mono fun _ h ↦ h.1).and
      (ae_forall_pos_oyGaussianCoalescingWick_of_locally_holder m ht hα Y hY (hH.mono fun _ h ↦ h.2))⟩
  choose Y hY hYc using hPart
  let F (m : ℕ) (x : ℝ) (ω : NoiseTests → ℝ) :=
    log (oyGaussianConsecutiveNormalizer (m+1) t (-x) * Y m x ω)
  have hFcont (m : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x ↦ F m x ω) := by
    filter_upwards [hYc m] with ω ⟨hCont,hPos⟩
    have hNorm : Continuous (fun x : ℝ ↦ oyGaussianConsecutiveNormalizer (m+1) t (-x)) := by
      unfold oyGaussianConsecutiveNormalizer
      exact continuous_const.mul ((continuous_heatKernel _).comp continuous_neg |>.pow (m+1))
    exact (hNorm.mul hCont).log fun x ↦
      (mul_pos (oyGaussianConsecutiveNormalizer_pos _ ht _) (hPos x)).ne'
  have hFmeas (m : ℕ) (x : ℝ) : AEMeasurable (F m x) whiteNoiseLaw := by
    have hMeas : AEMeasurable (⇑(oyGaussianCoalescingWickLimit m t (-x) ht)) whiteNoiseLaw :=
      (Lp.stronglyMeasurable _).measurable.aemeasurable
    exact Real.measurable_log.comp_aemeasurable ((hMeas.congr (hY m x)).const_mul _)
  choose G hGm hGc hGe using fun m ↦
    exists_measurable_continuous_version (F m) (hFmeas m) (hFcont m)
  let P (m : ℕ) (ω : NoiseTests → ℝ) : C(ℝ,ℝ) := ⟨fun x ↦ G m x ω,hGc m ω⟩
  have hPm (m : ℕ) : Measurable (P m) := ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (hGm m).comp (measurable_const.prodMk measurable_id)
  let Q (ω : NoiseTests → ℝ) (m : ℕ) : C(ℝ,ℝ) :=
    match m with
    | 0 => P 0 ω
    | j+1 => P (j+1) ω-P j ω
  have hQ : Measurable Q := Measurable.of_eval fun m ↦ by
    cases m with
    | zero => exact hPm 0
    | succ j =>
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact ((ContinuousMap.measurable_eval x).comp (hPm (j+1))).sub
        ((ContinuousMap.measurable_eval x).comp (hPm j))
  refine ⟨⟨Q,hQ,fun m x ↦ ?_⟩⟩
  cases m with
  | zero =>
    filter_upwards [hY 0 x,hGe 0] with ω h h'
    change log (oyGaussianConsecutiveNormalizer 1 t (-x) * oyGaussianCoalescingWickLimit 0 t (-x) ht ω) = G 0 x ω
    rw [h]
    exact h' x
  | succ m =>
    filter_upwards [hY (m+1) x,hY m x,hGe (m+1),hGe m] with ω h₁ h₀ h₁' h₀'
    change log (oyGaussianConsecutiveNormalizer (m+2) t (-x) * oyGaussianCoalescingWickLimit (m+1) t (-x) ht ω) -
      log (oyGaussianConsecutiveNormalizer (m+1) t (-x) * oyGaussianCoalescingWickLimit m t (-x) ht ω) =
        G (m+1) x ω-G m x ω
    rw [h₁,h₀]
    exact congrArg₂ (·-·) (h₁' x) (h₀' x)

/-- The entire fixed-duration continuum ranked line ensemble has a
measurable continuous version on the physical white noise. -/
theorem nonempty_oyGaussianRankedPathVersion {t : ℝ} (ht : 0 < t) :
    Nonempty (OYGaussianRankedPathVersion t ht) := by
  apply nonempty_oyGaussianRankedPathVersion_of_local_holder ht
  intro m
  refine ⟨oyConsecutiveEndpointMomentExponent (m+1)/4,
    div_pos (oyConsecutiveEndpointMomentExponent_pos _) (by norm_num),fun n ↦ ?_⟩
  obtain ⟨Y,hY,hH,_⟩ := exists_holder_tendsto_uniform_oyInterpolatedCoalescingWickPartition
    m (R := (n:ℝ)+1) ht (by positivity)
  exact ⟨Y,hY,hH⟩

/-- The canonical top path is the logarithm of any actual continuous SHE
version simultaneously at every real spatial endpoint. -/
theorem OYGaussianRankedPathVersion.ae_top_eq_log_fullSHE {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x : ℝ,
      G.paths ω 0 x = log (Z.kernel ⟨((0,0),(x,t)),mem_univ _,mem_univ _,ht⟩ ω) := by
  let p (x : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(x,t)),mem_univ _,mem_univ _,ht⟩
  have hp : Continuous p := by unfold p; fun_prop
  apply ae_forall_eq_of_ae_continuous (X := fun x ω ↦ G.paths ω 0 x)
    (Y := fun x ω ↦ log (Z.kernel (p x) ω))
  · exact ae_of_all _ fun ω ↦ (G.paths ω 0).continuous
  · filter_upwards [Z.ae_continuous_and_holder,Z.ae_pos_full] with ω hCont hPos
    exact (hCont.1.comp hp).log fun x ↦ (hPos (p x)).ne'
  · exact fun x ↦ (G.ae_eq 0 x).symm.trans (ae_oyGaussianCoalescingRankedLog_zero_eq_log_continuousSHE Z ht x)

end HalfSpaceKPZ.Polymer
