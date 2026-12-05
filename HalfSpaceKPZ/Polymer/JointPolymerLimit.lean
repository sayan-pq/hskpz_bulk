module

public import HalfSpaceKPZ.Polymer.WalkKernelConvergence
import HalfSpaceKPZ.Polymer.WalkTerminal
public import HalfSpaceKPZ.Polymer.WalkChaosTails

/-! # The joint intermediate-disorder limit for the three polymer models -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A component of the mixed finite list in Theorem 2.1. The Robin parameter
is used only for the reflected walk. -/
structure WalkLimitInput where
  kind : WalkKind
  alpha : ℝ
  p : ℕ → EvenSite
  q : ℕ → EvenSite
  a : ℝ × ℝ
  b : ℝ × ℝ
  time_lt : a.2 < b.2
  start_limit : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a)
  end_limit : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b)
  start_domain : walkSpatialDomain kind a.1
  end_domain : walkSpatialDomain kind b.1
  lattice_domain : ∀ᶠ N in atTop,
    walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N))

/-- The original lattice partition with the normalization of (2.9). All
arguments use the same bulk and quantile-coupled diagonal environment. -/
@[expose] noncomputable def normalizedLogGammaPartition (N : ℕ) (kind : WalkKind) (α : ℝ)
    (p q : EvenSite) (ω : Environment) : ℝ :=
  (N : ℝ) ^ (stepCount p q / 2 + 1) * partition
    (match kind with
      | .full => bulkWeight ω
      | .killed => dirichletWeights (bulkWeight ω)
      | .reflected => halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) p q

theorem measurable_normalizedLogGammaPartition (N : ℕ) (kind : WalkKind) (α : ℝ) (p q : EvenSite) :
    Measurable (normalizedLogGammaPartition N kind α p q) := by
  let w (ω : Environment) : Site → ℝ := match kind with
    | .full => bulkWeight ω
    | .killed => dirichletWeights (bulkWeight ω)
    | .reflected => halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)
  have hw (v : Site) : Measurable (fun ω ↦ w ω v) := by
    cases kind
    · exact measurable_environment_bulkWeight v
    · simp only [w, dirichletWeights, halfWeights]
      split_ifs <;> first | exact measurable_environment_bulkWeight v | exact measurable_const
    · simp only [w, halfWeights]
      split_ifs <;> first | exact measurable_environment_bulkWeight v |
        exact measurable_environment_boundaryWeight _ _ _ | exact measurable_const
  have hP : Measurable (fun ω ↦ partition (w ω) p q) := by
    unfold partition
    apply Finset.measurable_fun_sum
    intro word _
    split
    · unfold pathWeight
      let V := vertices (p : Site) (List.ofFn word)
      simpa only [List.map_map, Function.comp_def] using
        (List.measurable_fun_prod (V.map (fun v ω ↦ w ω v)) (fun f hf ↦ by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
          exact hw v))
    · exact measurable_const
  exact hP.const_mul _

theorem measurable_walkModelPrefix (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site) :
    Measurable (walkModelPrefix N kind m p q) := by
  rw [show walkModelPrefix N kind m p q = fun ω ↦ walkModelEndpointFactor N kind q *
      discreteChaos (bulkNoise N)
        ((robinDepartureUniverse p q).powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v))
        (fun M ↦ bulkWalkNoiseCoefficient N ^ M.card * walkConstrainedPrefix kind (walkModelMean kind m) p q M)
        ω from funext (walkModelPrefix_eq_discreteChaos N kind m p q)]
  unfold discreteChaos
  exact (Finset.measurable_fun_sum _ fun M _ ↦
    (Finset.measurable_fun_prod _ fun v _ ↦ measurable_bulkNoise N v).const_mul _).const_mul _

/-- The Gaussian comparison for the continuum model in a component. -/
@[expose] noncomputable def walkModelKernelBound (kind : WalkKind) (α T : ℝ) :
    GaussianKernelBound (walkContinuumKernel kind α) T := by
  cases kind
  · exact fullSHEKernelBound T
  · exact dirichletSHEKernelBound T
  · exact robinSHEKernelBound α T

theorem bulkLogGamma_correction_memLp {N : ℝ} (hN : 1 ≤ sqrt N)
    (kind : WalkKind) (p q : Site) :
    MemLp (fun ω ↦ bulkLogGammaPrefix kind N p q ω * bulkLogGammaWalkWeight N q ω -
      bulkLogGammaPrefix kind N p q ω) 2 (environmentLaw (latticeTheta N)) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  let X := bulkLogGammaWalkWeight N
  have hi := iIndepFun_bulkLogGammaWalkWeight hθ
  have hm := measurable_bulkLogGammaWalkWeight N
  have h₁ (v : Site) := (bulkLogGammaWalkWeight_moments hN v).1
  have h₂ (v : Site) := (bulkLogGammaWalkWeight_moments hN v).2.1
  have hProd := (memLp_walkPrefix_mul_terminal X hi hm h₁ h₂ kind p q).const_mul (sqrt N / 2)
  have hp := (memLp_walkPrefix_of_independent X hi hm h₁ h₂ kind p q).const_mul (sqrt N / 2)
  refine (memLp_congr_ae (Eventually.of_forall (fun ω ↦ ?_))).mp (hProd.sub hp)
  simp only [Pi.sub_apply, bulkLogGammaPrefix, X]
  ring

/-- The lattice model and its mean-wall prefix differ by an eventual L² error
whose second moment vanishes along any of the manuscript's endpoint sequences. -/
theorem WalkLimitInput.prefix_replacement (d : WalkLimitInput) :
    let P N := normalizedLogGammaPartition N d.kind d.alpha (d.p N) (d.q N)
    let Q N := walkModelPrefix N d.kind (walkDiffusiveTilt d.alpha N) (d.p N) (d.q N)
    (∀ᶠ N : ℕ in atTop, MemLp (fun ω ↦ P N ω - Q N ω) 2 (environmentLaw (latticeTheta N))) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (P N ω - Q N ω) ^ 2 ∂environmentLaw (latticeTheta N)) atTop (𝓝 0) := by
  rcases d with ⟨kind, α, p, q, a, b, hab, hp, hq, _, _, hclosed⟩
  intro P Q
  have hp' : Tendsto (fun N : ℕ ↦ (time (p N) : ℝ) / N) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hp
  have hq' : Tendsto (fun N : ℕ ↦ (time (q N) : ℝ) / N) atTop (𝓝 b.2) :=
    (continuous_snd.tendsto b).comp hq
  have hw := eventually_stepCount_diffusive hab hp' hq'
  have hsqrt : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hN₀ := eventually_gt_atTop (0 : ℕ)
  have hN₁ := hsqrt.eventually_ge_atTop 1
  have hbulk := tendsto_bulkLogGamma_terminal_replacement p q hab hp' hq'
  cases kind with
  | full =>
    have he (N : ℕ) (hN : 0 < N) (ω : Environment) :
        Q N ω = bulkLogGammaPrefix .full N (p N) (q N) ω :=
      walkModelPrefix_full_eq N hN _ _ _ _
    constructor
    · filter_upwards [hw, hN₀, hN₁] with N hW hN h1
      simp_rw [he N hN, show ∀ ω, P N ω = bulkLogGammaPrefix .full N (p N) (q N) ω *
        bulkLogGammaWalkWeight N (q N) ω from normalized_fullLogGammaPartition_eq N (Nat.cast_nonneg _) _ _ hW.1]
      exact bulkLogGamma_correction_memLp h1 .full _ _
    · refine hbulk.1.congr' ?_
      filter_upwards [hN₀] with N hN
      simp_rw [he N hN]
      rfl
  | killed =>
    have he (N : ℕ) (hN : 0 < N) (ω : Environment) :
        Q N ω = bulkLogGammaPrefix .killed N (p N) (q N) ω :=
      walkModelPrefix_killed_eq N hN _ _ _ _
    constructor
    · filter_upwards [hw, hN₀, hN₁] with N hW hN h1
      simp_rw [he N hN, show ∀ ω, P N ω = bulkLogGammaPrefix .killed N (p N) (q N) ω *
        bulkLogGammaWalkWeight N (q N) ω from normalized_dirichletLogGammaPartition_eq N (Nat.cast_nonneg _) _ _ hW.1]
      exact bulkLogGamma_correction_memLp h1 .killed _ _
    · refine hbulk.2.congr' ?_
      filter_upwards [hN₀] with N hN
      simp_rw [he N hN]
      rfl
  | reflected =>
    let R (N : ℕ) := robinLogGammaPrefix N α (p N) (q N)
    let Q' (N : ℕ) := robinLogGammaMeanWallPrefix N α (p N) (q N)
    have he (N : ℕ) (hN : 0 < N) (ω : Environment) : Q N ω = Q' N ω :=
      walkModelPrefix_reflected_eq N hN α _ _ _
    have hPos : ∀ᶠ N in atTop, 0 ≤ position (p N) ∧ 0 ≤ position (q N) := by
      filter_upwards [hclosed] with N hN
      exact ⟨hN.1.resolve_left (by intro h; cases h), hN.2.resolve_left (by intro h; cases h)⟩
    have hlim := tendsto_robinLogGamma_wall_and_terminal_replacement α p q hab hp' hq' hPos
    have hlarge := hsqrt.eventually_ge_atTop (2 * (|α - 1 / 2| + 1))
    have hmem : ∀ᶠ N : ℕ in atTop, MemLp (fun ω ↦ R N ω - Q' N ω) 2 (environmentLaw (latticeTheta N)) ∧
        MemLp (fun ω ↦ P N ω - R N ω) 2 (environmentLaw (latticeTheta N)) := by
      filter_upwards [hw, hN₀, hlarge] with N hW hN hL
      exact memLp_robinLogGamma_corrections (by exact_mod_cast hN) hL (p N) (q N) hW.1
    constructor
    · filter_upwards [hmem, hN₀] with N hM hN
      refine (memLp_congr_ae (Eventually.of_forall (fun ω ↦ ?_))).mp (hM.2.add hM.1)
      rw [he N hN, Pi.add_apply, sub_add_sub_cancel]
    · have ht := (hlim.2.add hlim.1).const_mul (2 : ℝ)
      simp only [add_zero, mul_zero] at ht
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ ht
      filter_upwards [hmem, hN₀] with N hM hN
      have hI₁ := hM.1.integrable_sq
      have hI₂ := hM.2.integrable_sq
      have hI := (hM.2.add hM.1).integrable_sq
      have hs : (∫ ω, (P N ω - Q N ω) ^ 2 ∂environmentLaw (latticeTheta N)) =
          ∫ ω, ((P N ω - R N ω) + (R N ω - Q' N ω)) ^ 2 ∂environmentLaw (latticeTheta N) := by
        simp_rw [he N hN, sub_add_sub_cancel]
      change (∫ ω, (P N ω - Q N ω) ^ 2 ∂environmentLaw (latticeTheta N)) ≤
        2 * ((∫ ω, (P N ω - R N ω) ^ 2 ∂environmentLaw (latticeTheta N)) +
          ∫ ω, (R N ω - Q' N ω) ^ 2 ∂environmentLaw (latticeTheta N))
      rw [hs, ← integral_add hI₂ hI₁, ← integral_const_mul]
      exact integral_mono hI ((hI₂.add hI₁).const_mul _) (fun ω ↦ by
        nlinarith [sq_nonneg ((P N ω - R N ω) - (R N ω - Q' N ω))])

/-- The corresponding delta-to-delta solution on the common white-noise space. -/
@[expose] noncomputable def WalkLimitInput.she (d : WalkLimitInput) : Lp ℝ 2 whiteNoiseLaw :=
  sheChaosKernel (walkModelKernelBound d.kind d.alpha (d.b.2 - d.a.2)) d.time_lt

theorem WalkLimitInput.she_full (d : WalkLimitInput) (h : d.kind = .full) :
    d.she = fullSHEKernel d.a.2 d.a.1 d.b.2 d.b.1 d.time_lt := by
  rcases d with ⟨kind, α, p, q, ⟨x, s⟩, ⟨y, t⟩, hab, hp, hq, ha', hb', hclosed⟩
  change kind = .full at h
  subst kind
  rfl

theorem WalkLimitInput.she_killed (d : WalkLimitInput) (h : d.kind = .killed)
    (ha : 0 ≤ d.a.1) (hb : 0 ≤ d.b.1) :
    d.she = dirichletSHEKernel d.a.2 d.b.2 ⟨d.a.1, ha⟩ ⟨d.b.1, hb⟩ d.time_lt := by
  rcases d with ⟨kind, α, p, q, ⟨x, s⟩, ⟨y, t⟩, hab, hp, hq, ha', hb', hclosed⟩
  change kind = .killed at h
  subst kind
  rfl

theorem WalkLimitInput.she_reflected (d : WalkLimitInput) (h : d.kind = .reflected)
    (ha : 0 ≤ d.a.1) (hb : 0 ≤ d.b.1) :
    d.she = robinSHEKernel d.alpha d.a.2 d.b.2 ⟨d.a.1, ha⟩ ⟨d.b.1, hb⟩ d.time_lt := by
  rcases d with ⟨kind, α, p, q, ⟨x, s⟩, ⟨y, t⟩, hab, hp, hq, ha', hb', hclosed⟩
  change kind = .reflected at h
  subst kind
  rfl

private theorem joint_partition_prefix_error {I : Type*} [Fintype I] (d : I → WalkLimitInput)
    {ε : ℝ} (hε : 0 < ε) :
    let P N (ω : Environment) := WithLp.toLp 2 (fun i ↦
      normalizedLogGammaPartition N (d i).kind (d i).alpha ((d i).p N) ((d i).q N) ω)
    let Q N (ω : Environment) := WithLp.toLp 2 (fun i ↦
      walkModelPrefix N (d i).kind (walkDiffusiveTilt (d i).alpha N) ((d i).p N) ((d i).q N) ω)
    ∀ᶠ N : ℕ in atTop, Integrable (fun ω ↦ ‖P N ω - Q N ω‖ ^ 2) (environmentLaw (latticeTheta N)) ∧
      (∫ ω, ‖P N ω - Q N ω‖ ^ 2 ∂environmentLaw (latticeTheta N)) ≤ ε ^ 2 := by
  intro P Q
  let δ := ε ^ 2 / (Fintype.card I + 1)
  have hδ : 0 < δ := by positivity
  have hM : ∀ᶠ N : ℕ in atTop, ∀ i : I,
      MemLp (fun ω ↦ (P N ω).ofLp i - (Q N ω).ofLp i) 2 (environmentLaw (latticeTheta N)) :=
    eventually_all.2 fun i ↦ (d i).prefix_replacement.1
  have hS : ∀ᶠ N : ℕ in atTop, ∀ i : I,
      (∫ ω, ((P N ω).ofLp i - (Q N ω).ofLp i) ^ 2 ∂environmentLaw (latticeTheta N)) ≤ δ :=
    eventually_all.2 fun i ↦ (d i).prefix_replacement.2.eventually_le_const hδ
  filter_upwards [hM, hS] with N hM hS
  have hp (ω : Environment) :
      ‖P N ω - Q N ω‖ ^ 2 = ∑ i, ((P N ω).ofLp i - (Q N ω).ofLp i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hp]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (hM i).integrable_sq), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ (hM i).integrable_sq)]
  calc
    _ ≤ ∑ _i : I, δ := Finset.sum_le_sum fun i _ ↦ hS i
    _ = (Fintype.card I : ℝ) * δ := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      calc
        _ ≤ ((Fintype.card I : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
        _ = _ := by unfold δ; field_simp

/-- **Theorem 2.1.** The rescaled full-space, Dirichlet and Robin log-gamma
partitions converge jointly along the stated moving endpoints. The entire
limiting vector is a function of a single space-time white noise. -/
theorem tendstoInDistribution_jointLogGammaPolymer {I : Type*} [Fintype I]
    (d : I → WalkLimitInput) :
    TendstoInDistribution
      (fun N : ℕ ↦ fun ω : Environment ↦ WithLp.toLp 2 (fun i ↦
        normalizedLogGammaPartition N (d i).kind (d i).alpha ((d i).p N) ((d i).q N) ω))
      atTop (fun ω ↦ WithLp.toLp 2 (fun i ↦ (d i).she ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let kind i := (d i).kind
  let m N i := walkDiffusiveTilt (d i).alpha N
  let p N i : Site := (d i).p N
  let q N i : Site := (d i).q N
  let K i := walkContinuumKernel (kind i) (d i).alpha
  let H i : GaussianKernelBound (K i) ((d i).b.2 - (d i).a.2) :=
    walkModelKernelBound (kind i) (d i).alpha ((d i).b.2 - (d i).a.2)
  let F N i r := walkOrderedWienerKernel N (kind i) (m N i) (p N i) (q N i) r
  let G i r := kernelChainTest (H i) (d i).time_lt r
  let S N i r := walkKernelTuples (kind i) (p N i) (q N i) r
  let Q N (ω : Environment) := WithLp.toLp 2 (fun i ↦ walkModelPrefix N (kind i) (m N i) (p N i) (q N i) ω)
  let Z (ω : NoiseTests → ℝ) := WithLp.toLp 2 (fun i ↦ (d i).she ω)
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  have hWin (i : I) := eventually_stepCount_diffusive (d i).time_lt
    ((continuous_snd.tendsto (d i).a).comp (d i).start_limit)
    ((continuous_snd.tendsto (d i).b).comp (d i).end_limit)
  have htime : ∀ᶠ N in atTop, ∀ i, time (p N i) ≤ time (q N i) :=
    eventually_all.2 fun i ↦ (hWin i).mono fun _ h ↦ h.1
  have hGamma (i : I) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ r : ℕ,
      ‖F N i r‖ ^ 2 ≤ B ^ (r + 1) / Gamma (((r : ℝ) + 1) / 2) := by
    let L := (d i).b.2 - (d i).a.2
    let A := (d i).alpha - 1 / 2
    have hL : 0 < L := sub_pos.mpr (d i).time_lt
    obtain ⟨B, hB, hbound⟩ := walkOrderedWienerKernel_sq_le_gamma A (t := L / 2) (T := L + 1)
      (by positivity) (by positivity)
    have hA : ∀ᶠ N : ℕ in atTop, 2 * |A| ≤ sqrt N :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    refine ⟨B, hB.le, ?_⟩
    filter_upwards [hWin i, hA, eventually_gt_atTop (0 : ℕ)] with N hW hNA hN r
    exact hbound N hN hNA (kind i) (p N i) (q N i) hW.1 hW.2.1 hW.2.2 r
  have hG (i : I) (r : ℕ) : Tendsto (fun N ↦ F N i r) atTop (𝓝 (G i r)) :=
    tendsto_walkOrderedWienerKernel _ _ (d i).time_lt (d i).start_limit (d i).end_limit
      (d i).start_domain (d i).end_domain (d i).lattice_domain (H i)
  have hS (N : ℕ) (i : I) (r : ℕ) (v : Fin r → Site) (hv : v ∈ S N i r) :
      StrictMono (fun j ↦ time (v j)) := (mem_walkKernelTuples.1 hv).2.1
  have hzero (i : I) (r : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ v, StrictMono (fun j ↦ time (v j)) →
      v ∉ S N i r → productNoiseCellCoefficient N (orderedKernelOnCells (F N i r)) v = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN v _ hv
    rw [productNoiseCellCoefficient_congr_ae
      (orderedKernelOnCells_walkOrderedWienerKernel hN (kind i) (m N i) (p N i) (q N i) r)]
    exact (productNoiseCellCoefficient_walkCellKernel hN (kind i) (m N i) (p N i) (q N i) v).trans
      (ite_eq_right hv)
  have hQ (N : ℕ) : AEMeasurable (Q N) (environmentLaw (latticeTheta N)) :=
    (e.measurable.comp (Measurable.of_eval fun i ↦ measurable_walkModelPrefix N (kind i) (m N i) (p N i) (q N i))).aemeasurable
  have hZ : AEMeasurable Z whiteNoiseLaw :=
    (e.measurable.comp (Measurable.of_eval fun i ↦ (Lp.stronglyMeasurable (d i).she).measurable)).aemeasurable
  have hconv : TendstoInDistribution Q atTop Z (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
    tendstoInDistribution_chaos_of_truncation F G S hG hS hzero hQ hZ
      (fun ε hε ↦ walkChaos_meanSquare_truncation kind m p q (fun i ↦ (d i).a) (fun i ↦ (d i).b)
        K (fun i ↦ (d i).time_lt) H htime hGamma hε)
  refine tendstoInDistribution_of_meanSquare_approximation ?_ hZ fun ε hε ↦ ?_
  · intro N
    exact (e.measurable.comp (Measurable.of_eval fun i ↦ measurable_normalizedLogGammaPartition
      N (kind i) (d i).alpha ((d i).p N) ((d i).q N))).aemeasurable
  · refine ⟨Q, Z, hconv, joint_partition_prefix_error d hε, ?_, ?_⟩
    · change Integrable (fun ω ↦ ‖Z ω - Z ω‖ ^ 2) whiteNoiseLaw
      simp
    · change (∫ ω, ‖Z ω - Z ω‖ ^ 2 ∂whiteNoiseLaw) ≤ ε ^ 2
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] using sq_nonneg ε

end HalfSpaceKPZ.Polymer
