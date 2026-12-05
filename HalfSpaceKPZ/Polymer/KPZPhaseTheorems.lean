module

public import HalfSpaceKPZ.Polymer.PolymerShiftApplications
public import HalfSpaceKPZ.Polymer.AvoidingPhaseFromCrossover
public import HalfSpaceKPZ.Polymer.PolymerHeightMixture
public import HalfSpaceKPZ.Polymer.PolymerPhaseLimits

/-! # The three boundary phases in the scaling of Theorem 1.4 -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The actual integrated wall laws at all positive physical durations and
at the attractive Robin parameters used in the touching estimates. -/
@[expose] def IntegratedRobinWallLaws (F : ContinuousSHEVersion fullSHEKernelBound univ) : Prop :=
  ∀ (b u : ℝ), 0 < b → 1 ≤ u → ∀ (hu : 0 < u)
    (W : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)),
    Measurable (Function.uncurry W.kernel) → ∀ y ≥ 0, IntegratedRobinWallLaw hu W F y

/-- The negative manuscript Robin parameter for the phase strength `c`. -/
@[expose] noncomputable def phaseRobinParameter (T β c : ℝ) : ℝ :=
  -(c*β/T^(1/3:ℝ))

/-- The exact interior endpoints in Theorem 1.4. -/
@[expose] noncomputable def phaseEndpoint {T β t : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t) :
    SHEEndpointDomain (Ici 0) :=
  let d := β*T^(2/3:ℝ)
  let hd := (mul_pos hβ (rpow_pos_of_pos hT (2/3:ℝ))).le
  ⟨((d,0),(d,T*t)), hd, hd, mul_pos hT ht⟩

/-- Apply the manuscript's centering and scaling to a positive mass. -/
@[expose] noncomputable def phaseNormalizedLog (T t m : ℝ) : ℝ :=
  (log m+T*t/24)/T^(1/3:ℝ)

/-- The actual rescaled Robin height at the diagonal endpoints. -/
@[expose] noncomputable def phaseRobinHeight {T β t c : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0))
    (ω : NoiseTests → ℝ) : ℝ :=
  phaseNormalizedLog T t (R.kernel (phaseEndpoint hT hβ ht) ω)

private noncomputable def phaseAvoidingHeight {T β t : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) (ω : NoiseTests → ℝ) : ℝ :=
  phaseNormalizedLog T t (D.kernel (phaseEndpoint hT hβ ht) ω)

private noncomputable def phaseTouchingHeight {T β t c : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0))
    (ω : NoiseTests → ℝ) : ℝ :=
  phaseNormalizedLog T t (R.kernel (phaseEndpoint hT hβ ht) ω-D.kernel (phaseEndpoint hT hβ ht) ω)

private theorem measurable_phaseNormalizedLog (T t : ℝ) : Measurable (phaseNormalizedLog T t) :=
  (Real.measurable_log.add_const _).div_const _

private theorem measurable_phaseRobinHeight {T β t c : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    Measurable (phaseRobinHeight hT hβ ht R) :=
  (measurable_phaseNormalizedLog _ _).comp (mR.comp (measurable_const.prodMk measurable_id))

private theorem measurable_phaseTouchingHeight {T β t c : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mR : Measurable (Function.uncurry R.kernel)) :
    Measurable (phaseTouchingHeight hT hβ ht D R) :=
  (measurable_phaseNormalizedLog _ _).comp
    ((mR.comp (measurable_const.prodMk measurable_id)).sub (mD.comp (measurable_const.prodMk measurable_id)))

private theorem phase_mixture {T β t c : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      0 ≤ phaseRobinHeight hT hβ ht R ω-max (phaseAvoidingHeight hT hβ ht D ω) (phaseTouchingHeight hT hβ ht D R ω) ∧
      phaseRobinHeight hT hβ ht R ω-max (phaseAvoidingHeight hT hβ ht D ω) (phaseTouchingHeight hT hβ ht D R ω) ≤
        log 2/T^(1/3:ℝ) := by
  have hd : 0 < β*T^(2/3:ℝ) := mul_pos hβ (rpow_pos_of_pos hT _)
  have h := ae_polymerHeightMixture (phaseRobinParameter T β c) D F R (_,0) (_,T*t) hd hd (mul_pos hT ht)
    (inv_nonneg.mpr (rpow_nonneg hT.le (1/3:ℝ))) (T*t/24)
  simpa only [phaseRobinHeight,phaseAvoidingHeight,phaseTouchingHeight,phaseNormalizedLog,phaseEndpoint,
    div_eq_inv_mul] using h

private theorem phase_touching_mono {T β t c q : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t) (hcq : c ≤ q)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (Rc : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0))
    (Rq : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β q)) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, phaseTouchingHeight hT hβ ht D Rc ω ≤ phaseTouchingHeight hT hβ ht D Rq ω := by
  have hd : 0 < β*T^(2/3:ℝ) := mul_pos hβ (rpow_pos_of_pos hT _)
  have hα : phaseRobinParameter T β q ≤ phaseRobinParameter T β c :=
    neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcq hβ.le) (rpow_nonneg hT.le _))
  have h := ae_touchingHeight_antitone hα D F Rq Rc (_,0) (_,T*t) hd hd (mul_pos hT ht)
    (inv_nonneg.mpr (rpow_nonneg hT.le (1/3:ℝ))) (T*t/24)
  simpa only [phaseTouchingHeight,phaseNormalizedLog,phaseEndpoint,div_eq_inv_mul] using h

private theorem tendsto_phase_error (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) :
    Tendsto (fun N ↦ log 2/(T N)^(1/3:ℝ)) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT).const_div_atTop _

private theorem tendsto_avoiding_phase
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (T β t : ℕ → ℝ) {t₀ : ℝ}
    (hT₀ : ∀ N, 0 < T N) (hβ₀ : ∀ N, 0 < β N) (htPos : ∀ N, 0 < t N) (ht₀ : 0 < t₀)
    (hT : Tendsto T atTop atTop) (hβ : Tendsto β atTop atTop) (ht : Tendsto t atTop (𝓝 t₀)) :
    TendstoInDistribution (fun N ↦ phaseAvoidingHeight (hT₀ N) (hβ₀ N) (htPos N) D)
      atTop (fun z : ℝ ↦ z*(t₀/2)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure :=
  tendstoInDistribution_avoiding_of_crossoverLaw D F mD mF hLaw T β t hT₀ hβ₀ htPos ht₀ hT hβ ht

private theorem tendsto_touching_phase
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (hIntegrated : IntegratedRobinWallLaws F)
    (T β t : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (ht₀ : ∀ N, 0 < t N) (ht : ∀ᶠ N in atTop, 3 ≤ c*t N)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : ∀ α, Measurable (Function.uncurry (R α).kernel)) :
    TendstoInDistribution
      (fun N ω ↦ (phaseTouchingHeight (hT₀ N) (hβ₀ N) (ht₀ N) D
          (R (phaseRobinParameter (T N) (β N) c)) ω-c/2*(c*t N-4)*(β N)^2)/sqrt ((c*t N-2)*β N))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  have hDuration : ∀ᶠ N in atTop, 1 ≤ T N*t N := by
    filter_upwards [ht,hT.eventually_ge_atTop (c/3)] with N hPhase hScale
    have htL : 3/c ≤ t N := (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hPhase)
    have h := mul_le_mul hScale htL (div_nonneg (by norm_num) hc.le) (hT₀ N).le
    have he : c/3*(3/c) = 1 := by field_simp [hc.ne']
    exact he ▸ h
  have hWall : ∀ᶠ N in atTop, ∀ y ≥ 0,
      IntegratedRobinWallLaw (mul_pos (hT₀ N) (ht₀ N)) (R (phaseRobinParameter (T N) (β N) c)) F y := by
    filter_upwards [hDuration] with N hN
    exact hIntegrated (c*β N/(T N)^(1/3:ℝ)) (T N*t N)
      (div_pos (mul_pos hc (hβ₀ N)) (rpow_pos_of_pos (hT₀ N) _)) hN
      (mul_pos (hT₀ N) (ht₀ N)) (R (phaseRobinParameter (T N) (β N) c)) (mR _)
  have h := tendstoInDistribution_touching_of_wallLaw_and_crossoverLaw
    T β t hc hT₀ hT hβ₀ hβ ht₀ ht D mD F mF hLaw (fun N ↦ R (phaseRobinParameter (T N) (β N) c))
    (fun N ↦ mR (phaseRobinParameter (T N) (β N) c)) hWall
  have hd N : (((β N*((T N)^(1/3:ℝ))^2).toNNReal : ℝ≥0) : ℝ) = β N*(T N)^(2/3:ℝ) := by
    rw [Real.coe_toNNReal _ (mul_nonneg (hβ₀ N).le (sq_nonneg _)),(touchingPhase_parameter_formulas (hT₀ N) c (β N)).2]
  refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  let d : ℝ≥0 := (β N*((T N)^(1/3:ℝ))^2).toNNReal
  have he : (⟨(((d : ℝ),0),((d : ℝ),T N*t N)),d.property,d.property,
      mul_pos (hT₀ N) (ht₀ N)⟩ : SHEEndpointDomain (Ici 0)) =
      phaseEndpoint (hT₀ N) (hβ₀ N) (ht₀ N) := by
    apply Subtype.ext
    simp only [phaseEndpoint,d,hd]
  dsimp only [d] at he
  dsimp only
  simp only [phaseTouchingHeight,phaseNormalizedLog,he]

section Sequential

variable (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
  (F : ContinuousSHEVersion fullSHEKernelBound univ)
  (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
  (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
  (mR : ∀ α, Measurable (Function.uncurry (R α).kernel))
  (hLaw : FullSHEAiryCrossoverLaw F) (hIntegrated : IntegratedRobinWallLaws F)
  (T β : ℕ → ℝ) (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
  (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)

include D F mD mF mR hLaw hIntegrated hT hβ

/-- Theorem 1.4(a) along any diverging sequence of physical times. -/
theorem theorem1_4a_sequence {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hsub : t < 4/c) :
    TendstoInDistribution
      (fun N ↦ phaseRobinHeight (hT₀ N) (hβ₀ N) ht (R (phaseRobinParameter (T N) (β N) c)))
      atTop (fun z : ℝ ↦ z*(t/2)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  apply tendstoInDistribution_polymer_subcritical (B := fun q N ↦
    phaseTouchingHeight (hT₀ N) (hβ₀ N) ht D (R (phaseRobinParameter (T N) (β N) q)))
    hc ht hsub hβ₀ hβ (tendsto_phase_error T hT)
  · exact fun N ↦ (measurable_phaseRobinHeight (hT₀ N) (hβ₀ N) ht (R _) (mR _)).aemeasurable
  · exact tendsto_avoiding_phase D F mD mF hLaw T β (fun _ ↦ t) hT₀ hβ₀ (fun _ ↦ ht) ht hT hβ tendsto_const_nhds
  · intro q hq hqt
    exact tendsto_touching_phase D F mD mF hLaw hIntegrated T β (fun _ ↦ t) hq hT₀ hT hβ₀ hβ
      (fun _ ↦ ht) (Eventually.of_forall fun _ ↦ hqt) R mR
  · intro q hq
    exact Eventually.of_forall fun N ↦ phase_touching_mono (hT₀ N) (hβ₀ N) ht hq D F (R _) (R _)
  · exact Eventually.of_forall fun N ↦ phase_mixture (hT₀ N) (hβ₀ N) ht D F (R _)

/-- Theorem 1.4(b) along any diverging sequence of physical times. -/
theorem theorem1_4b_sequence {c t : ℝ} (hc : 0 < c) (hsuper : 4/c < t) :
    let ht : 0 < t := (div_pos (by norm_num) hc).trans hsuper
    let X (N : ℕ) := phaseRobinHeight (hT₀ N) (hβ₀ N) ht (R (phaseRobinParameter (T N) (β N) c))
    TendstoInDistribution (fun N ω ↦ (X N ω-c/2*(c*t-4)*(β N)^2)/sqrt ((c*t-2)*β N))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) ∧
    ∀ M : ℝ, Tendsto (fun N ↦ whiteNoiseLaw {ω | X N ω ≤ M}) atTop (𝓝 0) := by
  intro ht X
  have hct : 3 ≤ c*t := by linarith [(div_lt_iff₀ hc).mp hsuper]
  apply polymer_supercritical_limit (ν := gueTracyWidomMeasure) hc hsuper hβ₀ hβ (tendsto_phase_error T hT)
  · exact fun N ↦ (measurable_phaseRobinHeight (hT₀ N) (hβ₀ N) ht (R _) (mR _)).aemeasurable
  · exact tendsto_avoiding_phase D F mD mF hLaw T β (fun _ ↦ t) hT₀ hβ₀ (fun _ ↦ ht) ht hT hβ tendsto_const_nhds
  · exact tendsto_touching_phase D F mD mF hLaw hIntegrated T β (fun _ ↦ t) hc hT₀ hT hβ₀ hβ
      (fun _ ↦ ht) (Eventually.of_forall fun _ ↦ hct) R mR
  · exact Eventually.of_forall fun N ↦ phase_mixture (hT₀ N) (hβ₀ N) ht D F (R _)

/-- Theorem 1.4(c) along any diverging sequence of physical times, with
the moving macroscopic duration in the normalization. -/
theorem theorem1_4c_sequence (t : ℕ → ℝ) {c κ : ℝ} (hc : 0 < c) (ht₀ : ∀ N, 0 < t N)
    (hκ : Tendsto (fun N ↦ (β N)^(3/2:ℝ)*(t N-4/c)) atTop (𝓝 κ)) :
    TendstoInDistribution
      (fun N ω ↦ phaseRobinHeight (hT₀ N) (hβ₀ N) (ht₀ N) (R (phaseRobinParameter (T N) (β N) c)) ω/sqrt (2*β N))
      atTop (fun g : ℝ ↦ max g 0) (fun _ ↦ whiteNoiseLaw) (gaussianReal (c^2*κ/(2*sqrt 2)) 1) := by
  obtain ⟨ht,hcrit,_,_⟩ := criticalTouchingScales β t hc hβ₀ hβ hκ
  apply tendstoInDistribution_polymer_critical (ν := gueTracyWidomMeasure) (B := fun N ↦
    phaseTouchingHeight (hT₀ N) (hβ₀ N) (ht₀ N) D (R (phaseRobinParameter (T N) (β N) c))) hc hβ₀ hβ hκ (tendsto_phase_error T hT)
  · exact fun N ↦ (measurable_phaseRobinHeight (hT₀ N) (hβ₀ N) (ht₀ N) (R _) (mR _)).aemeasurable
  · exact fun N ↦ (measurable_phaseTouchingHeight (hT₀ N) (hβ₀ N) (ht₀ N) D (R _) mD (mR _)).aemeasurable
  · exact tendsto_avoiding_phase D F mD mF hLaw T β t hT₀ hβ₀ ht₀ (div_pos (by norm_num) hc) hT hβ ht
  · exact tendsto_touching_phase D F mD mF hLaw hIntegrated T β t hc hT₀ hT hβ₀ hβ ht₀ hcrit R mR
  · exact Eventually.of_forall fun N ↦ phase_mixture (hT₀ N) (hβ₀ N) (ht₀ N) D F (R _)

end Sequential

/-- Increasing positive real physical time along its native order. -/
theorem tendsto_positivePhysicalTime_atTop :
    Tendsto (fun T : Ioi (0 : ℝ) ↦ (T : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun x ↦ ?_
  let y : Ioi (0 : ℝ) := ⟨max x 1,zero_lt_one.trans_le (le_max_right _ _)⟩
  exact (eventually_ge_atTop y).mono fun T h ↦ (le_max_left x 1).trans h

/-- A positive extension of a possibly nonpositive early duration. -/
@[expose] noncomputable def positivePhaseDuration (t : ℝ) : ℝ := if 0 < t then t else 1

theorem positivePhaseDuration_pos (t : ℝ) : 0 < positivePhaseDuration t := by
  unfold positivePhaseDuration
  split_ifs <;> positivity

section RealTime

variable (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
  (F : ContinuousSHEVersion fullSHEKernelBound univ)
  (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
  (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
  (mR : ∀ α, Measurable (Function.uncurry (R α).kernel))
  (hLaw : FullSHEAiryCrossoverLaw F) (hIntegrated : IntegratedRobinWallLaws F)
  (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)

include D F mD mF mR hLaw hIntegrated hβ

/-- The subcritical assertion in Theorem 1.4(a), over positive real
physical times with any diverging positive spatial parameter. -/
theorem theorem1_4a_of_wallLaw_and_crossoverLaw {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hsub : t < 4/c) :
    TendstoInDistribution
      (fun T : Ioi (0 : ℝ) ↦ phaseRobinHeight T.property (hβ₀ T) ht (R (phaseRobinParameter T (β T) c)))
      atTop (fun z : ℝ ↦ z*(t/2)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  apply tendstoInDistribution_of_sequences
    (fun T ↦ (measurable_phaseRobinHeight T.property (hβ₀ T) ht (R _) (mR _)).aemeasurable)
    (by fun_prop)
  intro s hs
  exact theorem1_4a_sequence D F R mD mF mR hLaw hIntegrated
    (fun N ↦ (s N : ℝ)) (β ∘ s) (fun N ↦ (s N).property) (tendsto_positivePhysicalTime_atTop.comp hs)
    (fun N ↦ hβ₀ (s N)) (hβ.comp hs) hc ht hsub

/-- The Gaussian limit and divergence in Theorem 1.4(b), over positive
real physical times. -/
theorem theorem1_4b_of_wallLaw_and_crossoverLaw {c t : ℝ} (hc : 0 < c) (hsuper : 4/c < t) :
    let ht : 0 < t := (div_pos (by norm_num) hc).trans hsuper
    let X (T : Ioi (0 : ℝ)) := phaseRobinHeight T.property (hβ₀ T) ht (R (phaseRobinParameter T (β T) c))
    TendstoInDistribution (fun T ω ↦ (X T ω-c/2*(c*t-4)*(β T)^2)/sqrt ((c*t-2)*β T))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) ∧
    ∀ M : ℝ, Tendsto (fun T ↦ whiteNoiseLaw {ω | X T ω ≤ M}) atTop (𝓝 0) := by
  intro ht X
  have hSeq (s : ℕ → Ioi (0 : ℝ)) (hs : Tendsto s atTop atTop) :=
    theorem1_4b_sequence D F R mD mF mR hLaw hIntegrated
      (fun N ↦ (s N : ℝ)) (β ∘ s) (fun N ↦ (s N).property) (tendsto_positivePhysicalTime_atTop.comp hs)
      (fun N ↦ hβ₀ (s N)) (hβ.comp hs) hc hsuper
  refine ⟨?_,fun M ↦ Filter.tendsto_of_seq_tendsto fun s hs ↦ (hSeq s hs).2 M⟩
  refine tendstoInDistribution_of_sequences (fun T ↦ ?_) aemeasurable_id (fun s hs ↦ (hSeq s hs).1)
  exact (((measurable_phaseRobinHeight T.property (hβ₀ T) ht (R _) (mR _)).sub_const _).div_const _).aemeasurable

omit D F mD mF mR hLaw hIntegrated in
include hβ₀ in
private theorem eventually_critical_duration_pos (t : Ioi (0 : ℝ) → ℝ) {c κ : ℝ} (hc : 0 < c)
    (hκ : Tendsto (fun T ↦ (β T)^(3/2:ℝ)*(t T-4/c)) atTop (𝓝 κ)) : ∀ᶠ T in atTop, 0 < t T := by
  have hb := (tendsto_rpow_atTop (by norm_num : 0 < (3/2:ℝ))).comp hβ
  have hc' : 0 < 4/c := div_pos (by norm_num) hc
  have h := hκ.mul (hb.const_div_atTop (1:ℝ))
  have hx : Tendsto (fun T ↦ t T-4/c) atTop (𝓝 0) := by
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with T
    change (β T)^(3/2:ℝ)*(t T-4/c)*(1/(β T)^(3/2:ℝ)) = t T-4/c
    field_simp [(rpow_pos_of_pos (hβ₀ T) (3/2:ℝ)).ne']
  have ht : Tendsto t atTop (𝓝 (4/c)) := by simpa only [sub_add_cancel,zero_add] using hx.add_const (4/c)
  exact ht.eventually_const_lt hc'

/-- The critical limit in Theorem 1.4(c) and eventual positivity of the
moving duration. The height uses the manuscript duration at every
sufficiently large physical time. -/
theorem theorem1_4c_of_wallLaw_and_crossoverLaw (t : Ioi (0 : ℝ) → ℝ) {c κ : ℝ} (hc : 0 < c)
    (hκ : Tendsto (fun T ↦ (β T)^(3/2:ℝ)*(t T-4/c)) atTop (𝓝 κ)) :
    (∀ᶠ T in atTop, 0 < t T) ∧
    TendstoInDistribution
      (fun T ω ↦ phaseRobinHeight T.property (hβ₀ T) (positivePhaseDuration_pos (t T))
          (R (phaseRobinParameter T (β T) c)) ω/sqrt (2*β T))
      atTop (fun g : ℝ ↦ max g 0) (fun _ ↦ whiteNoiseLaw) (gaussianReal (c^2*κ/(2*sqrt 2)) 1) := by
  have ht := eventually_critical_duration_pos β hβ₀ hβ t hc hκ
  have hκ' : Tendsto (fun T ↦ (β T)^(3/2:ℝ)*(positivePhaseDuration (t T)-4/c)) atTop (𝓝 κ) :=
    hκ.congr' (ht.mono fun T hT ↦ by simp only [positivePhaseDuration,ite_eq_left hT])
  refine ⟨ht,?_⟩
  refine tendstoInDistribution_of_sequences (fun T ↦ ?_) (by fun_prop) (fun s hs ↦ ?_)
  · exact ((measurable_phaseRobinHeight T.property (hβ₀ T) (positivePhaseDuration_pos (t T))
      (R _) (mR _)).div_const _).aemeasurable
  · exact theorem1_4c_sequence D F R mD mF mR hLaw hIntegrated
      (fun N ↦ (s N : ℝ)) (β ∘ s) (fun N ↦ (s N).property) (tendsto_positivePhysicalTime_atTop.comp hs)
      (fun N ↦ hβ₀ (s N)) (hβ.comp hs) (fun N ↦ positivePhaseDuration (t (s N))) hc
      (fun N ↦ positivePhaseDuration_pos (t (s N))) (hκ'.comp hs)

end RealTime

end HalfSpaceKPZ.Polymer
