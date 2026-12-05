module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetTightness
public import HalfSpaceKPZ.Polymer.AiryTopLineNormalization
import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import HalfSpaceKPZ.Polymer.LandscapeUnitSheetOnePoint
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Atomic terminal tests for the full-space narrow-wedge profile -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The largest of a nonempty finite family of real numbers. -/
@[expose] def finiteTerminalMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

/-- The positive-temperature version of the finite terminal maximum. -/
@[expose] def finiteTerminalLogPartition {ι : Type*} [Fintype ι] (β : ℝ) (v : ι → ℝ) : ℝ :=
  log (∑ i, exp (β*v i))/β

/-- The finite log partition function differs from its zero-temperature
version by at most the logarithm of the number of atoms divided by the inverse
temperature. -/
theorem finiteTerminalMaximum_le_logPartition_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 < β) (v : ι → ℝ) :
    finiteTerminalMaximum v ≤ finiteTerminalLogPartition β v ∧
      finiteTerminalLogPartition β v ≤ finiteTerminalMaximum v+log (Fintype.card ι)/β := by
  let M := finiteTerminalMaximum v
  have hSup (i : ι) : v i ≤ M := Finset.le_sup' v (mem_univ i)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hM : M = v j := hj
  have hlo : exp (β*M) ≤ ∑ i, exp (β*v i) := by
    rw [hM]
    exact single_le_sum (fun i _ ↦ (exp_pos (β*v i)).le) (mem_univ j)
  have hSum : 0 < ∑ i, exp (β*v i) := (exp_pos _).trans_le hlo
  have hhi : (∑ i, exp (β*v i)) ≤ (Fintype.card ι:ℝ)*exp (β*M) := by
    calc
      _ ≤ ∑ _i : ι, exp (β*M) := sum_le_sum fun i _ ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hSup i) hβ.le)
      _ = _ := by simp
  have hCard : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (le_div_iff₀ hβ).mpr
    rw [mul_comm]
    simpa only [log_exp] using Real.log_le_log (exp_pos (β*M)) hlo
  · apply (div_le_iff₀ hβ).mpr
    have h := Real.log_le_log hSum hhi
    rw [log_mul hCard.ne' (exp_pos _).ne',log_exp] at h
    have hE : (M+log (Fintype.card ι)/β)*β = log (Fintype.card ι)+β*M := by
      field_simp [hβ.ne']
      ring
    exact h.trans_eq hE.symm

theorem continuous_finiteTerminalMaximum {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (finiteTerminalMaximum (ι := ι)) := by
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ ↦ continuous_apply i)

/-- A narrow-wedge endpoint at time one in landscape coordinates. -/
@[expose] def narrowWedgeLandscapeEndpoint (y : ℝ) : SHEEndpointDomain univ :=
  ⟨((0,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩

/-- The centered actual SHE terminal observation with masses
exp(−β bᵢ) at the specified landscape-scaled spatial points. -/
@[expose] def fullSHEAtomicTerminalReward {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (y b : ι → ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  let β := landscapeSHEInverseTemperature T
  (log (∑ i, exp (-β*b i)*Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint (y i))) ω)
    +T/24)/β

/-- The actual SHE atomic reward is the finite log partition function of the
scaled narrow-wedge profile. This identifies the exponential atom weights and
the common centering without a spatial integration Jacobian. -/
theorem fullSHEAtomicTerminalReward_eq_logPartition {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T) (y b : ι → ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw, fullSHEAtomicTerminalReward Z hT y b ω =
      finiteTerminalLogPartition (landscapeSHEInverseTemperature T)
        (fun i ↦ landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (y i)) ω-b i) := by
  filter_upwards [Z.ae_pos_full] with ω hω
  let β := landscapeSHEInverseTemperature T
  let K (i : ι) := Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint (y i))) ω
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hHeight (i : ι) :
      landscapeSHEHeight Z hT (narrowWedgeLandscapeEndpoint (y i)) ω = (log (K i)+T/24)/β := by
    simp [landscapeSHEHeight,narrowWedgeLandscapeEndpoint,K,β]
  have hTerm (i : ι) : exp (β*((log (K i)+T/24)/β-b i)) = exp (T/24)*(exp (-β*b i)*K i) := by
    have hE : β*((log (K i)+T/24)/β-b i) = T/24+(-β*b i+log (K i)) := by
      field_simp [hβ.ne']
      ring
    rw [hE,exp_add,exp_add,exp_log (hω _)]
  have hPos : 0 < ∑ i, exp (-β*b i)*K i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (exp_pos _) (hω _)) Finset.univ_nonempty
  simp_rw [fullSHEAtomicTerminalReward,finiteTerminalLogPartition,hHeight]
  change (log (∑ i, exp (-β*b i)*K i)+T/24)/β =
    log (∑ i, exp (β*((log (K i)+T/24)/β-b i)))/β
  simp_rw [hTerm]
  rw [← Finset.mul_sum,log_mul (exp_pos _).ne' hPos.ne',log_exp,add_comm (T/24)]

theorem measurable_fullSHEAtomicTerminalReward {ι : Type*} [Fintype ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {T : ℝ} (hT : 0 < T) (y b : ι → ℝ) : Measurable (fullSHEAtomicTerminalReward Z hT y b) := by
  unfold fullSHEAtomicTerminalReward
  let β := landscapeSHEInverseTemperature T
  have h (i : ι) : Measurable (fun ω ↦ exp (-β*b i)*
      Z.kernel (bulkRescaledEndpoints hT 0 (narrowWedgeLandscapeEndpoint (y i))) ω) :=
    (mZ.comp (measurable_const.prodMk measurable_id)).const_mul _
  exact (((Finset.measurable_sum _ fun i _ ↦ h i).log).add_const _).div_const _

/-- The finite terminal test compared with a compact-open profile limit. Its
only error is deterministic once the continuous profile represents the SHE. -/
theorem tendstoInDistribution_fullSHEAtomicTerminalReward_of_profile
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    {X : ℕ → (NoiseTests → ℝ) → C(ℝ,ℝ)}
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
      landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω)
    {ν : Measure C(ℝ,ℝ)} [IsProbabilityMeasure ν]
    (hWeak : TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) ν)
    (y b : ι → ℝ) :
    TendstoInDistribution (fun n ↦ fullSHEAtomicTerminalReward Z (hT n) y b) atTop
      (fun f : C(ℝ,ℝ) ↦ finiteTerminalMaximum (fun i ↦ f (y i)-b i))
      (fun _ ↦ whiteNoiseLaw) ν := by
  let G (f : C(ℝ,ℝ)) := finiteTerminalMaximum (fun i ↦ f (y i)-b i)
  have hG : Continuous G := continuous_finiteTerminalMaximum.comp
    (continuous_pi fun i ↦ (continuous_eval_const (y i)).sub continuous_const)
  have hLim := hWeak.continuous_comp hG
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ G
    (show TendstoInDistribution (fun n ↦ G ∘ X n) atTop G (fun _ ↦ whiteNoiseLaw) ν from hLim) _
    (fun n ↦ (measurable_fullSHEAtomicTerminalReward Z mZ (hT n) y b).aemeasurable)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hTem := tendsto_landscapeSHEInverseTemperature.comp hScale
  have hErr : Tendsto (fun n ↦ log (Fintype.card ι)/landscapeSHEInverseTemperature (T n)) atTop (𝓝 0) :=
    hTem.const_div_atTop _
  apply tendsto_const_nhds.congr'
  filter_upwards [hErr.eventually_lt_const hε] with n hn
  let D (ω : NoiseTests → ℝ) := dist
    (fullSHEAtomicTerminalReward Z (hT n) y b ω-G (X n ω)) 0
  change 0 = whiteNoiseLaw {ω | ε ≤ D ω}
  symm
  rw [show {ω | ε ≤ D ω} = {ω | ¬D ω < ε} by simp only [not_lt],← ae_iff]
  filter_upwards [hX n,fullSHEAtomicTerminalReward_eq_logPartition Z (hT n) y b] with ω hw hLog
  have hF : (fun i ↦ X n ω (y i)-b i) =
      (fun i ↦ landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint (y i)) ω-b i) :=
    funext fun i ↦ congrArg (fun a ↦ a-b i) (hw (y i))
  have h := finiteTerminalMaximum_le_logPartition_le (landscapeSHEInverseTemperature_pos (hT n))
    (fun i ↦ X n ω (y i)-b i)
  simp only [D,Real.dist_eq,sub_zero]
  rw [hLog,← hF,show G (X n ω) = finiteTerminalMaximum (fun i ↦ X n ω (y i)-b i) from rfl,
    abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact (sub_le_iff_le_add'.mpr h.2).trans_lt hn

/-- A finite family is in a lower orthant exactly when its shifted maximum is
nonpositive. -/
theorem finiteTerminalMaximum_sub_le_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (v b : ι → ℝ) : finiteTerminalMaximum (fun i ↦ v i-b i) ≤ 0 ↔ ∀ i, v i ≤ b i := by
  unfold finiteTerminalMaximum
  simp [Finset.sup'_le_iff]

/-- Every parabolic Airy top-line evaluation has the correctly shifted
Tracy–Widom distribution. -/
theorem parabolicAiryTopLineProcessLaw_map_eval (y : ℝ) :
    parabolicAiryTopLineProcessLaw.map (fun f : ℝ → ℝ ↦ f y) =
      gueTracyWidomMeasure.map (fun v : ℝ ↦ v-y^2) := by
  let F (f : ℝ → ℝ) := f y
  let G (v : ℝ) := v-y^2
  have mF : Measurable F := measurable_pi_apply y
  have mG : Measurable G := measurable_id.sub_const _
  have : IsProbabilityMeasure (parabolicAiryTopLineProcessLaw.map F) :=
    (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (gueTracyWidomMeasure.map G) :=
    (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).mpr inferInstance
  change parabolicAiryTopLineProcessLaw.map F = gueTracyWidomMeasure.map G
  apply Measure.eq_of_cdf
  apply StieltjesFunction.ext
  intro a
  rw [cdf_eq_real,cdf_eq_real,Measure.real,Measure.real,
    Measure.map_apply mF measurableSet_Iic,Measure.map_apply mG measurableSet_Iic]
  have he₁ : F ⁻¹' Iic a = (fun f : ℝ → ℝ ↦ f ∘ (fun _ : Fin 1 ↦ y)) ⁻¹' Iic (fun _ ↦ a) := by
    ext f
    simp [F,Pi.le_def]
  have he₂ : G ⁻¹' Iic a = Iic (a+y^2) := by ext x; simp [G]
  rw [he₁,he₂,← Measure.real,← Measure.real,← cdf_eq_real]
  rw [parabolicAiryTopLineProcessLaw_real_eval_Iic _ _ (fun _ _ _ ↦ Subsingleton.elim _ _),
    extendedAiryGapFunction_one_eq_cdf]

/-- With a single terminal atom, the required test limit follows from
the one-point crossover identity and the exact spatial shear. -/
theorem tendstoInDistribution_fullSHEAtomicTerminalReward_singleton
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop) (y b : ℝ) :
    TendstoInDistribution
      (fun n ↦ fullSHEAtomicTerminalReward Z (hT n) (fun _ : Fin 1 ↦ y) (fun _ ↦ b))
      atTop (fun f : ℝ → ℝ ↦ f y-b) (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw := by
  let H (n : ℕ) := landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y)
  have hLimit : TendstoInDistribution H atTop (fun v : ℝ ↦ v-y^2)
      (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
    simpa only [H,narrowWedgeLandscapeEndpoint,sub_zero] using
      tendstoInDistribution_landscapeUnitSheet_onePoint_of_crossoverLaw Z mZ hLaw T hT hScale 0 y
  let A (n : ℕ) := fullSHEAtomicTerminalReward Z (hT n) (fun _ : Fin 1 ↦ y) (fun _ ↦ b)
  have hEq (n : ℕ) : (fun ω ↦ H n ω-b) =ᵐ[whiteNoiseLaw] A n := by
    filter_upwards [fullSHEAtomicTerminalReward_eq_logPartition Z (hT n) (fun _ : Fin 1 ↦ y)
      (fun _ ↦ b)] with ω hω
    rw [show A n ω = _ from hω]
    dsimp only [finiteTerminalLogPartition]
    rw [Fin.sum_univ_one,Real.log_exp]
    exact (mul_div_cancel_left₀ _ (landscapeSHEInverseTemperature_pos (hT n)).ne').symm
  have hA : TendstoInDistribution A atTop (fun v : ℝ ↦ v-y^2-b)
      (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure :=
    (hLimit.continuous_comp ((continuous_id : Continuous (fun v : ℝ ↦ v)).sub continuous_const)).congr hEq EventuallyEq.rfl
  let F (f : ℝ → ℝ) := f y-b
  have mF : Measurable F := (measurable_pi_apply y).sub_const _
  have hMap : parabolicAiryTopLineProcessLaw.map F = gueTracyWidomMeasure.map (fun v : ℝ ↦ v-y^2-b) := by
    have mShift : Measurable (fun a : ℝ ↦ a-b) := measurable_id.sub_const b
    change parabolicAiryTopLineProcessLaw.map ((fun a : ℝ ↦ a-b) ∘ (fun f : ℝ → ℝ ↦ f y)) = _
    rw [← Measure.map_map mShift (measurable_pi_apply y),parabolicAiryTopLineProcessLaw_map_eval]
    have mParabola : Measurable (fun v : ℝ ↦ v-y^2) := measurable_id.sub_const _
    rw [Measure.map_map mShift mParabola]
    rfl
  refine ⟨hA.forall_aemeasurable,mF.aemeasurable,?_⟩
  convert hA.tendsto using 2
  apply ProbabilityMeasure.toMeasure_injective
  exact hMap

/-- The unresolved probabilistic inputs are scalar centered log-partition
limits with finitely many deterministic exponential terminal weights. -/
@[expose] def FullSHENarrowWedgeAtomicLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) : Prop :=
  ∀ (s : Finset ℝ) [Nonempty (↑s : Type)] (b : s → ℝ),
    TendstoInDistribution (fun n ↦ fullSHEAtomicTerminalReward Z (hT n) (fun i : s ↦ (i:ℝ)) b) atTop
      (fun f : ℝ → ℝ ↦ finiteTerminalMaximum (fun i : s ↦ f i-b i))
      (fun _ ↦ whiteNoiseLaw) parabolicAiryTopLineProcessLaw

/-- The atomic tests determine all finite-dimensional lower orthants of a
weak cluster law of the actual narrow-wedge profile. -/
theorem map_narrowWedgeProfile_eq_parabolicAiryTopLine_of_atomicLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    {X : ℕ → (NoiseTests → ℝ) → C(ℝ,ℝ)}
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
      landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω)
    {ν : Measure C(ℝ,ℝ)} [IsProbabilityMeasure ν]
    (hWeak : TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) ν)
    (hAtomic : FullSHENarrowWedgeAtomicLimit Z T hT) :
    ν.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = parabolicAiryTopLineProcessLaw := by
  let e (f : C(ℝ,ℝ)) : ℝ → ℝ := f
  let P (s : Finset ℝ) := (ν.map e).map s.restrict
  have me : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  have (s : Finset ℝ) : IsFiniteMeasure (P s) := Measure.isFiniteMeasure_map _ _
  have hν : IsProjectiveLimit (ν.map e) P := fun _ ↦ rfl
  have hA : IsProjectiveLimit parabolicAiryTopLineProcessLaw P := by
    intro s
    apply measure_realPi_eq_of_real_Iic
    intro b
    by_cases hs : s.Nonempty
    · have : Nonempty (↑s : Type) := hs.to_subtype
      let G (f : ℝ → ℝ) := finiteTerminalMaximum (fun i : s ↦ f i-b i)
      have mProj (i : s) : Measurable (fun f : ℝ → ℝ ↦ f i-b i) :=
        (show Measurable (fun f : ℝ → ℝ ↦ f i) from measurable_pi_apply (i:ℝ)).sub_const (b i)
      have mG : Measurable G := continuous_finiteTerminalMaximum.measurable.comp
        (Measurable.of_eval mProj)
      have hL := tendstoInDistribution_fullSHEAtomicTerminalReward_of_profile
        Z mZ T hT hScale hX hWeak (fun i : s ↦ (i:ℝ)) b
      have hR := hAtomic s b
      have hEq : ν.map (G ∘ e) = parabolicAiryTopLineProcessLaw.map G :=
        tendstoInDistribution_unique _ hL hR
      have hShape : G ⁻¹' Iic 0 = s.restrict ⁻¹' Iic b := by
        ext f
        exact finiteTerminalMaximum_sub_le_zero_iff (s.restrict f) b
      rw [← Measure.map_map mG me] at hEq
      have hMass := congrArg (fun μ : Measure ℝ ↦ μ (Iic 0)) hEq
      rw [Measure.map_apply mG measurableSet_Iic,Measure.map_apply mG measurableSet_Iic,hShape] at hMass
      change (parabolicAiryTopLineProcessLaw.map s.restrict).real (Iic b) = (P s).real (Iic b)
      have mRestr : Measurable (s.restrict : (ℝ → ℝ) → s → ℝ) := s.measurable_restrict
      rw [Measure.real,Measure.real,Measure.map_apply mRestr (measurableSet_realPi_Iic b)]
      unfold P
      rw [Measure.map_apply mRestr (measurableSet_realPi_Iic b),hMass]
    · have he : Iic b = Set.univ := by
        ext x
        simp only [Set.mem_Iic,Set.mem_univ,iff_true,Pi.le_def]
        exact fun i ↦ (hs ⟨i,i.property⟩).elim
      rw [he]
      have hProb : IsProbabilityMeasure (ν.map e) :=
        (Measure.isProbabilityMeasure_map_iff me.aemeasurable).mpr inferInstance
      have hP : IsProbabilityMeasure (P s) :=
        (Measure.isProbabilityMeasure_map_iff s.measurable_restrict.aemeasurable).mpr hProb
      have hQ : IsProbabilityMeasure (parabolicAiryTopLineProcessLaw.map s.restrict) :=
        (Measure.isProbabilityMeasure_map_iff s.measurable_restrict.aemeasurable).mpr inferInstance
      simp
  exact hν.unique hA

/-- Given the scalar atomic test limits, the actual narrow-wedge profile
converges in the topology of local uniform convergence to a continuous
realization of the exact parabolic Airy top-line law. -/
theorem exists_tendstoInDistribution_narrowWedgeProfile_of_atomicLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (hAtomic : FullSHENarrowWedgeAtomicLimit Z T hT) :
    ∃ X : ℕ → (NoiseTests → ℝ) → C(ℝ,ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
        landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω) ∧
      ∃ ν : ProbabilityMeasure C(ℝ,ℝ),
        (ν : Measure C(ℝ,ℝ)).map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = parabolicAiryTopLineProcessLaw ∧
        TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) (ν : Measure C(ℝ,ℝ)) := by
  choose Y mY hY using fun n ↦ exists_measurable_landscapeSHEHeight Z mZ (hT n)
  let C₀ : C(ℝ,SHEEndpointDomain Set.univ) := ⟨narrowWedgeLandscapeEndpoint, by
    unfold narrowWedgeLandscapeEndpoint
    fun_prop⟩
  let E (f : C(SHEEndpointDomain Set.univ,ℝ)) : C(ℝ,ℝ) := f.comp C₀
  have hE : Continuous E := ContinuousMap.continuous_precomp C₀
  let X (n : ℕ) := E ∘ Y n
  have mX (n : ℕ) : Measurable (X n) := hE.measurable.comp (mY n)
  have hX (n : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, X n ω y =
      landscapeSHEHeight Z (hT n) (narrowWedgeLandscapeEndpoint y) ω :=
    (hY n).mono fun _ hω y ↦ hω (C₀ y)
  have hTight : IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (X n)) := by
    apply ((isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw Z mZ hLaw T hT hScale Y mY hY).map hE).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨whiteNoiseLaw.map (Y n),mem_range_self n,Measure.map_map hE.measurable (mY n)⟩
  let P (n : ℕ) : ProbabilityMeasure C(ℝ,ℝ) :=
    ⟨whiteNoiseLaw.map (X n),(Measure.isProbabilityMeasure_map_iff (mX n).aemeasurable).mpr inferInstance⟩
  have hC : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hTight using 1
    ext ρ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  let e (f : C(ℝ,ℝ)) : ℝ → ℝ := f
  have hId (ν : ProbabilityMeasure C(ℝ,ℝ)) :
      ((ν : Measure C(ℝ,ℝ)).map id).toProbabilityMeasure = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hIdentify (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) (ν : ProbabilityMeasure C(ℝ,ℝ))
      (hν : Tendsto (P ∘ u) atTop (𝓝 ν)) :
      (ν : Measure C(ℝ,ℝ)).map e = parabolicAiryTopLineProcessLaw := by
    have hD : TendstoInDistribution (X ∘ u) atTop id (fun _ ↦ whiteNoiseLaw) (ν : Measure C(ℝ,ℝ)) := by
      refine ⟨fun n ↦ (mX (u n)).aemeasurable,measurable_id.aemeasurable,?_⟩
      rw [hId]
      change Tendsto (P ∘ u) atTop (𝓝 ν)
      exact hν
    have huAtomic : FullSHENarrowWedgeAtomicLimit Z (T ∘ u) (fun n ↦ hT (u n)) := by
      intro s hNe b
      have h := hAtomic s b
      exact ⟨fun n ↦ h.forall_aemeasurable (u n),h.aemeasurable_limit,h.tendsto.comp hu⟩
    exact map_narrowWedgeProfile_eq_parabolicAiryTopLine_of_atomicLimit
      Z mZ (T ∘ u) (fun n ↦ hT (u n)) (hScale.comp hu) (fun n ↦ hX (u n)) hD huAtomic
  obtain ⟨ν,_,u,hu,hν⟩ := hC.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  have hνMap := hIdentify u hu.tendsto_atTop ν hν
  refine ⟨X,mX,hX,ν,hνMap,fun n ↦ (mX n).aemeasurable,measurable_id.aemeasurable,?_⟩
  rw [hId]
  change Tendsto P atTop (𝓝 ν)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ,_,ms,hms,hρ⟩ := hC.tendsto_subseq (x := P ∘ ns)
    (fun n ↦ subset_closure (mem_range_self (ns n)))
  have hρMap := hIdentify (ns ∘ ms) (hns.comp hms.tendsto_atTop) ρ hρ
  have he : ρ = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_eq_of_map_finset_eval_eq
    intro s
    have me : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
    change (ρ : Measure C(ℝ,ℝ)).map (s.restrict ∘ e) = (ν : Measure C(ℝ,ℝ)).map (s.restrict ∘ e)
    rw [← Measure.map_map s.measurable_restrict me,← Measure.map_map s.measurable_restrict me,hρMap,hνMap]
  exact ⟨ms,by simpa only [he,Function.comp_def] using hρ⟩

end HalfSpaceKPZ.Polymer
