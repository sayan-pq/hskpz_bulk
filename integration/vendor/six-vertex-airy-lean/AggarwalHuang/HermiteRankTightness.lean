import AHMeasureCompat
import AggarwalHuang.AiryTopRankConvergence
import AggarwalHuang.AiryAsymptotics

/-!
# Fixed-time tightness of the finite Hermite edge ranks

The first two factorial moments converge without reference to an
Airy ensemble. A large mean deep inside the Airy spectrum and its
second factorial moment bound give lower-tail tightness.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams LineEnsemble Brownian Dyson Airy
open scoped ENNReal Topology

noncomputable section

def softEdgeCountAbove (n : ℕ) (t s : ℝ) (p : BridgeFamily n) : ℕ :=
  softEdgeRegionCount (singletonSoftEdgeTimeEquiv t)
    (verticalRegion ({t} : Finset ℝ) (Ioi s))
    (observeSoftEdgeDysonList n (fun _ : Fin 1 => t) p)

theorem softEdgeCountAbove_eq_nat_card (n : ℕ) (t s : ℝ) (p : BridgeFamily n) :
    softEdgeCountAbove n t s p = Nat.card {j : Fin n // s < observeSoftEdgeDysonAt n t p j} := by
  unfold softEdgeCountAbove softEdgeRegionCount
  let e : {i : Fin 1 × Fin n // (singletonSoftEdgeTimeEquiv t i.1,
      observeSoftEdgeDysonList n (fun _ : Fin 1 => t) p i.1 i.2) ∈
        verticalRegion ({t} : Finset ℝ) (Ioi s)} ≃
      {j : Fin n // s < observeSoftEdgeDysonAt n t p j} := {
    toFun i := ⟨i.val.2, by
      have h0 : i.val.1 = 0 := Fin.fin_one_eq_zero _
      have hi : s < observeSoftEdgeDysonList n (fun _ : Fin 1 => t) p i.val.1 i.val.2 :=
        i.property
      change s < observeSoftEdgeDysonList n (fun _ : Fin 1 => t) p 0 i.val.2
      rwa [h0] at hi⟩
    invFun j := ⟨(0,j.val),j.property⟩
    left_inv i := Subtype.ext (Prod.ext (Fin.fin_one_eq_zero _).symm rfl)
    right_inv _ := rfl }
  exact Nat.card_congr e

private theorem softEdgeFactorialCount_integrable_and_integral {n : ℕ} (hn : 0 < n)
    (t s : ℝ) (k : ℕ) :
    Integrable (fun p : BridgeFamily n => ((softEdgeCountAbove n t s p).descFactorial k:ℝ))
      (hermitianBridgeFamilyMeasure n) ∧
    (∫ p : BridgeFamily n, ((softEdgeCountAbove n t s p).descFactorial k:ℝ)
      ∂hermitianBridgeFamilyMeasure n) =
      finiteHermiteRegionIntegral ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) (Ioi s)) n k := by
  have h := integral_softEdgeTupleMass_region hn (singletonSoftEdgeTimeEquiv t)
    (singletonSoftEdgeTimeEquiv_strictMono t)
    (measurableSet_verticalRegion ({t} : Finset ℝ) (measurableSet_Ioi (a := s))) k
  dsimp only at h
  simp only [softEdgeTupleMass_region_eq_descFactorial,ENNReal.toReal_natCast] at h
  exact h

private theorem airyCorrelation_first_eq_diag (t s : ℝ) :
    regionCorrelationIntegral ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) (Ioi s)) 1 =
      ∫ x in Ioi s, airyKernel x x := by
  change regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) 1 = _
  rw [regionCorrelationIntegral_singleton]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) volume :=
    measurePreserving_funUnique volume (Fin 1)
  have hPre : e ⁻¹' Ioi s = univ.pi (fun _ : Fin 1 => Ioi s) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
    change z 0 ∈ Ioi s ↔ ∀ j, z j ∈ Ioi s
    exact ⟨fun hz i => (Fin.fin_one_eq_zero i).symm ▸ hz, fun h => h 0⟩
  rw [← hPre, ← hp.setIntegral_preimage_emb e.measurableEmbedding (fun x => airyKernel x x)]
  congr 1
  funext z
  change airyDeterminant 1 z = airyKernel (z 0) (z 0)
  simp [airyDeterminant]

/-- The limiting mean of an upper-half-line count increases without bound as its threshold goes down. -/
theorem tendsto_airyDiagonalIntegral_atBot_atTop :
    Tendsto (fun s : ℝ => ∫ x in Ioi s, airyKernel x x) atBot atTop := by
  obtain ⟨C,hC,hE⟩ := airyKernel_negative_diag_estimate
  let R := max 1 ((Real.pi*(C+1))^2)
  have hR : 1 ≤ R := le_max_left _ _
  have hDiag (x : ℝ) (hx : x ≤ -R) : 1 ≤ airyKernel x x := by
    have hx' : 1 ≤ -x := by linarith
    have hA := hE (-x) hx'
    rw [neg_neg] at hA
    have hDiv : C/(-x) ≤ C := (div_le_iff₀ (by linarith : 0 < -x)).mpr (by nlinarith)
    have hSq : (Real.pi*(C+1))^2 ≤ -x := (le_max_right _ _).trans (by linarith)
    have hRoot : Real.pi*(C+1) ≤ Real.sqrt (-x) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi*(C+1))]
      exact Real.sqrt_le_sqrt hSq
    have hLower : C+1 ≤ Real.sqrt (-x)/Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using hRoot)
    linarith only [(abs_le.mp hA).1,hDiv,hLower]
  have hN (x : ℝ) : 0 ≤ airyKernel x x := integral_nonneg fun _ => mul_self_nonneg _
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_le_atBot (min (-R) (-R-B))] with s hs
  have hs' : s ≤ -R := hs.trans (min_le_left _ _)
  have hs'' : B ≤ -R-s := by linarith only [hs.trans (min_le_right (-R) (-R-B))]
  have hConst : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc s (-R)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hsI : Ioc s (-R) ⊆ Ioi s := fun _ hx => hx.1
  have hI := airyKernel_integrableOn_Ioi_diag s
  calc
    B ≤ -R-s := hs''
    _ = ∫ _ in Ioc s (-R), (1:ℝ) := by simp [Real.volume_real_Ioc_of_le hs']
    _ ≤ ∫ x in Ioc s (-R), airyKernel x x :=
      setIntegral_mono_on hConst (hI.mono_set hsI) measurableSet_Ioc (fun x hx => hDiag x hx.2)
    _ ≤ ∫ x in Ioi s, airyKernel x x :=
      setIntegral_mono_set hI (ae_of_all _ hN) (ae_of_all _ fun _ hmem => hsI hmem)

private theorem tendsto_softEdgeCountAbove_squared_error (t s : ℝ) :
    let M := ∫ x in Ioi s, airyKernel x x
    Tendsto (fun n : ℕ => ∫ p : BridgeFamily n, ((softEdgeCountAbove n t s p:ℝ)-M)^2
      ∂hermitianBridgeFamilyMeasure n) atTop
      (𝓝 (M - ∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2^2 ∂volume.prod volume)) := by
  let T : Finset ℝ := {t}
  let S := verticalRegion T (Ioi s)
  let M := ∫ x in Ioi s, airyKernel x x
  have hS : MeasurableSet S := measurableSet_verticalRegion T measurableSet_Ioi
  have hlo : ∀ z ∈ S, s ≤ z.2 := fun _ hz => (show s < _ from hz).le
  have h₁ := tendsto_finiteHermiteRegionIntegral hS hlo 1
  have h₂ := tendsto_finiteHermiteRegionIntegral hS hlo 2
  have hM : regionCorrelationIntegral T S 1 = M := airyCorrelation_first_eq_diag t s
  have hC : regionCorrelationIntegral T S 2 =
      M^2 - ∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2^2 ∂volume.prod volume :=
    oneTimeSecondCorrelation t s
  rw [hM] at h₁
  rw [hC] at h₂
  have h := (h₂.add (h₁.const_mul (1-2*M))).add_const (M^2)
  have hLim : M^2 - (∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2^2 ∂volume.prod volume)
      + (1-2*M)*M+M^2 = M - ∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2^2 ∂volume.prod volume := by ring
  rw [hLim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let μ := hermitianBridgeFamilyMeasure n
  let N (p : BridgeFamily n) : ℝ := softEdgeCountAbove n t s p
  let F (p : BridgeFamily n) : ℝ := (softEdgeCountAbove n t s p).descFactorial 2
  have hF := softEdgeFactorialCount_integrable_and_integral hn t s 2
  have hN := softEdgeFactorialCount_integrable_and_integral hn t s 1
  simp only [Nat.descFactorial_one] at hN
  have hI : Integrable (fun p : BridgeFamily n => F p + (1-2*M)*N p) μ :=
    hF.1.add (hN.1.const_mul _)
  have hExp (p : BridgeFamily n) : (N p-M)^2 = F p + (1-2*M)*N p + M^2 := by
    dsimp only [F,N]
    rw [Nat.cast_descFactorial_two]
    ring
  change finiteHermiteRegionIntegral T S n 2 + (1-2*M)*finiteHermiteRegionIntegral T S n 1 +
    M^2 = ∫ p, (N p-M)^2 ∂μ
  simp_rw [hExp]
  rw [integral_add hI (integrable_const _),integral_add hF.1 (hN.1.const_mul _),
    integral_const_mul,hF.2,hN.2,integral_const,measureReal_univ_eq_one,one_smul]

private theorem integrable_softEdgeCountAbove_squared_error {n : ℕ} (hn : 0 < n)
    (t s M : ℝ) :
    Integrable (fun p : BridgeFamily n => ((softEdgeCountAbove n t s p : ℝ)-M)^2)
      (hermitianBridgeFamilyMeasure n) := by
  have hF := (softEdgeFactorialCount_integrable_and_integral hn t s 2).1
  have hN := (softEdgeFactorialCount_integrable_and_integral hn t s 1).1
  simp only [Nat.descFactorial_one] at hN
  refine ((hF.add (hN.const_mul (1-2*M))).add (integrable_const (M^2))).congr ?_
  filter_upwards with p
  change ((softEdgeCountAbove n t s p).descFactorial 2:ℝ) +
    (1-2*M)*(softEdgeCountAbove n t s p:ℝ)+M^2 = ((softEdgeCountAbove n t s p : ℝ)-M)^2
  rw [Nat.cast_descFactorial_two]
  ring

private theorem measureReal_softEdgeTopRank_lt_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (t s M : ℝ) (hM : (k:ℝ) < M) :
    (hermitianBridgeFamilyMeasure n).real
      {p | ∃ j : Fin k, softEdgeTopRankObservation n t k p j < s} ≤
      (∫ p : BridgeFamily n, ((softEdgeCountAbove n t s p:ℝ)-M)^2
        ∂hermitianBridgeFamilyMeasure n) / (M-k)^2 := by
  let E : Set (BridgeFamily n) := {p | ∃ j : Fin k, softEdgeTopRankObservation n t k p j < s}
  let μ := hermitianBridgeFamilyMeasure n
  let N (p : BridgeFamily n) : ℝ := softEdgeCountAbove n t s p
  have hE : MeasurableSet E := by
    change MeasurableSet {p | ∃ j : Fin k, softEdgeTopRankObservation n t k p j < s}
    rw [show {p | ∃ j : Fin k, softEdgeTopRankObservation n t k p j < s} =
      ⋃ j : Fin k, {p | softEdgeTopRankObservation n t k p j < s} by ext p; simp]
    exact MeasurableSet.iUnion fun j => measurableSet_lt
      ((measurable_pi_apply j).comp (measurable_softEdgeTopRankObservation n t k)) measurable_const
  have hμ : μ.real E = ∫ p, E.indicator (fun _ => (1:ℝ)) p ∂μ := by
    rw [integral_indicator hE,setIntegral_const]
    simp
  change μ.real E ≤ (∫ p, (N p-M)^2 ∂μ) / (M-k)^2
  rw [hμ,← integral_div]
  refine integral_mono_ae ((integrable_const _).indicator hE)
    ((integrable_softEdgeCountAbove_squared_error hn t s M).div_const _) ?_
  filter_upwards [ae_monotone_observeSoftEdgeDysonAt hn t] with p hp
  by_cases h : p ∈ E
  · have h' := h
    obtain ⟨j,hj⟩ := h'
    have hjn : j.val < n := j.isLt.trans_le hk
    rw [softEdgeTopRankObservation,dif_pos hjn] at hj
    have hjCount := (increasingRank_le_iff_countAbove hp ⟨j.val,hjn⟩ s).mp hj.le
    rw [← softEdgeCountAbove_eq_nat_card n t s p] at hjCount
    have hCount : N p ≤ k := by
      change (softEdgeCountAbove n t s p:ℝ) ≤ (k:ℝ)
      exact_mod_cast hjCount.trans j.isLt.le
    rw [indicator_of_mem h]
    apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hM))).mpr
    rw [one_mul,← neg_sq (N p-M),neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hM.le) (sub_le_sub_left hCount _) _
  · rw [indicator_of_notMem h]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem eventually_softEdgeTopRank_lt_small (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, ∀ᶠ n in atTop, (hermitianBridgeFamilyMeasure n).real
      {p | ∃ j : Fin k, softEdgeTopRankObservation n t k p j < s} < ε := by
  obtain ⟨s,hs⟩ := (tendsto_airyDiagonalIntegral_atBot_atTop.eventually_ge_atTop
    (2*(k:ℝ)+16/ε+1)).exists
  let M := ∫ x in Ioi s, airyKernel x x
  change 2*(k:ℝ)+16/ε+1 ≤ M at hs
  have hP : 0 < 16/ε := by positivity
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hM : (k:ℝ) < M := by linarith
  have hHalf : M/2 ≤ M-k := by linarith
  have hM' : 0 < M := hk.trans_lt hM
  have hεM : 16 < ε*M := by
    have h : 16/ε < M := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hε).mp h
  have hD : M+1 < ε*(M-k)^2 := by
    calc
      M+1 ≤ 2*M := by linarith
      _ < ε*(M/2)^2 := by nlinarith only [mul_pos (show 0 < ε*M-16 by linarith) hM',hM']
      _ ≤ ε*(M-k)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ M/2) hHalf _) hε.le
  have hV : M - (∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2^2 ∂volume.prod volume) < M+1 :=
    by linarith only [show (0:ℝ) ≤ ∫ z in Ioi s ×ˢ Ioi s, airyKernel z.1 z.2^2
      ∂volume.prod volume from integral_nonneg fun _ => sq_nonneg _]
  have hI := (tendsto_softEdgeCountAbove_squared_error t s).eventually_lt_const hV
  refine ⟨s,?_⟩
  filter_upwards [hI,eventually_gt_atTop (0:ℕ),eventually_ge_atTop k] with n hI hn hkn
  refine (measureReal_softEdgeTopRank_lt_le hn hkn t s M hM).trans_lt ?_
  exact (div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr hM))).mpr (hI.trans hD)

private theorem eventually_softEdgeTopRank_gt_small (t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, ∀ᶠ n in atTop, (hermitianBridgeFamilyMeasure n).real
      {p | ∃ j : Fin k, s < softEdgeTopRankObservation n t k p j} < ε := by
  obtain ⟨d,hd⟩ := ((tendsto_airyGridUpper_first_zero t 0).eventually_lt_const
    (show (0:ℝ) < ε from hε)).exists
  let s := 0+((d:ℝ)+1)
  let T : Finset ℝ := {t}
  let S := verticalRegion T (Ioi s)
  have hS : MeasurableSet S := measurableSet_verticalRegion _ measurableSet_Ioi
  have hLim := (tendsto_finiteHermiteRegionIntegral hS (a := s)
    (fun _ hz => (show s < _ from hz).le) 1).eventually_lt_const hd
  refine ⟨s,?_⟩
  filter_upwards [hLim,eventually_gt_atTop (0:ℕ),eventually_ge_atTop k] with n hI hn hkn
  have hsub : {p | ∃ j : Fin k, s < softEdgeTopRankObservation n t k p j} ⊆
      {p | hasKPointsIn (observeSoftEdgeDysonAt n t p) (Ioi s) 1} := by
    rintro p ⟨j,hj⟩
    have hjn : j.val < n := j.isLt.trans_le hkn
    rw [softEdgeTopRankObservation,dif_pos hjn] at hj
    exact ⟨⟨fun _ => Fin.rev ⟨j.val,hjn⟩,fun i l _ => Subsingleton.elim i l⟩,fun _ => hj⟩
  exact (measureReal_mono hsub).trans_lt
    ((measureReal_finite_hasKPointsIn_le hn t measurableSet_Ioi 1).trans_lt hI)

/-- The finite soft-edge vector of any fixed number of top ranks is tight at each time. -/
theorem isTightMeasureSet_softEdgeTopRankLaw (t : ℝ) (k : ℕ) :
    IsTightMeasureSet (Set.range fun n => (softEdgeTopRankLaw n t k : Measure (Fin k → ℝ))) := by
  refine SixVertexJams.isTightMeasureSet_of_eventual_isCompact _ fun ε hε => ?_
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,Eventually.of_forall fun _ => htop ▸ le_top⟩
  have hR : 0 < ε.toReal/2 := half_pos (ENNReal.toReal_pos hε.ne' htop)
  obtain ⟨s,hs⟩ := eventually_softEdgeTopRank_lt_small t k hR
  obtain ⟨u,hu⟩ := eventually_softEdgeTopRank_gt_small t k hR
  let K : Set (Fin k → ℝ) := Icc (fun _ => s) (fun _ => u)
  refine ⟨K,isCompact_Icc,?_⟩
  filter_upwards [hs,hu] with n hsN huN
  have hK : MeasurableSet K := measurableSet_Icc
  rw [softEdgeTopRankLaw,ProbabilityMeasure.map_apply'
    (hermitianBridgeFamilyLaw n) (measurable_softEdgeTopRankObservation n t k).aemeasurable hK.compl]
  have hPre : softEdgeTopRankObservation n t k ⁻¹' Kᶜ =
      {p | ∃ j : Fin k, softEdgeTopRankObservation n t k p j < s} ∪
      {p | ∃ j : Fin k, u < softEdgeTopRankObservation n t k p j} := by
    ext p
    classical
    simp only [mem_preimage,mem_compl_iff,K, mem_Icc, Pi.le_def,not_and_or,not_forall,not_le,
      mem_union,mem_setOf_eq]
  rw [hPre,← ENNReal.toReal_le_toReal (measure_ne_top _ _) htop]
  exact (measureReal_union_le (μ := hermitianBridgeFamilyMeasure n) _ _).trans
    (by linarith only [hsN,huN])

end

end AggarwalHuang
