module

public import HalfSpaceKPZ.Polymer.OConnellYorOverlapMomentBound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Uniform high-order bounds for the common-noise O'Connell–Yor chaos -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The inner product of the two canonical path tests is the inverse
temperature squared times the actual replica overlap. -/
theorem inner_oyWickPathTest_eq_replicaOverlap (β : ℝ) (base k : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    {u v : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) (hv : v ∈ lineEnsembleJumpTimes k s t) :
    ⟪oyWickPathTest β base k u,oyWickPathTest β base k v⟫_ℝ = β^2*oyReplicaOverlap u v := by
  let j₀ (j : Fin (k+1)) := base+(k-j.val)
  have hJ : Function.Injective j₀ := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [j₀] at h
    omega
  have hInc {w : Fin (k+2) → ℝ} (hw : w ∈ lineEnsembleJumpTimes k s t) (j : Fin (k+1)) :
      oyStripIncrementTest (j₀ j) 0 (w j.succ)-oyStripIncrementTest (j₀ j) 0 (w j.castSucc) =
      oyStripIncrementTest (j₀ j) (w j.castSucc) (w j.succ) :=
    oyStripIncrementTest_sub (j₀ j) (hs.trans (hw.2.1 ▸ hw.1 (Fin.zero_le _))) (hw.1 j.castSucc_le_succ)
  change ⟪β • ∑ j, (oyStripIncrementTest (j₀ j) 0 (u j.succ)-oyStripIncrementTest (j₀ j) 0 (u j.castSucc)),
    β • ∑ j, (oyStripIncrementTest (j₀ j) 0 (v j.succ)-oyStripIncrementTest (j₀ j) 0 (v j.castSucc))⟫_ℝ = _
  simp_rw [hInc hu,hInc hv,real_inner_smul_left,real_inner_smul_right,sum_inner]
  have he :
      (∑ i : Fin (k+1), ⟪oyStripIncrementTest (j₀ i) (u i.castSucc) (u i.succ),
        ∑ j : Fin (k+1), oyStripIncrementTest (j₀ j) (v j.castSucc) (v j.succ)⟫_ℝ) =
        oyReplicaOverlap u v := by
    unfold oyReplicaOverlap
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i]
    · exact inner_oyStripIncrementTest_same _ _ _ _ _
    · exact fun j _ hij ↦ inner_oyStripIncrementTest_of_ne (hJ.ne hij.symm) _ _ _ _
    · simp
  rw [he]
  ring

private theorem ae_oyTailJumpLaw_mem (k : ℕ) (s t : ℝ) :
    ∀ᵐ u ∂oyJumpLaw k s t, u ∈ oyJumpSimplex k s t :=
  Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet) _

private theorem continuous_oyReplicaOverlap (k : ℕ) :
    Continuous (fun p : (Fin (k+2) → ℝ) × (Fin (k+2) → ℝ) ↦ oyReplicaOverlap p.1 p.2) := by
  unfold oyReplicaOverlap oyIntervalOverlap
  apply continuous_finsetSum
  intro j _
  fun_prop

/-- Uniformly bounded disorder gives a uniform exponential overlap moment
for the actual independent replicas. -/
theorem exists_uniform_integral_exp_oyReplicaOverlap_le (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), 0 < k → ∀ {s t : ℝ}, s < t → ∀ β : ℝ,
      β^2*((t-s)/√(k:ℝ)) ≤ L →
      let μ := oyJumpLaw k s t
      (∫ uv, exp (β^2*oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2)) ∂μ.prod μ) ≤ C := by
  obtain ⟨F,hF,hB⟩ := exists_summable_oyReplicaOverlap_moment_majorant L hL
  have hF₀ (m : ℕ) : 0 ≤ F m := by
    have h := hB m 1 Nat.one_pos (s := 0) (t := 1) zero_lt_one 0 (by simpa using hL)
    exact (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ div_nonneg (pow_nonneg
      (Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)) _) (by positivity))).trans h
  refine ⟨∑' m, F m,tsum_nonneg hF₀,?_⟩
  intro k hk s t hst β hβ μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k hst
  let D (p : (Fin k → ℝ) × (Fin k → ℝ)) :=
    oyReplicaOverlap (oyPathTimes s t p.1) (oyPathTimes s t p.2)
  let X (m : ℕ) (p : (Fin k → ℝ) × (Fin k → ℝ)) := β^(2*m)*(D p)^m/(m.factorial:ℝ)
  have hD : Continuous D := (continuous_oyReplicaOverlap k).comp
    (((continuous_oyPathTimes s t).comp continuous_fst).prodMk
      ((continuous_oyPathTimes s t).comp continuous_snd))
  have hPow (m : ℕ) : 0 ≤ β^(2*m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hX (m : ℕ) (p : (Fin k → ℝ) × (Fin k → ℝ)) : 0 ≤ X m p :=
    div_nonneg (mul_nonneg (hPow m) (pow_nonneg (Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)) _))
      (by positivity)
  have hI (m : ℕ) : Integrable (X m) (μ.prod μ) := by
    have mX : Continuous (X m) := ((hD.pow m).const_mul _).div_const _
    refine (integrable_const (β^(2*m)*(t-s)^m/(m.factorial:ℝ))).mono'
      mX.measurable.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (ae_oyTailJumpLaw_mem k s t)]
      with p hp
    have hBound := oyReplicaOverlap_bounds (v := oyPathTimes s t p.2)
      (oyPathTimes_mem_lineEnsembleJumpTimes hst hp)
    rw [Real.norm_of_nonneg (hX m p)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hBound.1 hBound.2 _) (hPow m)) (by positivity)
  have hB' (m : ℕ) : (∫ p, ‖X m p‖ ∂μ.prod μ) ≤ F m := by
    simp_rw [Real.norm_of_nonneg (hX m _)]
    unfold X
    simp_rw [mul_div_assoc]
    rw [integral_const_mul]
    exact hB m k hk hst β hβ
  have hSum : Summable (fun m ↦ ∫ p, ‖X m p‖ ∂μ.prod μ) :=
    hF.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hB'
  have hSeries (p : (Fin k → ℝ) × (Fin k → ℝ)) : exp (β^2*D p) = ∑' m, X m p := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    apply tsum_congr
    intro m
    simp only [X,mul_pow,← pow_mul]
  change (∫ p, exp (β^2*D p) ∂μ.prod μ) ≤ ∑' m, F m
  simp_rw [hSeries]
  rw [← integral_tsum_of_summable_integral_norm hI hSum]
  exact (hSum.congr (fun m ↦ integral_congr_ae (ae_of_all _ fun p ↦ Real.norm_of_nonneg (hX m p)))).tsum_le_tsum
    (fun m ↦ by simpa only [Real.norm_of_nonneg (hX m _)] using hB' m) hF

private theorem norm_sq_oyTailNoisePullback {T : NoiseTests → NoiseTests}
    (hT : ∀ f g, ⟪T f,T g⟫_ℝ = ⟪f,g⟫_ℝ) (f : NoiseTests) :
    ‖T f‖^2 = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hT]

private theorem integrable_oyTailWickFamily (T : NoiseTests → NoiseTests) (hTC : Continuous T)
    (hT : ∀ f g, ⟪T f,T g⟫_ℝ = ⟪f,g⟫_ℝ)
    (β : ℝ) (base k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (T (oyWickPathTest β base k (oyPathTimes s t u))))
      (oyJumpLaw k s t) := by
  have := isProbabilityMeasure_oyJumpLaw k hst
  have hc := hTC.comp ((continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes (k := k) s t))
  refine integrable_whiteNoiseWickExpL2_comp hc.stronglyMeasurable
    (C := √((t-s)*β^2)) ((ae_oyTailJumpLaw_mem k s t).mono fun u hu ↦ ?_)
  have h := norm_sq_oyWickPathTest β base k (s := s) (t := t) hs
    (oyPathTimes_mem_lineEnsembleJumpTimes hst hu)
  rw [← h,← norm_sq_oyTailNoisePullback hT,Real.sqrt_sq (norm_nonneg _)]

/-- Bounded disorder gives a uniform L² bound on the normalized Wick
partition after any continuous change of white-noise coordinates that
preserves the inner product. -/
theorem exists_uniform_oyWickMixture_norm_le (L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ), 0 < k → ∀ {s t : ℝ}, 0 ≤ s → s < t →
      ∀ (β : ℝ) (base : ℕ), β^2*((t-s)/√(k:ℝ)) ≤ L →
      ∀ (T : NoiseTests → NoiseTests), Continuous T →
        (∀ f g, ⟪T f,T g⟫_ℝ = ⟪f,g⟫_ℝ) →
        ‖∫ u, whiteNoiseWickExpL2 (T (oyWickPathTest β base k (oyPathTimes s t u)))
          ∂oyJumpLaw k s t‖ ≤ K := by
  obtain ⟨C,hC,hB⟩ := exists_uniform_integral_exp_oyReplicaOverlap_le L hL
  refine ⟨√C,sqrt_nonneg _,?_⟩
  intro k hk s t hs hst β base hβ T hTC hT
  let μ := oyJumpLaw k s t
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k hst
  let F (u : Fin k → ℝ) := T (oyWickPathTest β base k (oyPathTimes s t u))
  let D (uv : (Fin k → ℝ) × (Fin k → ℝ)) :=
    oyReplicaOverlap (oyPathTimes s t uv.1) (oyPathTimes s t uv.2)
  have hI : Integrable (fun u ↦ whiteNoiseWickExpL2 (F u)) μ :=
    integrable_oyTailWickFamily T hTC hT β base k hs hst
  have hPair : ∀ᵐ uv ∂μ.prod μ, uv.1 ∈ oyJumpSimplex k s t ∧ uv.2 ∈ oyJumpSimplex k s t :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (ae_oyTailJumpLaw_mem k s t)).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (ae_oyTailJumpLaw_mem k s t))
  have hEq : (fun uv ↦ exp ⟪F uv.1,F uv.2⟫_ℝ) =ᵐ[μ.prod μ] fun uv ↦ exp (β^2*D uv) := by
    filter_upwards [hPair] with uv huv
    unfold F D
    rw [hT,inner_oyWickPathTest_eq_replicaOverlap β base k hs
      (oyPathTimes_mem_lineEnsembleJumpTimes hst huv.1)
      (oyPathTimes_mem_lineEnsembleJumpTimes hst huv.2)]
  have hExp : Integrable (fun uv ↦ exp ⟪F uv.1,F uv.2⟫_ℝ) (μ.prod μ) := by
    have hD : Continuous D := (continuous_oyReplicaOverlap k).comp
      (((continuous_oyPathTimes s t).comp continuous_fst).prodMk
        ((continuous_oyPathTimes s t).comp continuous_snd))
    have mD : Measurable (fun uv ↦ exp (β^2*D uv)) :=
      (continuous_exp.comp (hD.const_mul (β^2))).measurable
    refine ((integrable_const (exp (β^2*(t-s)))).mono' mD.aestronglyMeasurable ?_).congr hEq.symm
    filter_upwards [hPair] with uv huv
    have hBound := (oyReplicaOverlap_bounds (v := oyPathTimes s t uv.2)
      (oyPathTimes_mem_lineEnsembleJumpTimes hst huv.1)).2
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBound (sq_nonneg β))
  apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_sqrt hC,← real_inner_self_eq_norm_sq]
  change ⟪∫ u, whiteNoiseWickExpL2 (F u) ∂μ, ∫ u, whiteNoiseWickExpL2 (F u) ∂μ⟫_ℝ ≤ C
  rw [inner_integral_whiteNoiseWickExpL2 hI hI,← integral_prod _ hExp,integral_congr_ae hEq]
  exact hB k hk hst β hβ

private theorem smul_oyWickPathTest (a β : ℝ) (base k : ℕ) (u : Fin (k+2) → ℝ) :
    oyWickPathTest (a*β) base k u = a • oyWickPathTest β base k u := by
  simp only [oyWickPathTest,mul_smul]

private theorem smul_oyTailNoisePullback {T : NoiseTests → NoiseTests}
    (hT : ∀ f g, ⟪T f,T g⟫_ℝ = ⟪f,g⟫_ℝ) (a : ℝ) (f : NoiseTests) :
    T (a • f) = a • T f := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he : ‖T (a • f)-a • T f‖^2 = 0 := by
    rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
      norm_sq_oyTailNoisePullback hT,norm_sq_oyTailNoisePullback hT,hT,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_self_eq_norm_sq]
    ring
  exact sq_eq_zero_iff.mp he

/-- Each ordered coefficient has norm at most that of the Wick average. -/
theorem norm_orderedWienerCoefficient_le_wickAverage
    {D : Type*} [MeasurableSpace D] {μ : Measure D} {f : D → NoiseTests}
    (hf : Integrable (fun u ↦ whiteNoiseWickExpL2 (f u)) μ) (m : ℕ) :
    ‖orderedWienerCoefficient m (∫ u, whiteNoiseWickExpL2 (f u) ∂μ)‖ ≤
      ‖∫ u, whiteNoiseWickExpL2 (f u) ∂μ‖ := by
  rw [orderedWienerCoefficient_integral_whiteNoiseWickExpL2 hf]
  let Z := ∫ u, whiteNoiseWickExpL2 (f u) ∂μ
  let K := ∫ u, orderedWickTest (f u) m ∂μ
  let J := orderedWienerIntegral m K
  have hI : Integrable (fun u ↦ orderedWickTest (f u) m) μ :=
    ((orderedWienerCoefficient m).integrable_comp hf).congr
      (ae_of_all _ fun u ↦ orderedWienerCoefficient_whiteNoiseWickExpL2 m (f u))
  have hEq : ⟪Z,J⟫_ℝ = ‖K‖^2 := by
    rw [real_inner_comm]
    calc
      ⟪J,Z⟫_ℝ = ∫ u, ⟪J,whiteNoiseWickExpL2 (f u)⟫_ℝ ∂μ :=
        ((innerSL ℝ J).integral_comp_comm hf).symm
      _ = ∫ u, ⟪K,orderedWickTest (f u) m⟫_ℝ ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun u ↦ by
          change ⟪J,whiteNoiseWickExpL2 (f u)⟫_ℝ = ⟪K,orderedWickTest (f u) m⟫_ℝ
          calc
            _ = ⟪whiteNoiseWickExpL2 (f u),J⟫_ℝ := real_inner_comm _ _
            _ = ⟪orderedWickTest (f u) m,K⟫_ℝ := inner_whiteNoiseWickExpL2_orderedWienerIntegral (f u) m K
            _ = _ := real_inner_comm _ _
      _ = _ := by
        have h := (innerSL ℝ K).integral_comp_comm hI
        change (∫ u, ⟪K,orderedWickTest (f u) m⟫_ℝ ∂μ) = ⟪K,K⟫_ℝ at h
        exact h.trans (real_inner_self_eq_norm_sq K)
  have hLe := real_inner_le_norm Z J
  rw [hEq,show ‖J‖ = ‖K‖ from (orderedWienerIntegral m).norm_map K,pow_two] at hLe
  obtain h₀ | h₀ := eq_or_lt_of_le (norm_nonneg K)
  · rw [← h₀]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right hLe h₀

/-- Each order of the actual normalized partition has a uniform geometric
bound, including after the common diffusive noise pullback. -/
theorem exists_uniform_oyWickMixture_coeff_norm_le_geometric (L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m k : ℕ), 0 < k → ∀ {s t : ℝ}, 0 ≤ s → s < t →
      ∀ (β : ℝ) (base : ℕ), β^2*((t-s)/√(k:ℝ)) ≤ L →
      ∀ (T : NoiseTests → NoiseTests), Continuous T →
        (∀ f g, ⟪T f,T g⟫_ℝ = ⟪f,g⟫_ℝ) →
        ‖orderedWienerCoefficient m (∫ u, whiteNoiseWickExpL2 (T (oyWickPathTest β base k
          (oyPathTimes s t u))) ∂oyJumpLaw k s t)‖ ≤ K*(1/2:ℝ)^m := by
  obtain ⟨K,hK,hB⟩ := exists_uniform_oyWickMixture_norm_le (4*L) (by positivity)
  refine ⟨K,hK,?_⟩
  intro m k hk s t hs hst β base hβ T hTC hT
  let μ := oyJumpLaw k s t
  let Q (b : ℝ) (u : Fin k → ℝ) := T (oyWickPathTest b base k (oyPathTimes s t u))
  let Z (b : ℝ) := ∫ u, whiteNoiseWickExpL2 (Q b u) ∂μ
  have hB₂ : (2*β)^2*((t-s)/√(k:ℝ)) ≤ 4*L := by nlinarith only [hβ]
  have h₂ : ‖Z (2*β)‖ ≤ K := hB k hk hs hst (2*β) base hB₂ T hTC hT
  have hCoeff (b : ℝ) : orderedWienerCoefficient m (Z b) =
      ∫ u, orderedWickTest (Q b u) m ∂μ :=
    orderedWienerCoefficient_integral_whiteNoiseWickExpL2
      (integrable_oyTailWickFamily T hTC hT b base k hs hst) m
  have hQ (u : Fin k → ℝ) : orderedWickTest (Q (2*β) u) m = (2:ℝ)^m • orderedWickTest (Q β u) m := by
    unfold Q
    rw [smul_oyWickPathTest,smul_oyTailNoisePullback hT,orderedWickTest_smul]
  have hSc : orderedWienerCoefficient m (Z (2*β)) = (2:ℝ)^m • orderedWienerCoefficient m (Z β) := by
    rw [hCoeff,hCoeff]
    simp_rw [hQ]
    rw [integral_smul]
  have hM : ‖orderedWienerCoefficient m (Z (2*β))‖ ≤ K :=
    (norm_orderedWienerCoefficient_le_wickAverage
      (integrable_oyTailWickFamily T hTC hT (2*β) base k hs hst) m).trans h₂
  rw [hSc,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)] at hM
  change ‖orderedWienerCoefficient m (Z β)‖ ≤ _
  rw [div_pow,one_pow,one_div,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hM)

/-- Fixed-order convergence on the common white noise upgrades to
convergence of the entire normalized partition under bounded disorder. -/
theorem tendsto_oyWickMixture_of_orderedCoefficients
    (base k : ℕ → ℕ) (s t β : ℕ → ℝ) (T : ℕ → NoiseTests → NoiseTests)
    (hk : ∀ N, 0 < k N) (hs : ∀ N, 0 ≤ s N) (hst : ∀ N, s N < t N)
    (hTC : ∀ N, Continuous (T N))
    (hT : ∀ N f g, ⟪T N f,T N g⟫_ℝ = ⟪f,g⟫_ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hDisorder : ∀ N, (β N)^2*((t N-s N)/√(k N:ℝ)) ≤ L)
    (G : ∀ m, OrderedWienerTests m) :
    let Z (N : ℕ) := ∫ u, whiteNoiseWickExpL2
      (T N (oyWickPathTest (β N) (base N) (k N) (oyPathTimes (s N) (t N) u))) ∂oyJumpLaw (k N) (s N) (t N)
    (∀ m, Tendsto (fun N ↦ orderedWienerCoefficient m (Z N)) atTop (𝓝 (G m))) →
      Tendsto Z atTop (𝓝 (∑' m, orderedWienerIntegral m (G m))) := by
  intro Z hCoeff
  obtain ⟨K,hK,hB⟩ := exists_uniform_oyWickMixture_coeff_norm_le_geometric L hL
  have hZ (N : ℕ) : Z N = ∑' m, orderedWienerIntegral m (orderedWienerCoefficient m (Z N)) := by
    let Q (u : Fin (k N) → ℝ) :=
      T N (oyWickPathTest (β N) (base N) (k N) (oyPathTimes (s N) (t N) u))
    let μ := oyJumpLaw (k N) (s N) (t N)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw (k N) (hst N)
    have hF : Integrable (fun u ↦ whiteNoiseWickExpL2 (Q u)) μ :=
      integrable_oyTailWickFamily (T N) (hTC N) (hT N) (β N) (base N) (k N) (hs N) (hst N)
    change (∫ u, whiteNoiseWickExpL2 (Q u) ∂μ) = _
    simp_rw [show ∀ m, orderedWienerCoefficient m (Z N) = ∫ u, orderedWickTest (Q u) m ∂μ from
      fun m ↦ orderedWienerCoefficient_integral_whiteNoiseWickExpL2 hF m]
    symm
    have mQ : Continuous Q := (hTC N).comp ((continuous_oyWickPathTest (β N) (base N) (k N)).comp
      (continuous_oyPathTimes (s N) (t N)))
    apply tsum_orderedWienerIntegral_integral_orderedWickTest mQ.stronglyMeasurable
      (C := √((t N-s N)*(β N)^2))
    filter_upwards [ae_oyTailJumpLaw_mem (k N) (s N) (t N)] with u hu
    rw [← norm_sq_oyWickPathTest (β N) (base N) (k N) (hs N)
      (oyPathTimes_mem_lineEnsembleJumpTimes (hst N) hu),← norm_sq_oyTailNoisePullback (hT N)]
    change ‖Q u‖ ≤ √(‖Q u‖^2)
    rw [sqrt_sq (norm_nonneg _)]
  rw [show Z = (fun N ↦ ∑' m, orderedWienerIntegral m (orderedWienerCoefficient m (Z N))) from funext hZ]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left K)
    (fun m ↦ (orderedWienerIntegral m).continuous.continuousAt.tendsto.comp (hCoeff m)) ?_
  exact Eventually.of_forall fun N m ↦ by
    rw [(orderedWienerIntegral m).norm_map]
    exact hB m (k N) (hk N) (hs N) (hst N) (β N) (base N) (hDisorder N) (T N) (hTC N) (hT N)

end HalfSpaceKPZ.Polymer
