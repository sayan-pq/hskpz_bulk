module

public import HalfSpaceKPZ.Polymer.OConnellYorWickChaos
import HalfSpaceKPZ.Polymer.QuenchedBridgeOneCut
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Nat.Choose.Basic

/-! # The exact occupation probabilities of the uniform O'Connell–Yor bridge -/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private def oyCutPosition (m n : ℕ) : Fin (m+n+1) := ⟨m,by omega⟩

/-- The path has jumped `m` times at the cut and its next jump comes
strictly after the cut. Thus its level at the cut is `base+n`. -/
@[expose] def oyOpenCutEvent (m n : ℕ) (s q t : ℝ) : Set (Fin (m+n) → ℝ) :=
  {u ∈ oyJumpSimplex (m+n) s t |
    oyPathTimes s t u (⟨m,by omega⟩ : Fin (m+n+1)).castSucc < q ∧
      q < oyPathTimes s t u (⟨m,by omega⟩ : Fin (m+n+1)).succ}

private theorem measurableSet_oyOpenCutEvent (m n : ℕ) (s q t : ℝ) :
    MeasurableSet (oyOpenCutEvent m n s q t) :=
  (isOpen_oyJumpSimplex (m+n) s t).measurableSet.inter
    ((measurableSet_lt
      (((continuous_apply _).comp (continuous_oyPathTimes s t)).measurable) measurable_const).inter
      (measurableSet_lt measurable_const
        (((continuous_apply _).comp (continuous_oyPathTimes s t)).measurable)))

private theorem oyPathTimes_at_internal {k : ℕ} (s t : ℝ) (u : Fin k → ℝ) (i : Fin k) :
    oyPathTimes s t u i.castSucc.succ = u i := by
  simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc]

private theorem oyPathTimes_at_zero {k : ℕ} (s t : ℝ) (u : Fin k → ℝ) :
    oyPathTimes s t u 0 = s := by
  simp only [oyPathTimes,Fin.cons_zero]

private theorem oyPathTimes_at_last {k : ℕ} (s t : ℝ) (u : Fin k → ℝ) :
    oyPathTimes s t u (Fin.last (k+1)) = t := by
  rw [← Fin.succ_last]
  simp only [oyPathTimes,Fin.cons_succ,Fin.snoc_last]

private theorem append_mem_oyOpenCutEvent {m n : ℕ} {s q t : ℝ}
    (hsq : s < q) (hqt : q < t) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Fin.append x y ∈ oyOpenCutEvent m n s q t ↔
      x ∈ oyJumpSimplex m s q ∧ y ∈ oyJumpSimplex n q t := by
  let i := oyCutPosition m n
  let u := Fin.append x y
  change (u ∈ oyJumpSimplex (m+n) s t ∧
    oyPathTimes s t u i.castSucc < q ∧ q < oyPathTimes s t u i.succ) ↔ _
  constructor
  · rintro ⟨hu,hL,hR⟩
    have hp := (oyPathTimes_mem_lineEnsembleJumpTimes (hsq.trans hqt) hu).1
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro j l hjl
      simpa only [u,Fin.append_left] using hu.1 (show Fin.castAdd n j < Fin.castAdd n l from hjl)
    · intro j
      have h := hu.2 (Fin.castAdd n j)
      have hle : (Fin.castAdd n j).castSucc.succ ≤ i.castSucc := by
        change j.val + 1 ≤ m
        omega
      have hq := (hp hle).trans_lt hL
      rw [oyPathTimes_at_internal] at hq
      exact ⟨by simpa only [u,Fin.append_left] using h.1,by simpa only [u,Fin.append_left] using hq⟩
    · intro j l hjl
      simpa only [u,Fin.append_right] using hu.1 ((Fin.natAdd_lt_natAdd_iff m).mpr hjl)
    · intro j
      have h := hu.2 (Fin.natAdd m j)
      have hle : i.succ ≤ (Fin.natAdd m j).castSucc.succ := by
        change m+1 ≤ m+j.val+1
        omega
      have hq := hR.trans_le (hp hle)
      rw [oyPathTimes_at_internal] at hq
      exact ⟨by simpa only [u,Fin.append_right] using hq,by simpa only [u,Fin.append_right] using h.2⟩
  · rintro ⟨hx,hy⟩
    refine ⟨⟨strictMono_append_of_lt x y hx.1 hy.1 fun j l ↦ (hx.2 j).2.trans (hy.2 l).1,?_⟩,?_,?_⟩
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)
      · simpa only [u,Fin.append_left] using
          (show x j ∈ Ioo s t from ⟨(hx.2 j).1,(hx.2 j).2.trans hqt⟩)
      · simpa only [u,Fin.append_right] using
          (show y j ∈ Ioo s t from ⟨hsq.trans (hy.2 j).1,(hy.2 j).2⟩)
    · by_cases hm : m = 0
      · have hi : i.castSucc = 0 := Fin.ext hm
        rw [hi,oyPathTimes_at_zero]
        exact hsq
      · let j : Fin m := ⟨m-1,by omega⟩
        have hi : (Fin.castAdd n j).castSucc.succ = i.castSucc := by
          apply Fin.ext
          change m-1+1 = m
          omega
        rw [← hi,oyPathTimes_at_internal]
        simpa only [u,Fin.append_left] using (hx.2 j).2
    · by_cases hn : n = 0
      · have hi : i.succ = Fin.last (m+n+1) := by
          apply Fin.ext
          change m+1 = m+n+1
          omega
        rw [hi,oyPathTimes_at_last]
        exact hqt
      · let j : Fin n := ⟨0,by omega⟩
        have hi : (Fin.natAdd m j).castSucc.succ = i.succ := by
          apply Fin.ext
          change m+0+1 = m+1
          omega
        rw [← hi,oyPathTimes_at_internal]
        simpa only [u,Fin.append_right] using (hy.2 j).1

private theorem volumeReal_oyOpenCutEvent (m n : ℕ) {s q t : ℝ}
    (hsq : s < q) (hqt : q < t) :
    volume.real (oyOpenCutEvent m n s q t) =
      ((q-s)^m/(m.factorial:ℝ))*((t-q)^n/(n.factorial:ℝ)) := by
  let E : (Fin m → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin (m+n) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) ↦ ℝ) finSumFinEquiv)
  have hE : MeasurePreserving E ((volume : Measure (Fin m → ℝ)).prod volume) volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (m+n) ↦ ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n ↦ ℝ))
  have he (p : (Fin m → ℝ) × (Fin n → ℝ)) : E p = Fin.append p.1 p.2 := by
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Fin.append_left,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    · simp [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Fin.append_right,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  have hp : E ⁻¹' oyOpenCutEvent m n s q t = oyJumpSimplex m s q ×ˢ oyJumpSimplex n q t := by
    ext p
    exact (show E p ∈ oyOpenCutEvent m n s q t ↔ _ by rw [he]; exact append_mem_oyOpenCutEvent hsq hqt p.1 p.2)
  calc
    _ = ((volume : Measure (Fin m → ℝ)).prod volume).real
        (oyJumpSimplex m s q ×ˢ oyJumpSimplex n q t) := by
      rw [measureReal_def,measureReal_def,← hp,← Measure.map_apply hE.measurable
        (measurableSet_oyOpenCutEvent m n s q t),hE.map_eq]
    _ = _ := by rw [measureReal_prod_prod,volumeReal_oyJumpSimplex m hsq.le,volumeReal_oyJumpSimplex n hqt.le]

/-- The normalized bridge occupation coefficient is exactly a binomial
mass with parameter equal to the elapsed fraction of the duration. -/
theorem measureReal_oyJumpLaw_openCut (m n : ℕ) {s q t : ℝ}
    (hsq : s < q) (hqt : q < t) :
    (oyJumpLaw (m+n) s t).real (oyOpenCutEvent m n s q t) =
      ((m+n).choose m:ℝ)*((q-s)/(t-s))^m*((t-q)/(t-s))^n := by
  have hst := hsq.trans hqt
  have hsub : oyOpenCutEvent m n s q t ⊆ oyJumpSimplex (m+n) s t := fun _ hu ↦ hu.1
  rw [oyJumpLaw,measureReal_def,smul_apply,smul_eq_mul,Measure.restrict_apply
    (measurableSet_oyOpenCutEvent m n s q t),inter_eq_left.mpr hsub,ENNReal.toReal_mul,
    ENNReal.toReal_inv,← measureReal_def,← measureReal_def,
    volumeReal_oyJumpSimplex (m+n) hst.le,volumeReal_oyOpenCutEvent m n hsq hqt]
  rw [inv_div,div_pow,div_pow,pow_add]
  have hChoose : ((m+n).choose m:ℝ)*(m.factorial:ℝ)*(n.factorial:ℝ) =
      ((m+n).factorial:ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := m+n) (k := m) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  rw [← hChoose]
  field_simp [(sub_pos.mpr hst).ne']

@[expose] noncomputable def oyWickPathIndicator (β : ℝ) (base k : ℕ) (s t : ℝ)
    (p : (Fin k → ℝ) × (ℝ × ℝ)) : ℝ :=
  β * ∑ i : Fin (k+1), (oySpatialStrip (base+(k-i.val)) ×ˢ
    Ioc (oyPathTimes s t p.1 i.castSucc) (oyPathTimes s t p.1 i.succ)).indicator
      (fun _ ↦ (1:ℝ)) p.2

theorem measurable_oyWickPathIndicator (β : ℝ) (base k : ℕ) (s t : ℝ) :
    Measurable (oyWickPathIndicator β base k s t) := by
  apply Measurable.const_mul
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hC (j : Fin (k+2)) : Measurable (fun u : Fin k → ℝ ↦ oyPathTimes s t u j) :=
    ((continuous_apply _).comp (continuous_oyPathTimes s t)).measurable
  let S : Set ((Fin k → ℝ) × (ℝ × ℝ)) :=
    {p | p.2 ∈ oySpatialStrip (base+(k-i.val)) ×ˢ
      Ioc (oyPathTimes s t p.1 i.castSucc) (oyPathTimes s t p.1 i.succ)}
  have hS : MeasurableSet S :=
    ((measurableSet_oySpatialStrip _).preimage (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt ((hC _).comp measurable_fst) (measurable_snd.comp measurable_snd)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd) ((hC _).comp measurable_fst)))
  convert measurable_const.indicator hS using 1
  funext p
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp,indicator_of_mem (show p.2 ∈ _ from hp)]
  · rw [indicator_of_notMem hp,indicator_of_notMem (show p.2 ∉ _ from hp)]

theorem ae_oyWickPathTest_eq_indicator (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k s t) :
    ⇑(oyWickPathTest β base k (oyPathTimes s t u)) =ᵐ[(volume : Measure (ℝ × ℝ))]
      fun z ↦ oyWickPathIndicator β base k s t (u,z) := by
  let v := oyPathTimes s t u
  let A (j : Fin (k+1)) := oyStripIncrementTest (base+(k-j.val)) (v j.castSucc) (v j.succ)
  have hp : v ∈ lineEnsembleJumpTimes k s t := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  have hU (j : Fin (k+2)) : 0 ≤ v j := hs.trans (hp.2.1 ▸ hp.1 (Fin.zero_le _))
  have hEq (j : Fin (k+1)) :
      oyStripIncrementTest (base+(k-j.val)) 0 (v j.succ)-
        oyStripIncrementTest (base+(k-j.val)) 0 (v j.castSucc) = A j :=
    oyStripIncrementTest_sub _ (hU _) (hp.1 j.castSucc_le_succ)
  have hP : oyWickPathTest β base k v = β • ∑ j, A j := by
    unfold oyWickPathTest
    simp_rw [hEq]
  change ⇑(oyWickPathTest β base k v) =ᵐ[_] _
  rw [hP]
  filter_upwards [Lp.coeFn_smul β (∑ j, A j),Lp.coeFn_fun_finsetSum Finset.univ A,
    ae_all_iff.mpr (fun j : Fin (k+1) ↦
      coeFn_oyStripIncrementTest (base+(k-j.val)) (v j.castSucc) (v j.succ))]
    with z hβ hsum hA
  rw [hβ,Pi.smul_apply,smul_eq_mul,hsum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hA j

private theorem ae_oyWickCoefficient_eq_mean_indicator (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    ⇑(whiteNoiseIntegral.toContinuousLinearMap.adjoint (oyWickPartitionL2 β base k s t)) =ᵐ[
      (volume : Measure (ℝ × ℝ))] fun z ↦
        ∫ u, oyWickPathIndicator β base k s t (u,z) ∂oyJumpLaw k s t := by
  rw [firstWienerCoefficient_oyWickPartitionL2 β base k hs hst]
  have := isProbabilityMeasure_oyJumpLaw k hst
  let F := oyWickPathTest β base k ∘ oyPathTimes (k := k) s t
  let H := oyWickPathIndicator β base k s t
  have hF : StronglyMeasurable F := ((continuous_oyWickPathTest β base k).comp
    (continuous_oyPathTimes s t)).stronglyMeasurable
  have hU : ∀ᵐ u ∂oyJumpLaw k s t, u ∈ oyJumpSimplex k s t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet) _
  have hI : Integrable F (oyJumpLaw k s t) := by
    refine (integrable_const (√((t-s)*β^2))).mono' hF.aestronglyMeasurable (hU.mono fun u hu ↦ ?_)
    change ‖oyWickPathTest β base k (oyPathTimes s t u)‖ ≤ _
    rw [← norm_sq_oyWickPathTest β base k (s := s) (t := t) hs (u := oyPathTimes s t u)
      (oyPathTimes_mem_lineEnsembleJumpTimes hst hu),Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨G,hG,hGF⟩ := exists_measurable_version_of_stronglyMeasurable_L2 hF
  have hEq : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ u ∂oyJumpLaw k s t, G (u,z) = H (u,z) := by
    apply (Measure.ae_ae_comm (p := fun u z ↦ G (u,z) = H (u,z))
      (measurableSet_eq_fun hG (measurable_oyWickPathIndicator β base k s t))).mp
    exact hU.mono fun u hu ↦ (hGF u).trans (ae_oyWickPathTest_eq_indicator β base k hs hst hu)
  refine (coeFn_integral_L2_eq_integral_pointwise hG hGF hI).trans ?_
  exact hEq.mono fun z hz ↦ integral_congr_ae hz

private theorem strip_index_eq_of_mem {i j : ℕ} {x : ℝ} (hi : x ∈ oySpatialStrip i)
    (hj : x ∈ oySpatialStrip j) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    exact (not_lt_of_ge (h'.trans hj.1)) hi.2
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    exact (not_lt_of_ge (h'.trans hi.1)) hj.2

theorem ae_oyPathTimes_ne_of_interior (k : ℕ) {s q t : ℝ} (hsq : s < q) (hqt : q < t) :
    ∀ᵐ u ∂oyJumpLaw k s t, ∀ j, oyPathTimes s t u j ≠ q := by
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  apply ae_all_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [oyPathTimes_at_zero,hsq.ne]
  · refine Fin.lastCases ?_ (fun l ↦ ?_) i
    · rw [Fin.succ_last]
      simp [oyPathTimes_at_last,hqt.ne']
    · simp only [oyPathTimes_at_internal]
      exact Measure.ae_eval_ne (fun _ : Fin k ↦ (volume : Measure ℝ)) l q

private theorem mean_oyWickPathIndicator_eq_binomial (β : ℝ) (base m n : ℕ)
    {s t : ℝ} (z : ℝ × ℝ) (hx : z.1 ∈ oySpatialStrip (base+n))
    (hq : z.2 ∈ Ioo s t) :
    (∫ u, oyWickPathIndicator β base (m+n) s t (u,z) ∂oyJumpLaw (m+n) s t) =
      β*((m+n).choose m:ℝ)*((z.2-s)/(t-s))^m*((t-z.2)/(t-s))^n := by
  let i := oyCutPosition m n
  let S := oyOpenCutEvent m n s z.2 t
  have hU : ∀ᵐ u ∂oyJumpLaw (m+n) s t, u ∈ oyJumpSimplex (m+n) s t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex (m+n) s t).measurableSet) _
  have hEq : (fun u ↦ oyWickPathIndicator β base (m+n) s t (u,z)) =ᵐ[oyJumpLaw (m+n) s t]
      fun u ↦ β * S.indicator (fun _ ↦ (1:ℝ)) u := by
    filter_upwards [hU,ae_oyPathTimes_ne_of_interior (m+n) hq.1 hq.2] with u hu hNo
    unfold oyWickPathIndicator
    rw [Finset.sum_eq_single i]
    · have hIdx : base+(m+n-i.val) = base+n := by dsimp only [i,oyCutPosition]; omega
      rw [hIdx]
      have he : z ∈ oySpatialStrip (base+n) ×ˢ
          Ioc (oyPathTimes s t u i.castSucc) (oyPathTimes s t u i.succ) ↔ u ∈ S := by
        change (z.1 ∈ oySpatialStrip (base+n) ∧
          (oyPathTimes s t u i.castSucc < z.2 ∧ z.2 ≤ oyPathTimes s t u i.succ)) ↔
          (u ∈ oyJumpSimplex (m+n) s t ∧
            oyPathTimes s t u i.castSucc < z.2 ∧ z.2 < oyPathTimes s t u i.succ)
        simp only [hx,true_and,hu]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ h.lt_of_ne (hNo i.succ).symm,fun h ↦ h.le⟩
      by_cases h : u ∈ S
      · rw [indicator_of_mem h,indicator_of_mem (he.mpr h)]
      · rw [indicator_of_notMem h,indicator_of_notMem fun h' ↦ h (he.mp h')]
    · intro j _ hj
      apply indicator_of_notMem
      intro hz
      have hv := strip_index_eq_of_mem hz.1 hx
      have hv' : j.val = i.val := by
        change base+(m+n-j.val) = base+n at hv
        have h := j.isLt
        dsimp only [i,oyCutPosition]
        omega
      exact hj (Fin.ext hv')
    · simp
  rw [integral_congr_ae hEq,integral_const_mul]
  change β * (∫ u, (oyOpenCutEvent m n s z.2 t).indicator (1 : (Fin (m+n) → ℝ) → ℝ) u
    ∂oyJumpLaw (m+n) s t) = _
  rw [integral_indicator_one (measurableSet_oyOpenCutEvent m n s z.2 t),
    measureReal_oyJumpLaw_openCut m n hq.1 hq.2]
  ring

/-- On the occupied line's strip, the first Wiener coefficient is the
inverse-temperature factor times the exact binomial bridge occupation mass. -/
theorem ae_firstWienerCoefficient_oyWickPartitionL2_on_strip (β : ℝ) (base m n : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.1 ∈ oySpatialStrip (base+n) → z.2 ∈ Ioo s t →
      whiteNoiseIntegral.toContinuousLinearMap.adjoint (oyWickPartitionL2 β base (m+n) s t) z =
        β*((m+n).choose m:ℝ)*((z.2-s)/(t-s))^m*((t-z.2)/(t-s))^n := by
  filter_upwards [ae_oyWickCoefficient_eq_mean_indicator β base (m+n) hs hst] with z hEq hx hq
  exact hEq.trans (mean_oyWickPathIndicator_eq_binomial β base m n z hx hq)

/-- The first coefficient is supported on the strips and times the
finite Brownian bridge can visit. -/
theorem ae_firstWienerCoefficient_oyWickPartitionL2_zero_of_outside (β : ℝ) (base k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.2 ∉ Ioc s t ∨ ⌊z.1⌋ < (base:ℤ) ∨
      ((base+k:ℕ):ℤ) < ⌊z.1⌋ →
      whiteNoiseIntegral.toContinuousLinearMap.adjoint (oyWickPartitionL2 β base k s t) z = 0 := by
  filter_upwards [ae_oyWickCoefficient_eq_mean_indicator β base k hs hst] with z hz hout
  rw [hz]
  apply integral_eq_zero_of_ae
  have hU : ∀ᵐ u ∂oyJumpLaw k s t, u ∈ oyJumpSimplex k s t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet) _
  filter_upwards [hU] with u hu
  let p := oyPathTimes s t u
  have hp : p ∈ lineEnsembleJumpTimes k s t := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
  have hZero (j : Fin (k+1)) : (oySpatialStrip (base+(k-j.val)) ×ˢ
      Ioc (oyPathTimes s t u j.castSucc) (oyPathTimes s t u j.succ)).indicator
        (fun _ ↦ (1:ℝ)) z = 0 := by
    apply indicator_of_notMem
    intro hj
    have hL : p 0 ≤ p j.castSucc := hp.1 (Fin.zero_le j.castSucc)
    have hR : p j.succ ≤ p (Fin.last (k+1)) := hp.1 (Fin.le_last j.succ)
    rw [hp.2.1] at hL
    rw [hp.2.2] at hR
    have hTime : z.2 ∈ Ioc s t := ⟨hL.trans_lt hj.2.1,hj.2.2.trans hR⟩
    have hRank : ⌊z.1⌋ = ((base+(k-j.val):ℕ):ℤ) := by
      rw [Int.floor_eq_iff,Int.cast_natCast]
      exact hj.1
    rcases hout with h | h | h
    · exact h hTime
    · rw [hRank] at h
      omega
    · rw [hRank] at h
      omega
  dsimp only [oyWickPathIndicator,Pi.zero_apply]
  rw [Finset.sum_eq_zero (fun j _ ↦ hZero j),mul_zero]

end HalfSpaceKPZ.Polymer
