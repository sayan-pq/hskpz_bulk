module

public import HalfSpaceKPZ.Polymer.LandscapeNeighborCouplingIdentification
public import HalfSpaceKPZ.Polymer.LandscapeNeighborWeakBracket
public import HalfSpaceKPZ.Polymer.OConnellYorContinuumNeighborBrackets
public import HalfSpaceKPZ.Polymer.OConnellYorEntranceTemperatureLimit
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
public import HalfSpaceKPZ.Polymer.KPZRankedLargeDuration
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # From continuum positive-temperature comparisons to the geometric gap law -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The ambient configuration consists of the ranked curve sequence and
its coupled unit sheet. -/
abbrev LandscapeNeighborConfiguration := (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)

private theorem measurableSet_neighbor_imp {α : Type*} [MeasurableSpace α]
    {p q : α → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  have he : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff,imp_iff_not_or]
  rw [he]
  exact hp.compl.union hq

/-- The normalized positive-temperature endpoint increment of a finite block. -/
@[expose] def landscapeWarmBlockIncrement (γ : ℝ) (f : ℕ → C(ℝ,ℝ)) (k : ℕ)
    (r y z : ℝ) : ℝ := (log (oyPartition γ f 0 k r z)-log (oyPartition γ f 0 k r y))/γ

private theorem continuous_landscapeWarmBlockIncrement (γ : ℝ) (k : ℕ) {r y z : ℝ}
    (hy : r < y) (hz : r < z) : Continuous (fun f ↦ landscapeWarmBlockIncrement γ f k r y z) := by
  have h (u : ℝ) (hu : r < u) : Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ log (oyPartition γ f 0 k r u)) := by
    apply ((continuous_oyPartition 0 k).comp (f := fun f ↦ (γ,f,(r,u))) (by fun_prop)).log
    exact fun f ↦ (oyPartition_pos γ f 0 k hu).ne'
  exact ((h z hz).sub (h y hy)).div_const γ

private theorem tendsto_landscapeWarmBlockIncrement {ι : Type*} {L : Filter ι}
    {γ : ι → ℝ} (hγ : Tendsto γ L atTop) {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)}
    (hF : Tendsto F L (𝓝 f)) (k : ℕ) {r y z : ℝ} (hy : r < y) (hz : r < z) :
    Tendsto (fun i ↦ landscapeWarmBlockIncrement (γ i) (F i) k r y z) L
      (𝓝 (lineEnsembleLastPassage f 0 k r z-lineEnsembleLastPassage f 0 k r y)) := by
  simpa only [landscapeWarmBlockIncrement,sub_div] using
    (tendsto_oyPartition_zeroTemperature_of_tendsto_lines hF hγ 0 k hz).sub
    (tendsto_oyPartition_zeroTemperature_of_tendsto_lines hF hγ 0 k hy)

/-- The warm bracket on the increment readouts of a joint sequence law. -/
def LandscapeWarmNeighborGapBracketLaw (μs : ℕ → ProbabilityMeasure LandscapeNeighborConfiguration)
    (γ : ℕ → ℝ) : Prop :=
  ∀ a x b : {q : ℚ // 0 < q}, a.val < x.val → x.val < b.val →
    ∀ w y z v : ℚ, w < y → y ≤ z → z < v → ∀ᶠ k : ℕ in atTop,
      ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ → ∀ᵐ p ∂(μs n).toMeasure,
        let r₁ := airySheetLastPassageStart a.val k
        let r₂ := airySheetLastPassageStart b.val k
        let D := landscapeRowIncrement p.2 x.val
        let P := landscapeWarmBlockIncrement (γ n) p.1 k
        P r₁ w y < D w y-δ → D z v < P r₂ z v-δ →
          P r₁ y z+log (1-exp (-γ n*δ))/γ n ≤ D y z ∧
            D y z ≤ P r₂ y z-log (1-exp (-γ n*δ))/γ n

set_option maxHeartbeats 600000 in
/-- At every fixed depth, the warm brackets pass to the exact limiting
conditional last-passage inequalities for any joint weak limit. -/
theorem landscapeNeighborGapBracketLaw_of_warm {μ : ProbabilityMeasure LandscapeNeighborConfiguration}
    {μs : ℕ → ProbabilityMeasure LandscapeNeighborConfiguration} (hμ : Tendsto μs atTop (𝓝 μ))
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop) (hWarm : LandscapeWarmNeighborGapBracketLaw μs γ) :
    LandscapeNeighborGapBracketLaw μ.toMeasure Prod.fst Prod.snd := by
  intro a x b hax hxb w y z v hw hy hz
  have ha : 0 < (a.val:ℝ) := by exact_mod_cast a.property
  have hb : 0 < (b.val:ℝ) := by exact_mod_cast b.property
  filter_upwards [hWarm a x b hax hxb w y z v hw hy hz,
    (tendsto_airySheetLastPassageStart_atBot ha).eventually_lt_atBot (w:ℝ),
    (tendsto_airySheetLastPassageStart_atBot hb).eventually_lt_atBot (y:ℝ)] with k hK hr₁ hr₂
  let r₁ := airySheetLastPassageStart a.val k
  let r₂ := airySheetLastPassageStart b.val k
  let D (p : LandscapeNeighborConfiguration) (u u' : ℝ) := landscapeRowIncrement p.2 x.val u u'
  let S (n : ℕ) (p : LandscapeNeighborConfiguration) (r u u' : ℝ) := landscapeWarmBlockIncrement (γ n) p.1 k r u u'
  let L (p : LandscapeNeighborConfiguration) (r u u' : ℝ) := lineEnsembleLastPassage p.1 0 k r u'-lineEnsembleLastPassage p.1 0 k r u
  let W (n : ℕ) (p : LandscapeNeighborConfiguration) : ℝ × ℝ × ℝ × ℝ × ℝ :=
    (D p w y-S n p r₁ w y,S n p r₂ z v-D p z v,S n p r₁ y z,D p y z,S n p r₂ y z)
  let W₀ (p : LandscapeNeighborConfiguration) : ℝ × ℝ × ℝ × ℝ × ℝ :=
    (D p w y-L p r₁ w y,L p r₂ z v-D p z v,L p r₁ y z,D p y z,L p r₂ y z)
  have hwy : (w:ℝ) ≤ y := by exact_mod_cast hw.le
  have hyz : (y:ℝ) ≤ z := by exact_mod_cast hy
  have hzv : (z:ℝ) ≤ v := by exact_mod_cast hz.le
  have hD (u u' : ℝ) : Continuous (fun p ↦ D p u u') :=
    (continuous_snd.eval_const ((x.val:ℝ),u')).sub (continuous_snd.eval_const ((x.val:ℝ),u))
  have hL (r u u' : ℝ) : Continuous (fun p ↦ L p r u u') :=
    ((continuous_lineEnsembleLastPassage 0 k).comp
      (f := fun p : LandscapeNeighborConfiguration ↦ (p.1,(r,u'))) (by fun_prop)).sub
      ((continuous_lineEnsembleLastPassage 0 k).comp
        (f := fun p : LandscapeNeighborConfiguration ↦ (p.1,(r,u))) (by fun_prop))
  have hS (n : ℕ) {r u u' : ℝ} (hu : r < u) (hu' : r < u') : Continuous (fun p ↦ S n p r u u') :=
    (continuous_landscapeWarmBlockIncrement (γ n) k hu hu').comp continuous_fst
  have hRc : r₁ < (y:ℝ) := hr₁.trans_le hwy
  have hVc : r₂ < (z:ℝ) := hr₂.trans_le hyz
  have hCont (n : ℕ) : Continuous (W n) :=
    ((hD w y).sub (hS n hr₁ hRc)).prodMk (((hS n hVc (hVc.trans_le hzv)).sub (hD z v)).prodMk
      ((hS n hRc (hRc.trans_le hyz)).prodMk ((hD y z).prodMk (hS n hr₂ hVc))))
  have hCont₀ : Continuous W₀ :=
    ((hD w y).sub (hL r₁ w y)).prodMk (((hL r₂ z v).sub (hD z v)).prodMk
      ((hL r₁ y z).prodMk ((hD y z).prodMk (hL r₂ y z))))
  have hVary (p : LandscapeNeighborConfiguration) :
      Tendsto (fun q : ℕ × LandscapeNeighborConfiguration ↦ W q.1 q.2) (atTop ×ˢ 𝓝 p) (𝓝 (W₀ p)) := by
    have hD' (u u' : ℝ) := (hD u u').continuousAt.tendsto.comp (tendsto_snd :
      Tendsto (Prod.snd : ℕ × LandscapeNeighborConfiguration → _) (atTop ×ˢ 𝓝 p) (𝓝 p))
    have hS' {r u u' : ℝ} (hu : r < u) (hu' : r < u') :
        Tendsto (fun q : ℕ × LandscapeNeighborConfiguration ↦ S q.1 q.2 r u u')
          (atTop ×ˢ 𝓝 p) (𝓝 (L p r u u')) :=
      tendsto_landscapeWarmBlockIncrement (hγ.comp tendsto_fst)
        (continuous_fst.continuousAt.tendsto.comp tendsto_snd) k hu hu'
    exact ((hD' w y).sub (hS' hr₁ hRc)).prodMk_nhds
      (((hS' hVc (hVc.trans_le hzv)).sub (hD' z v)).prodMk_nhds
        ((hS' hRc (hRc.trans_le hyz)).prodMk_nhds ((hD' y z).prodMk_nhds (hS' hr₂ hVc))))
  let M (n : ℕ) := (μs n).map (W n)
  let M₀ := μ.map W₀
  have hMap : Tendsto M atTop (𝓝 M₀) :=
    tendsto_probabilityMeasure_map_of_ae_varying_continuous hμ W W₀ (fun n ↦ (hCont n).measurable)
      hCont₀.measurable (ae_of_all _ hVary)
  let g₁ (p : ℝ × ℝ × ℝ × ℝ × ℝ) := p.1
  let g₂ (p : ℝ × ℝ × ℝ × ℝ × ℝ) := p.2.1
  let lo (p : ℝ × ℝ × ℝ × ℝ × ℝ) := p.2.2.1
  let mid (p : ℝ × ℝ × ℝ × ℝ × ℝ) := p.2.2.2.1
  let hi (p : ℝ × ℝ × ℝ × ℝ × ℝ) := p.2.2.2.2
  have c₁ : Continuous g₁ := by unfold g₁; fun_prop
  have c₂ : Continuous g₂ := by unfold g₂; fun_prop
  have cl : Continuous lo := by unfold lo; fun_prop
  have cm : Continuous mid := by unfold mid; fun_prop
  have cu : Continuous hi := by unfold hi; fun_prop
  let E (n : ℕ) (δ : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
    δ < g₁ p → δ < g₂ p → lo p+log (1-exp (-γ n*δ))/γ n ≤ mid p ∧
      mid p ≤ hi p-log (1-exp (-γ n*δ))/γ n
  have hE (n : ℕ) (δ : ℝ) : MeasurableSet {p | E n δ p} :=
    measurableSet_neighbor_imp (measurableSet_lt measurable_const c₁.measurable)
      (measurableSet_neighbor_imp (measurableSet_lt measurable_const c₂.measurable)
        ((measurableSet_le (cl.measurable.add measurable_const) cm.measurable).inter
          (measurableSet_le cm.measurable (cu.measurable.sub measurable_const))))
  have hApp (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ᵐ p ∂(M n).toMeasure, E n δ p := by
    filter_upwards [hK] with n hn
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (hCont n).measurable.aemeasurable (hE n δ)).mpr
    filter_upwards [hn δ hδ] with p hp
    change δ < D p w y-S n p r₁ w y → δ < S n p r₂ z v-D p z v → _
    intro h₁ h₂
    exact hp (by linarith only [h₁]) (by linarith only [h₂])
  have hBracket := ae_neighbor_bracket_of_weakLimit_of_log_mass hMap g₁ g₂ lo mid hi c₁ c₂ cl cm cu hγ hApp
  have hMeas : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ × ℝ | (0:ℝ) < g₁ p → 0 < g₂ p → lo p ≤ mid p ∧ mid p ≤ hi p} :=
    measurableSet_neighbor_imp (measurableSet_lt measurable_const c₁.measurable)
      (measurableSet_neighbor_imp (measurableSet_lt measurable_const c₂.measurable)
        ((measurableSet_le cl.measurable cm.measurable).inter (measurableSet_le cm.measurable cu.measurable)))
  rw [ProbabilityMeasure.toMeasure_map] at hBracket
  have hOut := (ae_map_iff hCont₀.measurable.aemeasurable hMeas).mp hBracket
  filter_upwards [hOut] with p hp h₁ h₂
  exact hp (sub_pos.mpr h₁) (sub_pos.mpr h₂)

/-- The actual joint ranked and unit-sheet law at a fixed physical duration. -/
@[expose] def landscapeSHEAndRankedProbabilityLaw {t : ℝ} {ht : 0 < t} (G : OYGaussianRankedPathVersion t ht)
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : Measurable Y) : ProbabilityMeasure LandscapeNeighborConfiguration :=
  ⟨whiteNoiseLaw.map (fun ω ↦ (oyLargeDurationRankedPaths G ω,Y ω)),
    (Measure.isProbabilityMeasure_map_iff ((measurable_oyLargeDurationRankedPaths G).prodMk mY).aemeasurable).mpr
      inferInstance⟩

/-- The exact unit-sheet increment is the physical-time log-kernel
increment divided by the landscape scale. -/
theorem landscapeSHEHeight_unit_rowIncrement (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {t : ℝ} (ht : 0 < t) (x u v : ℝ) (ω : NoiseTests → ℝ) :
    landscapeSHEHeight F ht ⟨((x,0),(v,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω-
      landscapeSHEHeight F ht ⟨((x,0),(u,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω =
      (log (F.kernel ⟨((landscapeSHESpatialScale t*x,0),(landscapeSHESpatialScale t*v,t)),
        mem_univ _,mem_univ _,ht⟩ ω)-
       log (F.kernel ⟨((landscapeSHESpatialScale t*x,0),(landscapeSHESpatialScale t*u,t)),
        mem_univ _,mem_univ _,ht⟩ ω))/landscapeSHEInverseTemperature t := by
  have h (z : ℝ) : bulkRescaledEndpoints ht 0 ⟨((x,0),(z,1)),mem_univ _,mem_univ _,zero_lt_one⟩ =
      ⟨((landscapeSHESpatialScale t*x,0),(landscapeSHESpatialScale t*z,t)),mem_univ _,mem_univ _,ht⟩ := by
    apply Subtype.ext
    simp only [bulkRescaledEndpoints,bulkRescaledPosition,landscapeSHESpatialScale,mul_zero,zero_add,mul_one]
    rw [mul_comm ((2:ℝ)^(1/3:ℝ)) (t^(2/3:ℝ)),mul_assoc,mul_assoc]
  rw [landscapeSHEHeight,landscapeSHEHeight,h u,h v,←sub_div]
  ring

private theorem airySheetLastPassageStart_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    airySheetLastPassageStart a k ≤ airySheetLastPassageStart b k := by
  unfold airySheetLastPassageStart
  apply neg_le_neg (sqrt_le_sqrt _)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos two_pos ha)
    (mul_le_mul_of_nonneg_left hab zero_le_two)

/-- The actual continuum common-noise ranked ensemble and SHE sheet obey
the warm comparison at every sufficiently large fixed rank depth. -/
theorem landscapeWarmNeighborGapBracketLaw_actual (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n,0 < T n) (G : ∀ n,OYGaussianRankedPathVersion (T n) (hT n))
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n,Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ p : ℝ × ℝ, Y n ω p = landscapeSHEHeight F (hT n)
      ⟨((p.1,0),(p.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) :
    LandscapeWarmNeighborGapBracketLaw (fun n ↦ landscapeSHEAndRankedProbabilityLaw (G n) (Y n) (mY n))
      (fun n ↦ landscapeSHEInverseTemperature (T n)) := by
  intro a x b hax hxb w y z v hw hy hz
  have ha : 0 < (a.val:ℝ) := by exact_mod_cast a.property
  have hb : 0 < (b.val:ℝ) := by exact_mod_cast b.property
  have hx : 0 < (x.val:ℝ) := by exact_mod_cast x.property
  filter_upwards [(tendsto_airySheetLastPassageStart_atBot ha).eventually_lt_atBot (w:ℝ),
    (tendsto_airySheetLastPassageStart_atBot hb).eventually_lt_atBot (y:ℝ)] with k hk₁ hk₂
  let r₁ := airySheetLastPassageStart a.val k
  let r₂ := airySheetLastPassageStart b.val k
  have hr : r₁ ≤ r₂ := airySheetLastPassageStart_mono ha (by exact_mod_cast (hax.trans hxb).le) k
  have hwy : (w:ℝ) ≤ y := by exact_mod_cast hw.le
  have hyz : (y:ℝ) ≤ z := by exact_mod_cast hy
  have hzv : (z:ℝ) ≤ v := by exact_mod_cast hz.le
  refine Eventually.of_forall fun n δ hδ ↦ ?_
  let γ := landscapeSHEInverseTemperature (T n)
  let κ := landscapeSHESpatialScale (T n)
  let D (p : LandscapeNeighborConfiguration) (u u' : ℝ) := landscapeRowIncrement p.2 x.val u u'
  let S (p : LandscapeNeighborConfiguration) (r u u' : ℝ) := landscapeWarmBlockIncrement γ p.1 k r u u'
  let e := log (1-exp (-γ*δ))/γ
  let E (p : LandscapeNeighborConfiguration) : Prop := S p r₁ w y < D p w y-δ →
    D p z v < S p r₂ z v-δ → S p r₁ y z+e ≤ D p y z ∧ D p y z ≤ S p r₂ y z-e
  let U (ω : NoiseTests → ℝ) : LandscapeNeighborConfiguration := (oyLargeDurationRankedPaths (G n) ω,Y n ω)
  have hU : Measurable U := (measurable_oyLargeDurationRankedPaths (G n)).prodMk (mY n)
  have hD (u u' : ℝ) : Measurable (fun p ↦ D p u u') :=
    ((continuous_snd.eval_const _).sub (continuous_snd.eval_const _)).measurable
  have hS {r u u' : ℝ} (hu : r < u) (hu' : r < u') : Measurable (fun p ↦ S p r u u') :=
    ((continuous_landscapeWarmBlockIncrement γ k hu hu').comp continuous_fst).measurable
  have hRc : r₁ < (y:ℝ) := hk₁.trans_le hwy
  have hVc : r₂ < (z:ℝ) := hk₂.trans_le hyz
  have hE : MeasurableSet {p | E p} :=
    measurableSet_neighbor_imp (measurableSet_lt (hS hk₁ hRc) ((hD w y).sub measurable_const))
      (measurableSet_neighbor_imp (measurableSet_lt (hD z v) ((hS hVc (hVc.trans_le hzv)).sub measurable_const))
        ((measurableSet_le ((hS hRc (hRc.trans_le hyz)).add measurable_const) (hD y z)).inter
          (measurableSet_le (hD y z) ((hS hk₂ hVc).sub measurable_const))))
  change ∀ᵐ p ∂whiteNoiseLaw.map U, E p
  apply (ae_map_iff hU.aemeasurable hE).mpr
  filter_upwards [hY n,ae_oyContinuumRankedPath_neighbor_brackets (hT n) (landscapeSHESpatialScale_pos (hT n))
    (landscapeSHEInverseTemperature_pos (hT n)) hx (T n/24) k hr hk₁ hk₂ hwy hyz hzv F (G n)] with ω hω hG
  have hRow (i j : ℝ) : D (U ω) i j =
      (log (F.kernel ⟨((κ*x.val,0),(κ*j,T n)),mem_univ _,mem_univ _,hT n⟩ ω)-
        log (F.kernel ⟨((κ*x.val,0),(κ*i,T n)),mem_univ _,mem_univ _,hT n⟩ ω))/γ := by
    change Y n ω (x.val,j)-Y n ω (x.val,i) = _
    rw [hω,hω]
    exact landscapeSHEHeight_unit_rowIncrement F (hT n) x.val i j ω
  unfold E
  rw [hRow w y,hRow z v,hRow y z]
  exact hG δ hδ

/-- Every joint weak limit of the actual coupled sequence has the
conditional neighboring bracket of the geometric sheet identification. -/
theorem landscapeNeighborGapBracketLaw_actual_of_weakLimit (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (T : ℕ → ℝ) (hT : ∀ n,0 < T n) (hScale : Tendsto T atTop atTop)
    (G : ∀ n,OYGaussianRankedPathVersion (T n) (hT n))
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n,Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ p : ℝ × ℝ, Y n ω p = landscapeSHEHeight F (hT n)
      ⟨((p.1,0),(p.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    {μ : ProbabilityMeasure LandscapeNeighborConfiguration}
    (hμ : Tendsto (fun n ↦ landscapeSHEAndRankedProbabilityLaw (G n) (Y n) (mY n)) atTop (𝓝 μ)) :
    LandscapeNeighborGapBracketLaw μ.toMeasure Prod.fst Prod.snd :=
  landscapeNeighborGapBracketLaw_of_warm hμ (tendsto_landscapeSHEInverseTemperature.comp hScale)
    (landscapeWarmNeighborGapBracketLaw_actual F T hT G Y mY hY)

end HalfSpaceKPZ.Polymer
