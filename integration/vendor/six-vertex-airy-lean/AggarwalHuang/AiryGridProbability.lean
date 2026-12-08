import AggarwalHuang.AiryGridErrorBound
import AggarwalHuang.AiryCounting

/-!
# Probability of collisions and upper exits for the rank grid

A selected tuple gives a lower bound on the factorial mass. This
bounds a grid collision or an upper exit in both the finite process
and the Airy marginal.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams LineEnsemble Brownian Dyson Airy
open scoped Topology ENNReal

noncomputable section

def singletonSoftEdgeTimeEquiv (t : ℝ) : Fin (0+1) ≃ ({t} : Finset ℝ) where
  toFun _ := ⟨t, Finset.mem_singleton_self t⟩
  invFun _ := 0
  left_inv i := (Fin.fin_one_eq_zero i).symm
  right_inv z := Subtype.ext (Finset.mem_singleton.mp z.property).symm

theorem singletonSoftEdgeTimeEquiv_strictMono (t : ℝ) :
    StrictMono (fun i => (singletonSoftEdgeTimeEquiv t i).val) := by
  intro i j hij
  exact (hij.ne ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm)).elim

def observeSoftEdgeDysonAt (n : ℕ) (t : ℝ) (p : BridgeFamily n) : Fin n → ℝ :=
  observeSoftEdgeDysonList n (fun _ : Fin 1 => t) p 0

theorem measurable_observeSoftEdgeDysonAt (n : ℕ) (t : ℝ) :
    Measurable (observeSoftEdgeDysonAt n t) :=
  (measurable_pi_apply (0 : Fin 1)).comp (measurable_observeSoftEdgeDysonList _)

def hasKPointsIn {L : Type*} (x : L → ℝ) (S : Set ℝ) (k : ℕ) : Prop :=
  ∃ p : Fin k ↪ L, ∀ j, x (p j) ∈ S

theorem measurableSet_hasKPointsIn {Ω L : Type*} [MeasurableSpace Ω] [Countable L]
    {X : Ω → L → ℝ} (hX : ∀ i, Measurable (fun ω => X ω i)) {S : Set ℝ}
    (hS : MeasurableSet S) (k : ℕ) : MeasurableSet {ω | hasKPointsIn (X ω) S k} := by
  letI : Countable (Fin k ↪ L) := Function.Embedding.coe_injective.countable
  rw [show {ω | hasKPointsIn (X ω) S k} =
    ⋃ p : Fin k ↪ L, ⋂ j, {ω | X ω (p j) ∈ S} by ext ω; simp [hasKPointsIn]]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iInter fun j => hX (p j) hS

def rankGridBad {L : Type*} (x : L → ℝ) (a : ℝ) (d : ℕ) : Prop :=
  hasKPointsIn x (Ioi (a+((d:ℝ)+1))) 1 ∨
    ∃ i : Fin (AiryCells.cellCount d), hasKPointsIn x (AiryCells.cell a d i) 2

theorem measurableSet_rankGridBad {Ω L : Type*} [MeasurableSpace Ω] [Countable L]
    {X : Ω → L → ℝ} (hX : ∀ i, Measurable (fun ω => X ω i)) (a : ℝ) (d : ℕ) :
    MeasurableSet {ω | rankGridBad (X ω) a d} := by
  rw [show {ω | rankGridBad (X ω) a d} =
    {ω | hasKPointsIn (X ω) (Ioi (a+((d:ℝ)+1))) 1} ∪
      ⋃ i : Fin (AiryCells.cellCount d), {ω | hasKPointsIn (X ω) (AiryCells.cell a d i) 2} by
    ext ω
    simp [rankGridBad]]
  exact (measurableSet_hasKPointsIn hX measurableSet_Ioi _).union
    (MeasurableSet.iUnion fun i => measurableSet_hasKPointsIn hX (AiryCells.measurableSet_cell a d i) _)

theorem rankGridGood_upper {L : Type*} {x : L → ℝ} {a : ℝ} {d : ℕ}
    (h : ¬rankGridBad x a d) (i : L) : x i ≤ a+((d:ℝ)+1) := by
  by_contra! hi
  exact h (Or.inl ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => hi⟩)

theorem rankGridGood_unique {L : Type*} {x : L → ℝ} {a : ℝ} {d : ℕ}
    (h : ¬rankGridBad x a d) (k : Fin (AiryCells.cellCount d))
    {i j : L} (hi : x i ∈ AiryCells.cell a d k) (hj : x j ∈ AiryCells.cell a d k) : i = j := by
  by_contra hij
  let z : Fin 2 → L := ![i,j]
  have hInj : Function.Injective z := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [z, Ne.symm hij]
  exact h (Or.inr ⟨k,⟨z,hInj⟩,by intro u; fin_cases u <;> assumption⟩)

private theorem measureReal_le_integral_tupleMass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {F : Ω → ℝ≥0∞} (hInt : Integrable (fun ω => (F ω).toReal) μ)
    (hFin : ∀ᵐ ω ∂μ, F ω < ∞) (hOne : ∀ ω ∈ E, 1 ≤ F ω) :
    μ.real E ≤ ∫ ω, (F ω).toReal ∂μ := by
  have hF : μ.real E = ∫ ω, E.indicator (fun _ => (1:ℝ)) ω ∂μ := by
    rw [integral_indicator hE, setIntegral_const]
    simp
  rw [hF]
  refine integral_mono_ae ((integrable_const _).indicator hE) hInt ?_
  filter_upwards [hFin] with ω hω
  by_cases hmem : ω ∈ E
  · rw [indicator_of_mem hmem]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hω.ne (hOne ω hmem)
  · rw [indicator_of_notMem hmem]
    exact ENNReal.toReal_nonneg

set_option maxHeartbeats 600000 in
theorem measureReal_finite_hasKPointsIn_le {n : ℕ} (hn : 0 < n) (t : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (hermitianBridgeFamilyMeasure n).real {p | hasKPointsIn (observeSoftEdgeDysonAt n t p) S k} ≤
      finiteHermiteRegionIntegral ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) S) n k := by
  let T : Finset ℝ := {t}
  let e := singletonSoftEdgeTimeEquiv t
  let A := verticalRegion T S
  have hA : MeasurableSet A := measurableSet_verticalRegion T hS
  let O := observeSoftEdgeDysonList n (fun i => (e i).val)
  let F (p : BridgeFamily n) := softEdgeTupleMass e (regionTupleTest T A k) (O p)
  have hInt := integral_softEdgeTupleMass_region hn e (singletonSoftEdgeTimeEquiv_strictMono t) hA k
  change Integrable (fun p => (F p).toReal) _ ∧ (∫ p, (F p).toReal ∂_) = _ at hInt
  rw [← hInt.2]
  apply measureReal_le_integral_tupleMass
    (measurableSet_hasKPointsIn
      (fun j => (measurable_pi_apply j).comp (measurable_observeSoftEdgeDysonAt n t)) hS k) hInt.1
  · exact ae_of_all _ fun p => by
      unfold F
      rw [softEdgeTupleMass_region_eq_descFactorial]
      exact ENNReal.natCast_lt_top _
  · intro p hp
    obtain ⟨z,hz⟩ := hp
    let w : Fin k ↪ (Fin (0+1) × Fin n) :=
      ⟨fun j => (0,z j),fun _ _ he => z.injective (congrArg Prod.snd he)⟩
    unfold F softEdgeTupleMass
    have hMem : (fun i => (e (w i).1,O p (w i).1 (w i).2)) ∈ Set.univ.pi (fun _ : Fin k => A) :=
      fun j _ => hz j
    have hTerm : regionTupleTest T A k (fun i => (e (w i).1,O p (w i).1 (w i).2)) = 1 :=
      indicator_of_mem hMem _
    let g (q : Fin k ↪ (Fin (0+1) × Fin n)) :=
      regionTupleTest T A k (fun i => (e (q i).1,O p (q i).1 (q i).2))
    change 1 ≤ ∑ q, g q
    have h : g w = 1 := hTerm
    rw [← h]
    exact Finset.single_le_sum (f := g) (fun _ _ => zero_le) (Finset.mem_univ w)

private theorem measureReal_airy_hasKPointsIn_le {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {a : ℝ} (hLower : ∀ x ∈ S, a ≤ x) (k : ℕ) :
    μ.real {L | hasKPointsIn (fun i => L i t) S k} ≤
      regionCorrelationIntegral ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) S) k := by
  letI : IsProbabilityMeasure μ := hμ.1
  let T : Finset ℝ := {t}
  let A := verticalRegion T S
  have hA : MeasurableSet A := measurableSet_verticalRegion T hS
  have hAbove : ∀ z ∈ A, a ≤ z.2 := fun z hz => hLower z.2 hz
  let F := tupleMass T A k
  have hMeas : Measurable F :=
    measurable_sumDistinctPoints T k (measurable_regionTupleTest T A hA k)
  obtain ⟨C, _, hM⟩ := integral_tupleMass_lt_top hμ T A hA a hAbove
  have hFin : (∫⁻ L, F L ∂μ) < ∞ := (hM k).trans_lt ENNReal.ofReal_lt_top
  have hFinAE := ae_lt_top hMeas hFin.ne
  have hInt := integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hFin.ne
  rw [← integral_tupleMass_eq_correlation hμ T A hA k hFinAE]
  apply measureReal_le_integral_tupleMass
    (measurableSet_hasKPointsIn (fun i => measurable_eval i t) hS k) hInt hFinAE
  intro L hL
  obtain ⟨z,hz⟩ := hL
  let w (j : Fin k) : T × ℕ := (⟨t,Finset.mem_singleton_self t⟩,z j)
  have hInj : Function.Injective w := fun _ _ he => z.injective (congrArg Prod.snd he)
  have hMem : (fun i => ((w i).1,L (w i).2 (w i).1.val)) ∈ Set.univ.pi (fun _ : Fin k => A) :=
    fun j _ => hz j
  have hTerm : regionTupleTest T A k (fun i => ((w i).1,L (w i).2 (w i).1.val)) = 1 :=
    indicator_of_mem hMem _
  have hLe := ENNReal.le_tsum (f := fun y : Fin k → T × ℕ =>
    if Function.Injective y then regionTupleTest T A k (fun i => ((y i).1,L (y i).2 (y i).1.val)) else 0) w
  simpa only [if_pos hInj,hTerm,F,tupleMass,sumDistinctPoints] using hLe

def airyRankGridError (t a : ℝ) (d : ℕ) : ℝ :=
  regionCorrelationIntegral ({t} : Finset ℝ)
    (verticalRegion ({t} : Finset ℝ) (Ioi (a+((d:ℝ)+1)))) 1 +
  ∑ i : Fin (AiryCells.cellCount d), regionCorrelationIntegral ({t} : Finset ℝ)
    (verticalRegion ({t} : Finset ℝ) (AiryCells.cell a d i)) 2

def finiteRankGridError (n : ℕ) (t a : ℝ) (d : ℕ) : ℝ :=
  finiteHermiteRegionIntegral ({t} : Finset ℝ)
    (verticalRegion ({t} : Finset ℝ) (Ioi (a+((d:ℝ)+1)))) n 1 +
  ∑ i : Fin (AiryCells.cellCount d), finiteHermiteRegionIntegral ({t} : Finset ℝ)
    (verticalRegion ({t} : Finset ℝ) (AiryCells.cell a d i)) n 2

theorem measureReal_rankGridBad_le {Ω L : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → L → ℝ} (a : ℝ) (d : ℕ)
    {B : ℝ} {C : Fin (AiryCells.cellCount d) → ℝ}
    (hB : μ.real {ω | hasKPointsIn (X ω) (Ioi (a+((d:ℝ)+1))) 1} ≤ B)
    (hC : ∀ i, μ.real {ω | hasKPointsIn (X ω) (AiryCells.cell a d i) 2} ≤ C i) :
    μ.real {ω | rankGridBad (X ω) a d} ≤ B + ∑ i, C i := by
  let E (i : Fin (AiryCells.cellCount d)) := {ω | hasKPointsIn (X ω) (AiryCells.cell a d i) 2}
  rw [show {ω | rankGridBad (X ω) a d} =
    {ω | hasKPointsIn (X ω) (Ioi (a+((d:ℝ)+1))) 1} ∪ ⋃ i, E i by
    ext ω
    simp [rankGridBad,E]]
  exact (measureReal_union_le _ _).trans (add_le_add hB
    ((measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum fun i _ => hC i)))

theorem measureReal_finite_rankGridBad_le {n : ℕ} (hn : 0 < n) (t a : ℝ) (d : ℕ) :
    (hermitianBridgeFamilyMeasure n).real {p | rankGridBad (observeSoftEdgeDysonAt n t p) a d} ≤
      finiteRankGridError n t a d :=
  measureReal_rankGridBad_le a d
    (measureReal_finite_hasKPointsIn_le hn t measurableSet_Ioi 1)
    (fun i => measureReal_finite_hasKPointsIn_le hn t (AiryCells.measurableSet_cell a d i) 2)

theorem measureReal_airy_rankGridBad_le {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t a : ℝ) (d : ℕ) :
    μ.real {L | rankGridBad (fun i => L i t) a d} ≤ airyRankGridError t a d := by
  letI : IsProbabilityMeasure μ := hμ.1
  exact measureReal_rankGridBad_le a d
    (measureReal_airy_hasKPointsIn_le hμ t measurableSet_Ioi
      (a := a+((d:ℝ)+1)) (fun _ h => h.le) 1)
    (fun i => measureReal_airy_hasKPointsIn_le hμ t (AiryCells.measurableSet_cell a d i)
      (a := a) (fun _ h => (AiryCells.cell_subset_halfLine a d i h).le) 2)

theorem tendsto_airyRankGridError_zero (t a : ℝ) :
    Tendsto (airyRankGridError t a) atTop (𝓝 0) := by
  unfold airyRankGridError
  simpa only [add_zero] using
    (tendsto_airyGridUpper_first_zero t a).add (tendsto_airyGridSecond_sum_zero t a)

theorem tendsto_finiteHermiteRegionIntegral {T : Finset ℝ} {A : Set (T × ℝ)}
    (hA : MeasurableSet A) {a : ℝ} (hAbove : ∀ z ∈ A, a ≤ z.2) (k : ℕ) :
    Tendsto (fun n : ℕ => finiteHermiteRegionIntegral T A n k) atTop
      (𝓝 (regionCorrelationIntegral T A k)) := by
  apply ((rescaledHermiteRegionIntegral_L1_limit hA hAbove).1 k).congr'
  filter_upwards [eventually_ge_atTop k] with n hk
  simp [finiteHermiteRegionIntegral,rescaledHermiteRegionIntegral,
    finiteHermiteCorrelationDensity_eq_of_le T hk]

theorem tendsto_finiteRankGridError (t a : ℝ) (d : ℕ) :
    Tendsto (fun n => finiteRankGridError n t a d) atTop (𝓝 (airyRankGridError t a d)) := by
  unfold finiteRankGridError airyRankGridError
  refine (tendsto_finiteHermiteRegionIntegral (measurableSet_verticalRegion _ measurableSet_Ioi)
    (a := a+((d:ℝ)+1)) (fun _ hz => (show a+((d:ℝ)+1) < _ from hz).le) 1).add ?_
  apply tendsto_finsetSum
  intro i _
  exact tendsto_finiteHermiteRegionIntegral
    (measurableSet_verticalRegion _ (AiryCells.measurableSet_cell a d i))
    (a := a) (fun _ hz => (AiryCells.cell_subset_halfLine a d i hz).le) 2

end

end AggarwalHuang
