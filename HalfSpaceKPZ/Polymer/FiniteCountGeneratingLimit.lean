module

public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingTightness
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Data.Pi.Interval

/-! # Construction of a joint count law from its limiting generating function -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_countSum_tail_real {k : ℕ} (μ : Measure (Fin k → ℕ))
    [IsProbabilityMeasure μ] :
    Tendsto (fun N : ℕ ↦ μ.real {x | N ≤ ∑ i, x i}) atTop (𝓝 0) := by
  let A (N : ℕ) := {x : Fin k → ℕ | ∑ i, x i < N}
  have mA (N : ℕ) : MeasurableSet (A N) := (Set.to_countable (A N)).measurableSet
  have hA : Monotone A := fun m n h x hx ↦ lt_of_lt_of_le hx h
  have hU : (⋃ N, A N) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨(∑ i, x i)+1, Nat.lt_succ_self _⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hA
  rw [hU] at h
  have h' := (ENNReal.continuousAt_toReal (measure_ne_top μ univ)).tendsto.comp h
  have hOne : Tendsto (fun N ↦ μ.real (A N)) atTop (𝓝 1) := by
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,Function.comp_def] using h'
  have he (N : ℕ) : μ.real {x | N ≤ ∑ i, x i} = 1-μ.real (A N) := by
    have hS : {x : Fin k → ℕ | N ≤ ∑ i, x i} = (A N)ᶜ := by
      ext x
      simp [A,not_lt]
    rw [hS,Measure.real,Measure.real,measure_compl (mA N) (measure_ne_top μ _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top μ univ),measure_univ,ENNReal.toReal_one]
  exact (by simpa only [sub_self] using hOne.const_sub 1 :
    Tendsto (fun N ↦ 1-μ.real (A N)) atTop (𝓝 0)).congr fun N ↦ (he N).symm

private theorem isTightMeasureSet_of_eventually_countSum_tail {k : ℕ}
    (μ : ℕ → ProbabilityMeasure (Fin k → ℕ))
    (hT : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ᶠ m in atTop, (μ m : Measure (Fin k → ℕ)).real {x | N ≤ ∑ i, x i} ≤ ε) :
    IsTightMeasureSet {((p : ProbabilityMeasure (Fin k → ℕ)) : Measure (Fin k → ℕ)) | p ∈ range μ} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨∅,isCompact_empty,fun _ _ ↦ le_top⟩
  have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨N,hN⟩ := hT ε.toReal hεR
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hN
  have hEarly (i : Fin m₀) : ∀ᶠ M in atTop,
      (μ i.val : Measure (Fin k → ℕ)).real {x | M ≤ ∑ j, x j} ≤ ε.toReal :=
    ((tendsto_countSum_tail_real (μ i.val : Measure (Fin k → ℕ))).eventually_lt_const hεR).mono
      (fun _ h ↦ h.le)
  obtain ⟨M,hMN,hM⟩ := ((eventually_ge_atTop N).and (Filter.eventually_all.mpr hEarly)).exists
  let K : Set (Fin k → ℕ) := {x | ∑ i, x i < M}
  have hFin : K.Finite := by
    apply (Set.finite_Iic (fun _ : Fin k ↦ M)).subset
    intro x hx i
    exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j)) (Finset.mem_univ i)).trans hx.le
  refine ⟨K,hFin.isCompact,?_⟩
  rintro _ ⟨p,⟨m,rfl⟩,rfl⟩
  have hK : Kᶜ = {x : Fin k → ℕ | M ≤ ∑ j, x j} := by ext x; simp [K,not_lt]
  have hMass : (μ m : Measure (Fin k → ℕ)).real Kᶜ ≤ ε.toReal := by
    rw [hK]
    by_cases hm : m₀ ≤ m
    · exact (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (fun x hx ↦ hMN.trans hx))).trans (hm₀ m hm)
    · exact hM ⟨m,Nat.lt_of_not_ge hm⟩
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal htop] using
    ENNReal.ofReal_le_ofReal hMass

private def countGeneratingTest {k : ℕ} (z : Fin k → ℝ) (hz : ∀ j, z j ∈ Ioo (0:ℝ) 1) :
    BoundedContinuousFunction (Fin k → ℕ) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ ∏ i, (z i)^(x i),continuous_of_discreteTopology⟩ 1
    (fun x y ↦ by
      have h (p : Fin k → ℕ) : (∏ i, (z i)^(p i)) ∈ Icc (0:ℝ) 1 :=
        ⟨Finset.prod_nonneg (fun j _ ↦ pow_nonneg (hz j).1.le _),
          Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hz j).1.le _) (fun j _ ↦ pow_le_one₀ (hz j).1.le (hz j).2.le)⟩
      change dist (∏ i, (z i)^(x i)) (∏ i, (z i)^(y i)) ≤ 1
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(h x).1,(h y).2],by linarith [(h x).2,(h y).1]⟩)

/-- Convergent joint count generating functions and tight total counts
give an actual limiting probability law with the prescribed generating
function. No uniform bound on the number of particles is required. -/
theorem exists_tendsto_probabilityMeasure_of_jointCountGenerating {k : ℕ}
    (μ : ℕ → ProbabilityMeasure (Fin k → ℕ)) (G : (Fin k → ℝ) → ℝ)
    (hG : ∀ z, (∀ j, z j ∈ Ioo (0:ℝ) 1) →
      Tendsto (fun n ↦ ∫ x, ∏ i, (z i)^(x i) ∂(μ n : Measure (Fin k → ℕ))) atTop (𝓝 (G z)))
    (hT : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ᶠ m in atTop, (μ m : Measure (Fin k → ℕ)).real {x | N ≤ ∑ i, x i} ≤ ε) :
    ∃ p : ProbabilityMeasure (Fin k → ℕ), Tendsto μ atTop (𝓝 p) ∧
      ∀ z, (∀ j, z j ∈ Ioo (0:ℝ) 1) → (∫ x, ∏ i, (z i)^(x i) ∂(p : Measure (Fin k → ℕ))) = G z := by
  let S := closure (range μ)
  let l := Filter.map μ atTop
  have hComp : IsCompact S := isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_of_eventually_countSum_tail μ hT)
  have hS : S ∈ l := by
    change ∀ᶠ n : ℕ in atTop, μ n ∈ S
    exact Filter.Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)
  let _ : NeBot l := Filter.map_neBot
  obtain ⟨p,_,hp⟩ := hComp.exists_clusterPt (le_principal_iff.mpr hS)
  have hValue (q : ProbabilityMeasure (Fin k → ℕ)) (hq : ClusterPt q l)
      (z : Fin k → ℝ) (hz : ∀ j, z j ∈ Ioo (0:ℝ) 1) :
      (∫ x, ∏ i, (z i)^(x i) ∂(q : Measure (Fin k → ℕ))) = G z := by
    let F (q : ProbabilityMeasure (Fin k → ℕ)) := ∫ x, countGeneratingTest z hz x ∂(q : Measure (Fin k → ℕ))
    have hCont : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
    have hLim : Tendsto F l (𝓝 (G z)) := hG z hz
    let _ : NeBot (𝓝 q ⊓ l) := hq
    exact tendsto_nhds_unique (hCont.continuousAt.tendsto.mono_left inf_le_left) (hLim.mono_left inf_le_right)
  refine ⟨p, hComp.le_nhds_of_unique_clusterPt hS ?_, hValue p hp⟩
  intro q _ hq
  apply ProbabilityMeasure.toMeasure_injective
  have he : (q : Measure (Fin k → ℕ)).map id = (p : Measure (Fin k → ℕ)).map id :=
    map_eq_of_jointCountGenerating_eq (μ := (q : Measure (Fin k → ℕ)))
      (ν := (p : Measure (Fin k → ℕ))) measurable_id measurable_id
      (fun z hz ↦ (hValue q hq z hz).trans (hValue p hp z hz).symm)
  rw [Measure.map_id,Measure.map_id] at he
  exact he

end HalfSpaceKPZ.Polymer
