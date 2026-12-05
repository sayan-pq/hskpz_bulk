module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreePathTightness
public import HalfSpaceKPZ.Probability.PathLaws

/-! # Tightness of full bridges from oppositely oriented prefixes -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def unitPathLeftClock (r : Set.Icc (0:ℝ) 1) : C(Set.Icc (0:ℝ) 1,Set.Icc (0:ℝ) 1) :=
  ⟨fun u => ⟨r.val*u.val, mul_nonneg r.property.1 u.property.1,
    (mul_le_of_le_one_right r.property.1 u.property.2).trans r.property.2⟩,
    (continuous_subtypeVal.const_mul r.val).subtype_mk _⟩

@[expose] def unitPathRightClock (r : Set.Icc (0:ℝ) 1) : C(Set.Icc (0:ℝ) 1,Set.Icc (0:ℝ) 1) :=
  ⟨fun u => ⟨1-(1-r.val)*u.val, by
      have hh := mul_le_of_le_one_right (sub_nonneg.mpr r.property.2) u.property.2
      linarith [r.property.1],
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr r.property.2) u.property.1)⟩,
    (continuous_const.sub (continuous_subtypeVal.const_mul _)).subtype_mk _⟩

/-- Left prefix, linearly parametrized on `[0,1]`. -/
@[expose] def unitPathLeftPrefix (r : Set.Icc (0:ℝ) 1) (f : UnitIntervalRealPath) : UnitIntervalRealPath :=
  f.comp (unitPathLeftClock r)

/-- Right prefix with time reversed, linearly parametrized on `[0,1]`. -/
@[expose] def unitPathRightPrefix (r : Set.Icc (0:ℝ) 1) (f : UnitIntervalRealPath) : UnitIntervalRealPath :=
  f.comp (unitPathRightClock r)

theorem continuous_unitPathLeftPrefix (r : Set.Icc (0:ℝ) 1) : Continuous (unitPathLeftPrefix r) :=
  ContinuousMap.continuous_precomp _

theorem continuous_unitPathRightPrefix (r : Set.Icc (0:ℝ) 1) : Continuous (unitPathRightPrefix r) :=
  ContinuousMap.continuous_precomp _

private theorem mem_range_unitPathLeftClock_or_unitPathRightClock {r : Set.Icc (0:ℝ) 1} (h₀ : 0 < r.val) (h₁ : r.val < 1)
    (u : Set.Icc (0:ℝ) 1) : u ∈ range (unitPathLeftClock r) ∨ u ∈ range (unitPathRightClock r) := by
  rcases le_total u.val r.val with h | h
  · left
    refine ⟨⟨u.val/r.val,div_nonneg u.property.1 h₀.le,(div_le_one h₀).2 h⟩,Subtype.ext ?_⟩
    change r.val*(u.val/r.val)=u.val
    field_simp
  · right
    have hd : 0 < 1-r.val := sub_pos.mpr h₁
    refine ⟨⟨(1-u.val)/(1-r.val),div_nonneg (sub_nonneg.mpr u.property.2) hd.le,
      (div_le_one hd).2 (sub_le_sub_left h 1)⟩,Subtype.ext ?_⟩
    change 1-(1-r.val)*((1-u.val)/(1-r.val))=u.val
    field_simp
    ring

/-- The full path is isometrically identified by its two oppositely oriented
prefixes, using the maximum metric on the pair. -/
theorem isometry_unitPathPrefixes {r : Set.Icc (0:ℝ) 1} (h₀ : 0 < r.val) (h₁ : r.val < 1) :
    Isometry (fun f => (unitPathLeftPrefix r f,unitPathRightPrefix r f)) := by
  apply Isometry.of_dist_eq
  intro f g
  rw [Prod.dist_eq]
  apply le_antisymm
  · apply max_le
    · rw [ContinuousMap.dist_le dist_nonneg]
      exact fun u => ContinuousMap.dist_apply_le_dist (f := f) (g := g) (unitPathLeftClock r u)
    · rw [ContinuousMap.dist_le dist_nonneg]
      exact fun u => ContinuousMap.dist_apply_le_dist (f := f) (g := g) (unitPathRightClock r u)
  · rw [ContinuousMap.dist_le (le_trans dist_nonneg (le_max_left _ _))]
    intro u
    rcases mem_range_unitPathLeftClock_or_unitPathRightClock h₀ h₁ u with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact (ContinuousMap.dist_apply_le_dist (f := unitPathLeftPrefix r f) (g := unitPathLeftPrefix r g) v).trans (le_max_left _ _)
    · exact (ContinuousMap.dist_apply_le_dist (f := unitPathRightPrefix r f) (g := unitPathRightPrefix r g) v).trans (le_max_right _ _)

/-- Tightness of both restrictions controls even the junction and the endpoint
of the full interpolated bridge. No independence of the two restrictions is needed. -/
theorem isTightMeasureSet_of_unitPathPrefixes {J : Type*} (μ : J → Measure UnitIntervalRealPath)
    {r : Set.Icc (0:ℝ) 1} (h₀ : 0 < r.val) (h₁ : r.val < 1)
    (hleft : IsTightMeasureSet (range fun j => (μ j).map (unitPathLeftPrefix r)))
    (hright : IsTightMeasureSet (range fun j => (μ j).map (unitPathRightPrefix r))) :
    IsTightMeasureSet (range μ) := by
  let e (f : UnitIntervalRealPath) := (unitPathLeftPrefix r f,unitPathRightPrefix r f)
  have he : Isometry e := isometry_unitPathPrefixes h₀ h₁
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hleft hright ⊢
  intro ε hε
  have hε' : (0:ENNReal) < ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K₁,hK₁,hL⟩ := hleft _ hε'
  obtain ⟨K₂,hK₂,hR⟩ := hright _ hε'
  refine ⟨e ⁻¹' (K₁ ×ˢ K₂),he.isClosedEmbedding.isCompact_preimage (hK₁.prod hK₂),?_⟩
  rintro _ ⟨j,rfl⟩
  have hFace : (e ⁻¹' (K₁ ×ˢ K₂))ᶜ = (unitPathLeftPrefix r ⁻¹' K₁ᶜ) ∪
      (unitPathRightPrefix r ⁻¹' K₂ᶜ) := by
    ext f
    simp only [mem_compl_iff,mem_preimage,mem_prod,mem_union,e]
    exact not_and_or
  rw [hFace]
  refine (measure_union_le _ _).trans ?_
  rw [←Measure.map_apply (continuous_unitPathLeftPrefix r).measurable hK₁.measurableSet.compl,
    ←Measure.map_apply (continuous_unitPathRightPrefix r).measurable hK₂.measurableSet.compl,
    ←ENNReal.add_halves (a := ε)]
  exact add_le_add (hL _ (mem_range_self j)) (hR _ (mem_range_self j))

/-- The two prefix tightness tests and all finite-dimensional limits suffice
for convergence of the full bridge. -/
theorem tendsto_unitPathLaw_of_prefix_tightness
    (P : ℕ → ProbabilityMeasure UnitIntervalRealPath) (Q : ProbabilityMeasure UnitIntervalRealPath)
    {r : Set.Icc (0:ℝ) 1} (h₀ : 0 < r.val) (h₁ : r.val < 1)
    (hleft : IsTightMeasureSet (range fun n => (P n : Measure UnitIntervalRealPath).map (unitPathLeftPrefix r)))
    (hright : IsTightMeasureSet (range fun n => (P n : Measure UnitIntervalRealPath).map (unitPathRightPrefix r)))
    (hfd : ∀ s : Finset (Set.Icc (0:ℝ) 1),
      Tendsto (fun n => (P n).map (fun f => s.restrict (⇑f))) atTop
        (𝓝 (Q.map (fun f => s.restrict (⇑f))))) :
    Tendsto P atTop (𝓝 Q) :=
  tendsto_pathLaw_of_isTightMeasureSet_of_map_finset_tendsto
    (isTightMeasureSet_of_unitPathPrefixes _ h₀ h₁ hleft hright) hfd

end HalfSpaceKPZ.Polymer
