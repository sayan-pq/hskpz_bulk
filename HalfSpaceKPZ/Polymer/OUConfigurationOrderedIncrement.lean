module

public import HalfSpaceKPZ.Polymer.AiryOrderedCountLaw
public import HalfSpaceKPZ.Polymer.OUConfigurationMaximumIncrement

/-! # Small OU displacements of any fixed ranked coordinate -/

noncomputable section

public section

open Filter Finset Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem orderedConfiguration_le_add_of_coordinate_le {n : ℕ} {x y : Fin n → ℝ}
    (D : ℝ) (h : ∀ j, x j ≤ y j+D) (i : Fin n) :
    orderedConfiguration x i ≤ orderedConfiguration y i+D := by
  apply (orderedConfiguration_le_iff_count x i _).mpr
  have e : configurationAboveCount x (orderedConfiguration y i+D) ≤
      configurationAboveCount y (orderedConfiguration y i) := Finset.card_le_card (fun j hj ↦ by
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [h j,hj']⟩)
  exact e.trans ((orderedConfiguration_le_iff_count y i _).mp le_rfl)

/-- Sorting preserves a uniform bound on coordinate displacement. -/
theorem abs_orderedConfiguration_sub_le {n : ℕ} {x y : Fin n → ℝ} (D : ℝ)
    (h : ∀ j, |x j-y j| ≤ D) (i : Fin n) :
    |orderedConfiguration x i-orderedConfiguration y i| ≤ D := by
  have hxy := orderedConfiguration_le_add_of_coordinate_le (x := x) (y := y) D
    (fun j ↦ by linarith only [(abs_le.mp (h j)).2]) i
  have hyx := orderedConfiguration_le_add_of_coordinate_le (x := y) (y := x) D
    (fun j ↦ by linarith only [(abs_le.mp (h j)).1]) i
  exact abs_le.mpr ⟨by linarith only [hyx],by linarith only [hxy]⟩

theorem orderedConfiguration_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderedConfiguration (x ∘ σ) = orderedConfiguration x :=
  Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- At a configuration of distinct heights the descending permutation
selects the same coordinate throughout a neighborhood. -/
theorem orderedConfiguration_eq_coord_eventually {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (i : Fin n) :
    ∀ᶠ y in 𝓝 x, orderedConfiguration y i = y (Tuple.sortDesc x i) := by
  let σ := Tuple.sortDesc x
  have hStrict : StrictAnti (x ∘ σ) := by
    intro a b hab
    exact lt_of_le_of_ne (antitone_orderedConfiguration x hab.le)
      (fun e ↦ hab.ne ((hx.comp σ.injective) e.symm))
  have hh : ∀ᶠ y in 𝓝 x, StrictAnti (y ∘ σ) := by
    change ∀ᶠ y in 𝓝 x, ∀ a b : Fin n, a < b → (y ∘ σ) b < (y ∘ σ) a
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases hab : a < b
    · have hb := (continuous_apply (σ b) : Continuous (fun y : Fin n → ℝ ↦ y (σ b))).continuousAt (x := x) |>.tendsto
      have ha := (continuous_apply (σ a) : Continuous (fun y : Fin n → ℝ ↦ y (σ a))).continuousAt (x := x) |>.tendsto
      exact (hb.eventually_lt ha (hStrict hab)).mono fun _ he _ ↦ he
    · exact Eventually.of_forall fun _ h ↦ (hab h).elim
  filter_upwards [hh] with y hy
  have hSort := Tuple.unique_antitone (σ := Tuple.sortDesc y) (τ := σ)
    (antitone_orderedConfiguration y) hy.antitone
  exact congrFun hSort i

/-- Positive scaling and centering preserve the chosen rank. -/
theorem orderedConfiguration_affine {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (i : Fin n) :
    orderedConfiguration (fun j ↦ a*(x j-b)) i = a*(orderedConfiguration x i-b) := by
  let y (j : Fin n) := a*(x j-b)
  let σ := Tuple.sortDesc x
  have hAnti : Antitone (y ∘ σ) := by
    intro j k hjk
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (antitone_orderedConfiguration x hjk) _) ha.le
  have hSort := Tuple.unique_antitone (σ := Tuple.sortDesc y) (τ := σ)
    (antitone_orderedConfiguration y) hAnti
  exact congrFun hSort i

/-- The normalized displacement of the selected ordered line. -/
@[expose] def ouNormalizedOrderedIncrement {n : ℕ} (i : Fin (n+1)) (d : ℝ)
    (x z : Fin (n+1) → ℝ) : ℝ :=
  (orderedConfiguration (ouIncrementConfiguration d x z) i-orderedConfiguration x i)/ouIncrementScale d

theorem tendsto_ouNormalizedOrderedIncrement {n : ℕ} (i : Fin (n+1))
    (x z : Fin (n+1) → ℝ) (hx : Function.Injective x) :
    Tendsto (fun d ↦ ouNormalizedOrderedIncrement i d x z) (𝓝[>] (0:ℝ))
      (𝓝 (z (Tuple.sortDesc x i))) := by
  let j := Tuple.sortDesc x i
  have cS : Continuous ouIncrementScale := by
    unfold ouIncrementScale
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (fun d ↦ by positivity)
  have cX : Continuous (fun d ↦ ouIncrementConfiguration d x z) := by
    apply continuous_pi
    intro k
    exact continuous_const.add (cS.mul (continuous_const.sub (continuous_id.mul continuous_const)))
  have h₀ : ouIncrementConfiguration 0 x z = x := by
    funext k
    simp [ouIncrementConfiguration,ouIncrementScale]
  have ht : Tendsto (fun d ↦ ouIncrementConfiguration d x z) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have he := (cX.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa only [h₀] using he
  have hSel := ht.eventually (orderedConfiguration_eq_coord_eventually hx i)
  have ht' : Tendsto (fun d : ℝ ↦ z j-d*x j) (𝓝[>] (0:ℝ)) (𝓝 (z j)) := by
    have hc : Continuous (fun d : ℝ ↦ z j-d*x j) := continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [zero_mul,sub_zero] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  refine ht'.congr' ?_
  filter_upwards [hSel,self_mem_nhdsWithin] with d hdSel hd
  change orderedConfiguration (ouIncrementConfiguration d x z) i = ouIncrementConfiguration d x z j at hdSel
  rw [ouNormalizedOrderedIncrement,hdSel,show orderedConfiguration x i = x j from rfl,
    ouIncrementConfiguration,add_sub_cancel_left,mul_div_cancel_left₀ _ (ouIncrementScale_pos hd).ne']

end HalfSpaceKPZ.Polymer
