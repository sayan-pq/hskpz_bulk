module

public import HalfSpaceKPZ.Polymer.PolymerLogComparison

/-! # The expanding spatial domain in the bulk scaling -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The physical spatial coordinate in (1.5). -/
@[expose] noncomputable def bulkRescaledPosition (T β x : ℝ) : ℝ := T^(2/3:ℝ)*(β+2^(1/3:ℝ)*x)

/-- The exact full-space endpoint map in (1.5). -/
@[expose] noncomputable def bulkRescaledEndpoints {T : ℝ} (hT : 0 < T) (β : ℝ)
    (e : SHEEndpointDomain univ) : SHEEndpointDomain univ :=
  ⟨((bulkRescaledPosition T β e.val.1.1,T*e.val.1.2),
    (bulkRescaledPosition T β e.val.2.1,T*e.val.2.2)),
    mem_univ _,mem_univ _,mul_lt_mul_of_pos_left e.property.2.2 hT⟩

/-- The half-line endpoint map, extended continuously by clipping at zero
in the two physical spatial coordinates. -/
@[expose] noncomputable def bulkClippedEndpoints {T : ℝ} (hT : 0 < T) (β : ℝ)
    (e : SHEEndpointDomain univ) : SHEEndpointDomain (Ici (0:ℝ)) :=
  ⟨((max 0 (bulkRescaledPosition T β e.val.1.1),T*e.val.1.2),
    (max 0 (bulkRescaledPosition T β e.val.2.1),T*e.val.2.2)),
    le_max_left _ _,le_max_left _ _,mul_lt_mul_of_pos_left e.property.2.2 hT⟩

theorem continuous_bulkRescaledEndpoints {T : ℝ} (hT : 0 < T) (β : ℝ) :
    Continuous (bulkRescaledEndpoints hT β) := by
  apply Continuous.subtype_mk
  unfold bulkRescaledPosition
  fun_prop

theorem continuous_bulkClippedEndpoints {T : ℝ} (hT : 0 < T) (β : ℝ) :
    Continuous (bulkClippedEndpoints hT β) := by
  apply Continuous.subtype_mk
  unfold bulkRescaledPosition
  fun_prop

/-- On each compact of the directed endpoint domain, the physical endpoints
in (1.5) eventually lie in the comparison chamber for the reference bridge
in (5.6). The clipped and unclipped endpoint maps agree there. -/
theorem eventually_bulkRescaledEndpoints_in_chamber {ι : Type*} {l : Filter ι}
    {T β : ι → ℝ} (hT : ∀ i, 0 < T i) (hβ : Tendsto β l atTop)
    {K : Set (SHEEndpointDomain univ)} (hK : IsCompact K) :
    ∃ B : ℝ, 1 < B ∧ ∀ᶠ i in l, ∀ e ∈ K,
      let r := β i*(T i)^(2/3:ℝ)/2
      let c := 3*β i*(T i)^(2/3:ℝ)/4
      let a : SpaceTime := (r,-(B+1)*T i)
      let b : SpaceTime := (r,(B+1)*T i)
      ∃ v : bridgeComparisonDomain a b c,
        v.val = bulkClippedEndpoints (hT i) (β i) e ∧
          fullSHEEndpointOfHalfLine v.val = bulkRescaledEndpoints (hT i) (β i) e := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_subtypeVal.continuousOn
  let B := max M 2
  have hB : 1 < B := one_lt_two.trans_le (le_max_right _ _)
  let k := (2:ℝ)^(1/3:ℝ)
  have hk : 0 < k := rpow_pos_of_pos two_pos _
  refine ⟨B,hB,?_⟩
  filter_upwards [hβ.eventually_ge_atTop (4*k*B)] with i hi
  intro e he r c a b
  have hnorm := (hM e he).trans (le_max_left M (2:ℝ))
  have hxy₁ := (norm_fst_le e.val).trans hnorm
  have hxy₂ := (norm_snd_le e.val).trans hnorm
  have hx : |e.val.1.1| ≤ B := by simpa only [Real.norm_eq_abs] using (norm_fst_le e.val.1).trans hxy₁
  have hs : |e.val.1.2| ≤ B := by simpa only [Real.norm_eq_abs] using (norm_snd_le e.val.1).trans hxy₁
  have hy : |e.val.2.1| ≤ B := by simpa only [Real.norm_eq_abs] using (norm_fst_le e.val.2).trans hxy₂
  have ht : |e.val.2.2| ≤ B := by simpa only [Real.norm_eq_abs] using (norm_snd_le e.val.2).trans hxy₂
  have hi₀ : 0 ≤ β i := (mul_nonneg (by positivity) (by linarith : 0 ≤ B)).trans hi
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hi₀) (rpow_nonneg (hT i).le _)) (by norm_num)
  have hpos (z : ℝ) (hz : |z| ≤ B) : c ≤ bulkRescaledPosition (T i) (β i) z := by
    have hz' := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hk.le
    have hbase : 3*β i/4 ≤ β i+k*z := by linarith
    unfold bulkRescaledPosition
    dsimp only [c]
    convert mul_le_mul_of_nonneg_left hbase (rpow_nonneg (hT i).le _) using 1
    ring
  have hx' := hpos _ hx
  have hy' := hpos _ hy
  let v : SHEEndpointDomain (Ici (0:ℝ)) := bulkClippedEndpoints (hT i) (β i) e
  have heq : fullSHEEndpointOfHalfLine v = bulkRescaledEndpoints (hT i) (β i) e := by
    apply Subtype.ext
    simp [v,fullSHEEndpointOfHalfLine,bulkClippedEndpoints,bulkRescaledEndpoints,
      max_eq_right (hc.trans hx'),max_eq_right (hc.trans hy')]
  have hv : c ≤ v.val.1.1 ∧ c ≤ v.val.2.1 ∧ a.2 < v.val.1.2 ∧ v.val.2.2 < b.2 := by
    refine ⟨hx'.trans (le_max_right _ _),hy'.trans (le_max_right _ _),?_,?_⟩
    · change -(B+1)*T i < T i*e.val.1.2
      rw [mul_comm (-(B+1)) (T i)]
      exact mul_lt_mul_of_pos_left (by linarith [(abs_le.mp hs).1]) (hT i)
    · change T i*e.val.2.2 < (B+1)*T i
      rw [mul_comm (B+1) (T i)]
      exact mul_lt_mul_of_pos_left (by linarith [(abs_le.mp ht).2]) (hT i)
  exact ⟨⟨v,hv⟩,rfl,heq⟩

end HalfSpaceKPZ.Polymer
