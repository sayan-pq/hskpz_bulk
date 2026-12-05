module

public import HalfSpaceKPZ.Polymer.OConnellYorPinnedCollisionBound
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryOccupationTensor

/-! # Uniform interior occupation bounds for coalescing bridge coefficients -/

noncomputable section

public section

open Filter Finset Real Set
open scoped NNReal Topology Classical

namespace HalfSpaceKPZ.Polymer

private theorem strip_index_eq_of_eq {i j : ℕ} {z : ℝ} (hi : z ∈ oySpatialStrip i)
    (hj : z ∈ oySpatialStrip j) : i = j := by
  change (i:ℝ) ≤ z ∧ z < (i:ℝ)+1 at hi
  change (j:ℝ) ≤ z ∧ z < (j:ℝ)+1 at hj
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [hi.2,hj.1]
  · exact h
  · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [hj.2,hi.1]

private theorem stripOccupation_eq_level_on_box {m L ℓ : ℕ} (hℓ : L ≤ ℓ)
    (c : ↥(oyBoundedConfigurations m L))
    {z : ℝ} {y : ℕ} (hy : y ≤ ℓ) (hz : z ∈ oySpatialStrip (ℓ-y)) :
    oyConfigurationStripOccupation ℓ c.val z = ∑ j : Fin m, if y = c.val.level j then 1 else 0 := by
  unfold oyConfigurationStripOccupation
  apply sum_congr rfl
  intro j _
  have hj := (mem_oyBoundedConfigurations.mp c.property j).trans hℓ
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    have hEq := strip_index_eq_of_eq h hz
    omega
  · rintro rfl
    exact hz

/-- The expectation of an occupied raw strip under the unpinned transition
has the same uniform bound as occupation of a specified particle level. -/
theorem exists_sum_attach_oyPoissonDysonTransition_stripOccupation_le {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧ ∀ (rate : ℝ≥0), 0 < rate → ∀ {d : ℝ}, 0 ≤ d →
      ∀ {L ℓ : ℕ}, L ≤ ℓ → ∀ (a : ↥(oyBoundedConfigurations m L)) (z : ℝ),
        (∑ b : ↥(oyBoundedConfigurations m L),
          oyPoissonDysonTransition rate d a.val b.val * oyConfigurationStripOccupation ℓ b.val z) ≤
        if 0 < d then D/√((rate:ℝ)*d) else (m:ℝ) := by
  obtain ⟨E,hE,hSite⟩ := exists_sum_attach_oyPoissonDysonTransition_occupation_le hm
  refine ⟨(m:ℝ)*E,mul_pos (Nat.cast_pos.mpr hm) hE,?_⟩
  intro rate hRate d hd L ℓ hℓ a z
  by_cases hz : ∃ y : ℕ, y ≤ ℓ ∧ z ∈ oySpatialStrip (ℓ-y)
  · obtain ⟨y,hy,hz⟩ := hz
    simp_rw [stripOccupation_eq_level_on_box hℓ _ hy hz]
    exact hSite rate hRate hd a y
  · have hZero (b : ↥(oyBoundedConfigurations m L)) : oyConfigurationStripOccupation ℓ b.val z = 0 := by
      unfold oyConfigurationStripOccupation
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (fun hz' ↦ hz ⟨b.val.level j,(mem_oyBoundedConfigurations.mp b.property j).trans hℓ,hz'⟩)
    simp only [hZero,mul_zero,sum_const_zero]
    split <;> positivity

/-- The occupation weight of one queried strip at each cut in the pinned
Poisson bridge. -/
@[expose] def oyPoissonBridgeStripOccupation {m r L : ℕ} (rate : ℝ≥0) (t : ℝ)
    (q : Fin (r+1) → ℝ) (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ) (z : Fin (r+1) → ℝ) : ℝ :=
  ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
    oyPoissonNonintersectingBridgeCylinderMass rate q t a.val b.val (fun j ↦ (c j).val) *
      ∏ j, oyConfigurationStripOccupation ℓ (c j).val (z j)

/-- Uniform pointwise bound for the actual coalescing bridge occupation
tensor after diffusive density scaling, for cuts ending before `t-ε`.
It retains the integrable inverse-square-root power of every initial and
consecutive gap, with constants uniform in the spatial queries and cuts. -/
theorem eventually_oyPoissonBridgeStripOccupation_scaled_le
    {m : ℕ} (hm : 0 < m) {t x ε : ℝ} {k : ℕ → ℕ} (ht : 0 < t) (hε : 0 < ε)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let S := ↥(oyBoundedConfigurations m (k N+(m-1)))
      ∀ (a b : S), a.val = oyConsecutiveParticleConfiguration m 0 →
        b.val = oyConsecutiveParticleConfiguration m (k N) →
        ∀ (r : ℕ) (q : Fin (r+1) → ℝ), StrictMono q → 0 < q 0 → q (Fin.last r) ≤ t-ε →
          ∀ (ℓ : ℕ), k N+(m-1) ≤ ℓ → ∀ (z : Fin (r+1) → ℝ),
            (√(N:ℝ))^(r+1)*oyPoissonBridgeStripOccupation (N:ℝ≥0) t q a b ℓ z ≤
              C*((D/√(q 0))*∏ j : Fin r, D/√(q j.succ-q j.castSucc)) := by
  obtain ⟨C,hC,hDom⟩ := eventually_oyPoissonNonintersectingBridgeCylinderMass_le_dyson_of_sub
    (m := m) ht hε hk hx
  obtain ⟨D,hD,hStrip⟩ := exists_sum_attach_oyPoissonDysonTransition_stripOccupation_le hm
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hDom,eventually_gt_atTop (0:ℕ)] with N hDom hN
  dsimp only
  intro a b ha hb r q hq h₀ hT ℓ hℓ z
  let S := ↥(oyBoundedConfigurations m (k N+(m-1)))
  let rate : ℝ≥0 := N
  have hRate : 0 < rate := Nat.cast_pos.mpr hN
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let B (d : ℝ) := if 0 < d then D/√((N:ℝ)*d) else (m:ℝ)
  let F (j : Fin (r+1)) (c : S) := oyConfigurationStripOccupation ℓ c.val (z j)
  have hB (d : ℝ) : 0 ≤ B d := by unfold B; split <;> positivity
  have hF (j : Fin (r+1)) (c : S) : 0 ≤ F j c := by
    unfold F oyConfigurationStripOccupation
    exact sum_nonneg fun _ _ ↦ by split <;> norm_num
  have hUnpinned := sum_oyPoissonDysonCylinder_weight_le rate q hq.monotone h₀.le a F B hF hB
    (fun _ hd j c ↦ by simpa only [F,rate,NNReal.coe_natCast] using hStrip rate hRate hd hℓ c (z j))
  have hSum : oyPoissonBridgeStripOccupation rate t q a b ℓ z ≤
      C*(B (q 0)*∏ j : Fin r, B (q j.succ-q j.castSucc)) := by
    calc
      _ ≤ ∑ c : Fin (r+1) → S, C*(oyPoissonDysonCylinderMass rate q a.val (fun j ↦ (c j).val) *
          ∏ j, F j (c j)) := by
        apply sum_le_sum
        intro c _
        rw [← mul_assoc]
        have h := hDom r q (fun j ↦ (c j).val) hq.monotone h₀.le hT
          (mem_oyBoundedConfigurations.mp (c (Fin.last r)).property)
        exact mul_le_mul_of_nonneg_right
          (by simpa only [ha,hb] using h)
          (prod_nonneg fun j _ ↦ hF j (c j))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hUnpinned hC.le
  have hScale (d : ℝ) (hd : 0 < d) : √(N:ℝ)*B d = D/√d := by
    dsimp only [B]
    rw [ite_eq_left hd, Real.sqrt_mul hn.le]
    field_simp [(Real.sqrt_pos.mpr hn).ne', (Real.sqrt_pos.mpr hd).ne']
  calc
    _ ≤ (√(N:ℝ))^(r+1)*(C*(B (q 0)*∏ j : Fin r, B (q j.succ-q j.castSucc))) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = C*((√(N:ℝ)*B (q 0))*∏ j : Fin r, √(N:ℝ)*B (q j.succ-q j.castSucc)) := by
      rw [prod_mul_distrib,Fin.prod_const,pow_succ]
      ring
    _ = _ := by
      simp only [hScale _ h₀, show ∀ j : Fin r,
        √(N:ℝ)*B (q j.succ-q j.castSucc) = D/√(q j.succ-q j.castSucc)
        from fun j ↦ hScale _ (sub_pos.mpr (hq j.castSucc_lt_succ))]

end HalfSpaceKPZ.Polymer
