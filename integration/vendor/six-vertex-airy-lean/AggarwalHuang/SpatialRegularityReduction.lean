import AggarwalHuang.SpatialProfileQuantiles

/-!
# From fixed-time spatial regularity to Theorem 3.14

The on-scale estimate gives the path modulus on the same top event
used for the fixed-time profile bound. A union bound on the mesh
preserves more than the fifty powers of rank required in Theorem 3.14.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem spatialProfileEvent_mono {m : ℕ} {B C e f : ℝ}
    (hB : 0 ≤ B) (hBC : B ≤ C) (hef : e ≤ f) :
    spatialProfileEvent m B e ⊆ spatialProfileEvent m C f := by
  have hV : spatialProfileVectors m B ⊆ spatialProfileVectors m C := by
    rintro v ⟨g,⟨hD,hG⟩,hv⟩
    exact ⟨g,⟨hD,fun k hk u hu => (hG k hk u hu).trans hBC⟩,hv⟩
  have hN : (spatialProfileVectors m B).Nonempty := by
    refine ⟨fun _ => 0,(fun _ => 0),⟨contDiffOn_const,?_⟩,fun _ => rfl⟩
    intro k hk u hu
    have hD : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have h := iteratedDerivWithin_const_mul (n := k) (f := fun _ : ℝ => (1:ℝ))
      hu hD 0 contDiffWithinAt_const
    simp only [zero_mul] at h
    simp only [sub_zero,h,abs_zero,hB]
  exact fun v hv => (Metric.infDist_le_infDist_of_subset hV hN).trans (hv.trans hef)

theorem spatialBridgeProfileEvent_mono {m : ℕ} {B C e f : ℝ}
    (hB : 0 ≤ B) (hBC : B ≤ C) (hef : e ≤ f) :
    spatialBridgeProfileEvent m B e ⊆ spatialBridgeProfileEvent m C f :=
  fun _ h t => spatialProfileEvent_mono hB hBC hef (h t)

/-- Fixed-time estimate corresponding to Proposition 15.5 after
localization to the multiscale top event. -/
def HasFixedTimeSpatialRegularityEstimates (μ : Measure Ensemble) : Prop :=
  ∀ A > 1, ∃ Q : ℕ, 3 ≤ Q ∧ ∃ c > 0, ∃ C > 1, ∀ᶠ m : ℕ in atTop,
    let n := m+1
    let T := A*onScaleTime n
    let U := spatialProfileTopControl n (Q:ℝ)⁻¹ c C
    ∀ t : UnitTime,
      μ (U ∩ (fun L : Ensemble => spatialProfileRow (extractBlock (-T) T n m L) t) ⁻¹'
          (spatialProfileEvent m C (spatialProfileTolerance n/2))ᶜ) ≤
        ENNReal.ofReal (C*(n:ℝ)^(-(200:ℝ)))

theorem spatialProfileTopControl_subset_topEvent
    {n Q : ℕ} (hQ : 3 ≤ Q) (c B : ℝ) :
    spatialProfileTopControl n (Q:ℝ)⁻¹ c B ⊆
      topEvent (c*onScaleTime n^2) (onScaleInterval n B) := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have he : ⌊(((Q:ℝ)⁻¹)^2)⁻¹⌋₊ = Q^2 := by
    rw [inv_pow,inv_inv,← Nat.cast_pow,Nat.floor_natCast]
  have hq : Q-1 < ⌊(((Q:ℝ)⁻¹)^2)⁻¹⌋₊ := by
    rw [he]
    exact (show Q-1 < Q by omega).trans_le (by
      simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ Q by omega) (by decide : 1 ≤ 2)))
  let j : Fin ⌊(((Q:ℝ)⁻¹)^2)⁻¹⌋₊ := ⟨Q-1,hq⟩
  have hCast : (j.val:ℝ)+1 = Q := by
    dsimp only [j]
    rw [Nat.cast_sub (show 1 ≤ Q by omega),Nat.cast_one,sub_add_cancel]
  intro L hL
  have hL' := mem_iInter.mp hL j
  have hexp : ((j.val:ℝ)+1)*(Q:ℝ)⁻¹/3 = 1/3 := by
    rw [hCast,mul_inv_cancel₀ hQ'.ne']
  simpa only [onScaleInterval,onScaleTime,hexp] using hL'

theorem spatialProfileTopControl_mono {n : ℕ} {ω c c' B B' : ℝ}
    (hB : B ≤ B') (hc : c' ≤ c) :
    spatialProfileTopControl n ω c' B' ⊆ spatialProfileTopControl n ω c B := by
  intro L hL
  apply mem_iInter.mpr
  intro j
  let ξ := (n:ℝ)^(((j.val:ℝ)+1)*ω/3)
  have hξ : 0 ≤ ξ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := mul_le_mul_of_nonneg_right hB hξ
  have hI : Icc (-B*ξ) (B*ξ) ⊆ Icc (-B'*ξ) (B'*ξ) := by
    intro t ht
    exact ⟨by linarith only [ht.1,h],ht.2.trans h⟩
  exact topEvent_mono (mul_le_mul_of_nonneg_right hc (sq_nonneg ξ)) hI (mem_iInter.mp hL j)

theorem eventually_exp_neg_log_sq_le_rpow {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (-c*(Real.log ((m:ℝ)+1))^2) ≤ ((m:ℝ)+1)^(-p) := by
  have hN : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (p/c)
  filter_upwards [hLog] with m hm
  let x := (m:ℝ)+1
  have hx : 0 < x := by dsimp only [x]; positivity
  have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  change p/c ≤ Real.log x at hm
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hm) (Real.log_nonneg hx₁)
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  linarith only [show p*Real.log x ≤ (Real.log x)^2*c by linarith only [h]]

private theorem meshFailure_measure_le {μ : Measure Ensemble} {m : ℕ} {A C : ℝ}
    {U : Set Ensemble}
    (h : ∀ t : UnitTime,
      let n := m+1
      let T := A*onScaleTime n
      μ (U ∩ (fun L : Ensemble => spatialProfileRow (extractBlock (-T) T n m L) t) ⁻¹'
          (spatialProfileEvent m C (spatialProfileTolerance n/2))ᶜ) ≤
        ENNReal.ofReal (C*(n:ℝ)^(-(200:ℝ))))
    (hn : 1 ≤ ((m+1:ℕ):ℝ)) (hC : 0 ≤ C) :
    let n := m+1
    let T := A*onScaleTime n
    let M := spatialProfileMeshSize n
    let S := {L : Ensemble | ∀ j : Fin (M+1),
      spatialProfileRow (extractBlock (-T) T n m L) (heatMeshTime M j) ∈
        spatialProfileEvent m C (spatialProfileTolerance n/2)}
    μ (U ∩ Sᶜ) ≤ ENNReal.ofReal (2*C*(n:ℝ)^(-(50:ℝ))) := by
  intro n T M S
  let F (j : Fin (M+1)) := U ∩
    (fun L : Ensemble => spatialProfileRow (extractBlock (-T) T n m L) (heatMeshTime M j)) ⁻¹'
      (spatialProfileEvent m C (spatialProfileTolerance n/2))ᶜ
  have he : U ∩ Sᶜ = ⋃ j, F j := by
    ext L
    simp only [mem_inter_iff,mem_compl_iff,S,mem_setOf_eq,not_forall,mem_iUnion,F,mem_preimage]
    exact ⟨fun ⟨hu,j,hj⟩ => ⟨j,hu,hj⟩,fun ⟨j,hu,hj⟩ => ⟨hu,j,hj⟩⟩
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ => h (heatMeshTime M j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (M+1))]
  apply ENNReal.ofReal_le_ofReal
  have hM : ((M+1:ℕ):ℝ) ≤ 2*(n:ℝ)^10 := by
    simp only [M,spatialProfileMeshSize,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    linarith only [one_le_pow₀ hn (n := 10)]
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans ?_
  calc
    _ = 2*C*(n:ℝ)^(-(190:ℝ)) := by
      change 2*(n:ℝ)^10*(C*(n:ℝ)^(-(200:ℝ))) = 2*C*(n:ℝ)^(-(190:ℝ))
      calc
        _ = 2*C*((n:ℝ)^10*(n:ℝ)^(-(200:ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hn']; norm_num
    _ ≤ 2*C*(n:ℝ)^(-(50:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity)

set_option maxHeartbeats 800000 in
theorem hasSpatialRegularityEstimates_of_fixedTime {μ : Measure Ensemble}
    (hScale : HasOnScaleEstimates μ) (hFixed : HasFixedTimeSpatialRegularityEstimates μ) :
    HasSpatialRegularityEstimates μ := by
  intro A hA
  let A' := max 2 A
  obtain ⟨d,hd,C₁,hC₁,C₂,hC₂,hOn⟩ := hScale A' (le_max_left _ _) 2 le_rfl
  obtain ⟨Q,hQ,c,hc,B,hB,hTime⟩ := hFixed A hA
  let c' := min c (min C₁⁻¹ (1/2))
  let C := max (max B C₂) (2*B+d⁻¹)
  have hc' : 0 < c' := lt_min hc (lt_min (inv_pos.mpr (zero_lt_one.trans hC₁)) (by norm_num))
  have hB' : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hω : (Q:ℝ)⁻¹ ∈ Ioo (0:ℝ) (1/2) := by
    have hQ₀ : 2 < (Q:ℝ) := by exact_mod_cast (show 2 < Q by omega)
    exact ⟨inv_pos.mpr (by linarith),by
      rw [← one_div]
      exact (div_lt_iff₀ (show 0 < (Q:ℝ) by linarith)).mpr (by linarith)⟩
  refine ⟨(Q:ℝ)⁻¹,hω,c',⟨hc',(min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by norm_num))⟩,C,hB.trans_le hB',?_⟩
  have hMesh := eventually_spatialBridgeProfileEvent_of_onScale_mesh (R := C₂)
    (le_of_lt (zero_lt_one.trans hA)) (le_max_right 2 A)
  filter_upwards [hTime,hMesh,eventually_exp_neg_log_sq_le_rpow hd 50] with m hm hMesh hRate
  dsimp only
  let n := m+1
  let T := A*onScaleTime n
  let U := spatialProfileTopControl n (Q:ℝ)⁻¹ c' C
  let V := spatialProfileTopControl n (Q:ℝ)⁻¹ c B
  let G := onScaleEvent n A' 2 C₂
  let S := {L : Ensemble | ∀ j : Fin (spatialProfileMeshSize n+1),
      spatialProfileRow (extractBlock (-T) T n m L) (heatMeshTime (spatialProfileMeshSize n) j) ∈
        spatialProfileEvent m B (spatialProfileTolerance n/2)}
  let F := (extractBlock (-T) T n m) ⁻¹' spatialBridgeProfileEvent m C (spatialProfileTolerance n)
  have hUV : U ⊆ V := spatialProfileTopControl_mono hB' (min_le_left _ _)
  have hUG : U ⊆ topEvent (C₁⁻¹*onScaleTime n^2) (onScaleInterval n C₂) := by
    refine (spatialProfileTopControl_subset_topEvent hQ c' C).trans (topEvent_mono ?_ ?_)
    · exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
    · have hh := mul_le_mul_of_nonneg_right hC₂' (onScaleTime_pos (Nat.succ_pos m)).le
      exact fun t ht => ⟨by linarith only [ht.1,hh],ht.2.trans hh⟩
  have hSub : U ∩ Fᶜ ⊆ (U ∩ Gᶜ) ∪ (V ∩ Sᶜ) := by
    rintro L ⟨hu,hf⟩
    by_cases hg : L ∈ G
    · right
      refine ⟨hUV hu,fun hs => hf ?_⟩
      exact spatialBridgeProfileEvent_mono (zero_lt_one.trans hB).le hB' le_rfl (hMesh L hg B hs)
    · exact Or.inl ⟨hu,hg⟩
  have hBadG : μ (U ∩ Gᶜ) ≤ ENNReal.ofReal (d⁻¹*(n:ℝ)^(-(50:ℝ))) :=
    ((measure_mono (inter_subset_inter_left _ hUG)).trans (hOn C₂ le_rfl n (Nat.succ_pos _))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (by simpa only [n,Nat.cast_add,Nat.cast_one] using hRate) (inv_nonneg.mpr hd.le)))
  have hBadS : μ (V ∩ Sᶜ) ≤ ENNReal.ofReal (2*B*(n:ℝ)^(-(50:ℝ))) :=
    meshFailure_measure_le (A := A) hm (by exact_mod_cast Nat.succ_pos m) (zero_lt_one.trans hB).le
  change μ (U ∩ Fᶜ) ≤ _
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans
    ((add_le_add hBadG hBadS).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((add_comm _ _).le.trans (le_max_right _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end

end AggarwalHuang
