module

public import HalfSpaceKPZ.Polymer.AiryHighRankConcentration
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Probability.DyadicEighthOscillation

/-! # Exponential upper tails for the coarse Airy rank on short windows -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology Nat

namespace HalfSpaceKPZ.Polymer

private theorem exists_grid_interval (M : ℕ) (hM : 0 < M) (a t : ℝ) (ht : t ∈ Icc a (a+1)) :
    ∃ j : Fin (M+1), t ∈ Icc (a+(j.val:ℝ)/M) (a+(j.val:ℝ)/M+(M:ℝ)⁻¹) := by
  let u := (t-a)*(M:ℝ)
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hu₀ : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ht.1) hMp.le
  have hu₁ : u ≤ M := by
    have h := mul_le_mul_of_nonneg_right (show t-a ≤ 1 by linarith [ht.2]) hMp.le
    simpa [u] using h
  let j : Fin (M+1) := ⟨⌊u⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hu₁)⟩
  refine ⟨j, ?_, ?_⟩
  · have hl := (div_le_iff₀ hMp).2 (Nat.floor_le hu₀)
    dsimp only [j]
    linarith
  · have hu := (lt_div_iff₀ hMp).mpr (Nat.lt_floor_add_one u)
    dsimp only [j]
    rw [add_div, one_div] at hu
    linarith

private theorem measure_airyRankedContinuousPathLaw_grid_upper_le
    (D : ℝ) (hD : 0 ≤ D)
    (hOsc : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ},
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) → ∀ a C : ℝ, 0 ≤ C →
      (∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
        Integrable (fun ω ↦ (X s ω-X t ω)^8) P ∧
        (∫ ω, (X s ω-X t ω)^8 ∂P) ≤ C*dist s t^4) → ∀ η : ℝ, 0 < η →
      P {ω | ∃ t ∈ Icc a (a+1), η < |X t ω-X a ω|} ≤ ENNReal.ofReal (D*C/η^8))
    (k : ℕ) (M : ℕ) (hM : 0 < M) (a u η p : ℝ) (hη : 0 < η) (hp : 0 ≤ p)
    (hOne : ∀ s : ℝ, airyRankedProcessLaw.real {x | u < x (k,s)} ≤ p) :
    let C := (549755814016:ℝ)*ouLocalAbsMomentConstant 4
    airyRankedContinuousPathLaw {f | ∃ t ∈ Icc a (a+1), u+η < f k t} ≤
      ENNReal.ofReal ((M+1:ℝ)*(p+D*C/(M:ℝ)^4/η^8)) := by
  intro C
  let ν := airyRankedContinuousPathLaw
  let b (j : Fin (M+1)) := a+(j.val:ℝ)/M
  let L := (M:ℝ)⁻¹
  let E (j : Fin (M+1)) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | u < f k (b j)} ∪ {f | ∃ t ∈ Icc (b j) (b j+L), η < |f k t-f k (b j)|}
  have hLp : 0 < L := inv_pos.mpr (by exact_mod_cast hM)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)
  have hSub : {f | ∃ t ∈ Icc a (a+1), u+η < f k t} ⊆ ⋃ j, E j := by
    rintro f ⟨t,ht,h⟩
    obtain ⟨j,hj⟩ := exists_grid_interval M hM a t ht
    refine mem_iUnion.mpr ⟨j, ?_⟩
    by_cases hk : u < f k (b j)
    · exact Or.inl hk
    · refine Or.inr ⟨t, hj, lt_of_lt_of_le ?_ (le_abs_self _)⟩
      linarith only [le_of_not_gt hk,h]
  have hAnchor (v : ℝ) : ν {f | u < f k v} ≤ ENNReal.ofReal p := by
    let A := {x : ℕ × ℝ → ℝ | u < x (k,v)}
    have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply _)
    change ν (airyRankedPathEvaluation ⁻¹' A) ≤ _
    rw [← Measure.map_apply measurable_airyRankedPathEvaluation mA, airyRankedContinuousPathLaw_map_eval,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hOne v)
  have hCell (j : Fin (M+1)) :
      ν {f | ∃ t ∈ Icc (b j) (b j+L), η < |f k t-f k (b j)|} ≤
        ENNReal.ofReal (D*C/(M:ℝ)^4/η^8) := by
    let X (t : ℝ) (f : ℕ → C(ℝ,ℝ)) := f k (b j+L*t)
    have hCont : ∀ᵐ f ∂ν, Continuous (fun t ↦ X t f) :=
      ae_of_all _ fun f ↦ (f k).continuous.comp (by fun_prop)
    have hMom (s t : ℝ) : Integrable (fun f ↦ (X s f-X t f)^8) ν ∧
        (∫ f, (X s f-X t f)^8 ∂ν) ≤ (C*L^4)*dist s t^4 := by
      have h := airyRankedContinuousPathLaw_eighthMoment k (b j+L*s) (b j+L*t)
      have hDist : dist (b j+L*s) (b j+L*t) = L*dist s t := by
        rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_of_pos hLp]
      rw [hDist,mul_pow,← mul_assoc] at h
      exact h
    have h := hOsc (P := ν) (X := X) hCont 0 (C*L^4) (mul_nonneg hC (pow_nonneg hLp.le _))
      (fun s _ t _ ↦ hMom s t) η hη
    have hIncl : {f | ∃ t ∈ Icc (b j) (b j+L), η < |f k t-f k (b j)|} ⊆
        {f | ∃ t ∈ Icc (0:ℝ) (0+1), η < |X t f-X 0 f|} := by
      rintro f ⟨t,ht,h⟩
      refine ⟨(t-b j)/L, ⟨div_nonneg (sub_nonneg.mpr ht.1) hLp.le, ?_⟩, ?_⟩
      · rw [zero_add, div_le_one hLp]
        linarith only [ht.2]
      · unfold X
        rw [mul_div_cancel₀ _ hLp.ne', mul_zero, add_zero, add_sub_cancel]
        exact h
    refine (measure_mono hIncl).trans (h.trans_eq ?_)
    congr 1
    unfold L
    rw [inv_pow,div_eq_mul_inv (D*C),← mul_assoc]
  have hE (j : Fin (M+1)) : ν (E j) ≤ ENNReal.ofReal (p+D*C/(M:ℝ)^4/η^8) :=
    (measure_union_le _ _).trans ((add_le_add (hAnchor (b j)) (hCell j)).trans_eq
      (ENNReal.ofReal_add hp (by positivity)).symm)
  refine (measure_mono hSub).trans ((measure_iUnion_le E).trans ?_)
  refine (tsum_le_tsum hE).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp

/-- A coarse one-time upper rank tail is uniform over any translated
unit interval, with exponential decay in the rank. The proof uses a fine
grid and the rank-uniform eighth increment moment. -/
theorem exists_airyRankedContinuousPathLaw_shortWindow_upper_tail {lo : ℝ}
    (hlo : 0 < lo) (hlo' : lo < airyClassicalRankConstant) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ a : ℝ,
      airyRankedContinuousPathLaw {f | ∃ t ∈ Icc a (a+1),
        -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) < f k t} ≤ ENNReal.ofReal (exp (-d*((k+1:ℕ):ℝ))) := by
  let lo' := (lo+airyClassicalRankConstant)/2
  let δ := lo'-lo
  have hLo : lo < lo' := by unfold lo'; linarith
  have hδ : 0 < δ := sub_pos.mpr hLo
  obtain ⟨c,hc,hTail⟩ := airyRankedProcessLaw_highRank_exponential_bounds_of_classical_band
    (hlo.trans hLo) (show lo' < airyClassicalRankConstant by unfold lo'; linarith)
    (show airyClassicalRankConstant < airyClassicalRankConstant+1 by linarith)
  obtain ⟨D,hD,hOsc⟩ := exists_measure_unitOscillation_le_of_eighthMoment
  let C := (549755814016:ℝ)*ouLocalAbsMomentConstant 4
  let B := D*C/δ^8
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)
  have hB : 0 ≤ B := by unfold B; positivity
  let d := c/4
  have hd : 0 < d := by unfold d; positivity
  have hAtTop : Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun k : ℕ ↦ exp (-d*((k+1:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_neg, neg_mul] using
      tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.const_mul_atBot hd).comp hAtTop)
  have hEvent : ∀ᶠ k : ℕ in atTop, 3*(1+B)*exp (-d*((k+1:ℕ):ℝ)) ≤ 1 := by
    have h := hExp.const_mul (3*(1+B))
    have h' := h.eventually_lt_const (show (3*(1+B))*0 < 1 by simp)
    exact h'.mono fun _ hk ↦ hk.le
  refine ⟨d,hd,?_⟩
  filter_upwards [hTail,hEvent] with k hTail hSmall
  intro a
  let K : ℝ := ((k+1:ℕ):ℝ)
  let H := K^(2/3:ℝ)
  let η := δ*H
  let q := exp ((c/2)*K)
  let M := ⌈q⌉₊
  have hK : 1 ≤ K := by unfold K; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hH : 1 ≤ H := one_le_rpow hK (by norm_num)
  have hη₀ : δ ≤ η := le_mul_of_one_le_right hδ.le hH
  have hη : 0 < η := hδ.trans_le hη₀
  have hq : 1 ≤ q := one_le_exp_iff.mpr (by positivity)
  have hM₀ : q ≤ (M:ℝ) := Nat.le_ceil _
  have hM : 0 < M := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hq)
  have hMUp : (M:ℝ)+1 ≤ 3*q := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hq)
    dsimp only [M]
    linarith only [h,hq]
  have hM2 : q^2 ≤ (M:ℝ)^4 := by
    calc
      q^2 ≤ (M:ℝ)^2 := pow_le_pow_left₀ (zero_le_one.trans hq) hM₀ _
      _ ≤ _ := pow_le_pow_right₀ (hq.trans hM₀) (by decide)
  have hSmallOsc : D*C/(M:ℝ)^4/η^8 ≤ B/q^2 := by
    have hPosM : (0:ℝ) < (M:ℝ)^4 := pow_pos (Nat.cast_pos.mpr hM) _
    have hPosη : 0 < δ^8 := pow_pos hδ _
    have hη8 := pow_le_pow_left₀ hδ.le hη₀ 8
    unfold B
    rw [div_div,div_div]
    apply div_le_div_of_nonneg_left (mul_nonneg hD hC)
      (mul_pos hPosη (pow_pos (zero_lt_one.trans_le hq) _))
    exact (mul_comm _ _).trans_le (mul_le_mul hM2 hη8 (pow_nonneg hδ.le _) hPosM.le)
  have hAt : ∀ s : ℝ, airyRankedProcessLaw.real {x | -lo'*H < x (k,s)} ≤ exp (-c*K) :=
    fun s ↦ by simpa only [neg_mul] using (hTail s).2
  have hGrid := measure_airyRankedContinuousPathLaw_grid_upper_le D hD hOsc k M hM a
    (-lo'*H) η (exp (-c*K)) hη (exp_nonneg _) hAt
  have hLevel : -lo'*H+η = -lo*H := by dsimp [η,δ]; ring
  rw [hLevel] at hGrid
  refine hGrid.trans (ENNReal.ofReal_le_ofReal ?_)
  have hExpQ : exp (-c*K) = 1/q^2 := by
    rw [one_div]
    unfold q
    rw [← exp_natCast_mul,← exp_neg]
    congr 1
    push_cast
    ring
  calc
    ((M:ℝ)+1)*(exp (-c*K)+D*C/(M:ℝ)^4/η^8) ≤
        (3*q)*(1/q^2+B/q^2) := by
      rw [hExpQ]
      exact mul_le_mul hMUp (add_le_add_right hSmallOsc _) (by positivity) (by positivity)
    _ = (3*(1+B))*exp (-d*K)*exp (-d*K) := by
      have hq' : q = (exp (d*K))^2 := by
        unfold q d
        rw [← exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hq',show -d*K = -(d*K) by ring, exp_neg]
      field_simp [exp_ne_zero]
    _ ≤ exp (-d*K) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall (exp_nonneg (-d*K))

/-- The coarse upper wall estimate for parabolic Airy lines, with the
parabola restored at the observation points. -/
theorem exists_parabolicAiryRankedPathLaw_shortWindow_upper_tail {lo : ℝ}
    (hlo : 0 < lo) (hlo' : lo < airyClassicalRankConstant) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ a : ℝ,
      parabolicAiryRankedPathLaw {f | ∃ t ∈ Icc a (a+1),
        -lo*((k+1:ℕ):ℝ)^(2/3:ℝ) < f k t+t^2} ≤ ENNReal.ofReal (exp (-d*((k+1:ℕ):ℝ))) := by
  obtain ⟨d,hd,h⟩ := exists_airyRankedContinuousPathLaw_shortWindow_upper_tail hlo hlo'
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with k hk
  intro a
  let b := -lo*((k+1:ℕ):ℝ)^(2/3:ℝ)
  let E : Set (ℕ → C(ℝ,ℝ)) := {f | ∃ t ∈ Icc a (a+1), b < f k t+t^2}
  have mE : MeasurableSet E := by
    let I := Icc a (a+1)
    let : Nonempty I := ⟨⟨a, le_rfl, by linarith⟩⟩
    obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq I
    have e : Eᶜ = ⋂ j : ℕ, {f | f k (r j).val+(r j).val^2 ≤ b} := by
      ext f
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt, Set.mem_iInter]
      constructor
      · exact fun h j ↦ h _ (r j).property
      · intro h t ht
        let g (x : I) := f k x.val+x.val^2
        have hg : Continuous g := ((f k).continuous.comp continuous_subtypeVal).add
          (continuous_subtypeVal.pow 2)
        exact hr.induction_on (p := fun x : I ↦ g x ≤ b) (⟨t,ht⟩ : I)
          (isClosed_le hg continuous_const) h
    apply MeasurableSet.of_compl
    rw [e]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (((ContinuousMap.measurable_eval (r j).val).comp (measurable_pi_apply k)).add_const _)
      measurable_const
  change parabolicAiryRankedPathLaw E ≤ _
  rw [parabolicAiryRankedPathLaw_eq_map,Measure.map_apply measurable_parabolicAiryRankedPathShift mE]
  rw [show parabolicAiryRankedPathShift ⁻¹' E =
    {f | ∃ t ∈ Icc a (a+1), b < f k t} by
      ext f
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, parabolicAiryRankedPathShift_apply, sub_add_cancel]]
  exact hk a

end HalfSpaceKPZ.Polymer
