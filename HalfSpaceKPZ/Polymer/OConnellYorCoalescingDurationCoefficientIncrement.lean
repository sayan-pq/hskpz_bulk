module

public import HalfSpaceKPZ.Polymer.OConnellYorOccupationDurationPrefix
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationDurationStrip
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationEndpointIncrement
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCoefficient

/-! # Geometric increments of the ordered coefficients at moving durations -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped NNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private def oyCutOccupation {m r L : ℕ} (N ℓ : ℕ) (s : ℝ)
    (a b : ↥(oyBoundedConfigurations m L)) (q z : Fin (r+1) → ℝ) : ℝ :=
  (oyJumpSimplex (r+1) 0 s).indicator (fun q ↦ oyDiffusivePinnedOccupation N s q a b ℓ z) q

private theorem integrable_oyCutOccupation_square_spatial {m r L N ℓ : ℕ} (hN : 0 < N)
    (hℓ : L ≤ ℓ) (s : ℝ) (a b : ↥(oyBoundedConfigurations m L)) (q : Fin (r+1) → ℝ) :
    Integrable (fun z ↦ (oyCutOccupation N ℓ s a b q z)^2) := by
  by_cases hq : q ∈ oyJumpSimplex (r+1) 0 s
  · simp only [oyCutOccupation,indicator_of_mem hq]
    exact (integral_sq_oyDiffusiveWeightedOccupation_eq hN ℓ hℓ q
      (fun c ↦ oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q s a.val b.val (fun j ↦ (c j).val))).1
  · simp only [oyCutOccupation,indicator_of_notMem hq,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact integrable_zero _ _ volume

private theorem integral_sq_oyCutOccupation {m r L N ℓ : ℕ} (s : ℝ)
    (a b : ↥(oyBoundedConfigurations m L)) (q : Fin (r+1) → ℝ) :
    (∫ z, (oyCutOccupation N ℓ s a b q z)^2) =
      (oyJumpSimplex (r+1) 0 s).indicator (fun q ↦ ∫ z, (oyDiffusivePinnedOccupation N s q a b ℓ z)^2) q := by
  by_cases hq : q ∈ oyJumpSimplex (r+1) 0 s
  · simp only [oyCutOccupation,indicator_of_mem hq]
  · simp only [oyCutOccupation,indicator_of_notMem hq,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]

private theorem norm_sq_oyCoalescingWick_coefficient_duration_sub_eq {m r N k : ℕ}
    (hN : 0 < N) (hk : k+m ≤ N^2) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    let F (s : ℝ) := oyCutOccupation (r := r) N (N^2) s (oyCoalescingStartPin m k) (oyCoalescingEndPin m k)
    let J (q : Fin (r+1) → ℝ) := ∫ z, (F s q z-F s' q z)^2
    Integrable J ∧
      ‖orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k s)-
        orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k s')‖^2 = ∫ q, J q := by
  intro F J
  let X := Fin (r+1) → ℝ × ℝ
  let Z := Fin (r+1) → ℝ
  let e : X ≃ᵐ Z × Z := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (r+1))
  have hMP : MeasurePreserving e volume volume := volume_measurePreserving_arrowProdEquivProdArrow _ _ _
  let A := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k s)
  let B := orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k s')
  let H (p : Z × Z) := (F s p.2 p.1-F s' p.2 p.1)^2
  have he (v : ℝ) (p : X) : F v (e p).2 (e p).1 = oyCoalescingOrderCoefficient m r N k v p := by
    have hM : (e p).2 ∈ oyJumpSimplex (r+1) 0 v ↔ p ∈ oyCoalescingTimeSupport (r+1) v := by
      unfold e oyJumpSimplex oyCoalescingTimeSupport orderedSimplex
      simp only [mem_inter_iff,mem_iInter]
      rfl
    by_cases h : p ∈ oyCoalescingTimeSupport (r+1) v
    · simp only [F,oyCutOccupation,oyCoalescingOrderCoefficient,indicator_of_mem h,
        indicator_of_mem (hM.mpr h)]
      rfl
    · simp only [F,oyCutOccupation,oyCoalescingOrderCoefficient,indicator_of_notMem h,
        indicator_of_notMem (fun hh ↦ h (hM.mp hh))]
  have hEq : (fun z ↦ ((A-B).val z)^2) =ᵐ[volume] H ∘ e := by
    filter_upwards [Lp.coeFn_sub A.val B.val,ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hk hs,
      ae_oyCoalescingOrderCoefficient_eq_actual (r := r) hN hk hs'] with z hz hA hB
    change ((A-B).val z)^2 = (F s (e z).2 (e z).1-F s' (e z).2 (e z).1)^2
    rw [show (A-B).val z = A.val z-B.val z from hz,show A.val z = _ from hA,
      show B.val z = _ from hB,he,he]
  have hI := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (A-B).val)).mp (Lp.memLp _)
  have hIH : Integrable H := (hMP.integrable_comp_emb e.measurableEmbedding).mp (hI.congr hEq)
  refine ⟨hIH.integral_prod_right,?_⟩
  calc
    ‖A-B‖^2 = ∫ z : X, ((A-B).val z)^2 := by
      change ‖(A-B).val‖^2 = _
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [Real.inner_apply,pow_two]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ mul_comm _ _
    _ = ∫ z : X, H (e z) := integral_congr_ae hEq
    _ = ∫ p, H p := hMP.integral_comp' H
    _ = _ := integral_prod_symm H hIH

private theorem duration_strip_width_rpow {δ e d₀ β w : ℝ}
    (hδ : 0 ≤ δ) (he : 0 < e) (he₁ : e ≤ 1) (hβ : β ≤ 1/4)
    (hw : 0 ≤ w) (hwe : w ≤ δ+e) (hδq : δ^(1/4:ℝ) = d₀^(1/4:ℝ)*e^β) :
    w^(1/4:ℝ) ≤ 2*(d₀^(1/4:ℝ)+1)*e^β := by
  have hE : e^(1/4:ℝ) ≤ e^β := rpow_le_rpow_of_exponent_ge he he₁ hβ
  have hPow (v : ℝ) (hv : 0 ≤ v) : (2*v)^(1/4:ℝ) ≤ 2*v^(1/4:ℝ) := by
    rw [Real.mul_rpow (by norm_num) hv]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hv _)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  rcases le_total e δ with h | h
  · refine ((rpow_le_rpow hw (by linarith only [hwe,h] : w ≤ 2*δ) (by norm_num : (0:ℝ) ≤ 1/4)).trans
      (hPow δ hδ)).trans ?_
    rw [hδq]
    nlinarith only [rpow_pos_of_pos he β]
  · refine ((rpow_le_rpow hw (by linarith only [hwe,h] : w ≤ 2*e) (by norm_num : (0:ℝ) ≤ 1/4)).trans
      (hPow e he.le)).trans ?_
    refine (mul_le_mul_of_nonneg_left hE (by norm_num)).trans ?_
    have hD : 0 ≤ d₀^(1/4:ℝ) := by
      rw [show d₀^(1/4:ℝ) = δ^(1/4:ℝ)/e^β by apply (eq_div_iff (rpow_pos_of_pos he β).ne').2; exact hδq.symm]
      exact div_nonneg (rpow_nonneg hδ _) (rpow_pos_of_pos he β).le
    nlinarith only [mul_nonneg hD (rpow_pos_of_pos he β).le]


private theorem integral_sq_oyCutOccupation_sub_on_late_le {m r L N ℓ : ℕ}
    (hN : 0 < N) (hℓ : L ≤ ℓ) {s s' T v : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hsT : s ≤ T) (hs'T : s' ≤ T)
    (a b : ↥(oyBoundedConfigurations m L)) (hab : ∀ i, a.val.level i ≤ b.val.level i)
    (hJ : Integrable (fun q : Fin (r+1) → ℝ ↦ ∫ z, (oyCutOccupation N ℓ s a b q z -
      oyCutOccupation N ℓ s' a b q z)^2)) :
    (∫ q in oyJumpSimplex (r+1) 0 T ∩ {q | v < q (Fin.last r)},
      ∫ z, (oyCutOccupation N ℓ s a b q z-oyCutOccupation N ℓ s' a b q z)^2) ≤
      2*(∫ q in oyJumpSimplex (r+1) 0 s ∩ {q | v < q (Fin.last r)},
          ∫ z, (oyDiffusivePinnedOccupation N s q a b ℓ z)^2) +
      2*(∫ q in oyJumpSimplex (r+1) 0 s' ∩ {q | v < q (Fin.last r)},
          ∫ z, (oyDiffusivePinnedOccupation N s' q a b ℓ z)^2) := by
  let Z := Fin (r+1) → ℝ
  let F (u : ℝ) (q : Z) := ∫ z, (oyCutOccupation N ℓ u a b q z)^2
  let J (q : Z) := ∫ z, (oyCutOccupation N ℓ s a b q z-oyCutOccupation N ℓ s' a b q z)^2
  let V : Set Z := {q | v < q (Fin.last r)}
  let S := oyJumpSimplex (r+1) 0 T ∩ V
  have hDom (q : Z) : J q ≤ 2*F s q+2*F s' q := by
    let X := oyCutOccupation N ℓ s a b q
    let Y := oyCutOccupation N ℓ s' a b q
    have hX := integrable_oyCutOccupation_square_spatial hN hℓ s a b q
    have hY := integrable_oyCutOccupation_square_spatial hN hℓ s' a b q
    have hB : Integrable (fun z ↦ 2*(X z)^2+2*(Y z)^2) := (hX.const_mul 2).add (hY.const_mul 2)
    calc
      _ ≤ ∫ z, 2*(X z)^2+2*(Y z)^2 := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun z ↦ sq_nonneg _)) hB
        exact ae_of_all _ (fun z ↦ by nlinarith [sq_nonneg (X z+Y z)])
      _ = _ := by rw [integral_add (hX.const_mul 2) (hY.const_mul 2),integral_const_mul,integral_const_mul]
  have hF (u : ℝ) (hu : 0 < u) : Integrable (F u) := by
    simp_rw [F,integral_sq_oyCutOccupation]
    exact (integrable_indicator_iff (isOpen_oyJumpSimplex _ _ _).measurableSet).2
      (integrableOn_pinnedOccupation_spatialSquare hN hℓ hu a b hab)
  have hLip : (∫ q in S,J q) ≤ 2*(∫ q in S,F s q)+2*(∫ q in S,F s' q) := by
    calc
      _ ≤ ∫ q in S, 2*F s q+2*F s' q := integral_mono_ae hJ.restrict
        (((hF s hs).const_mul 2).add ((hF s' hs').const_mul 2)).restrict (ae_of_all _ hDom)
      _ = _ := by
        rw [integral_add ((hF s hs).const_mul 2).restrict ((hF s' hs').const_mul 2).restrict,
          integral_const_mul,integral_const_mul]
  have hExact (u : ℝ) (hu : u ≤ T) : (∫ q in S, F u q) =
      ∫ q in oyJumpSimplex (r+1) 0 u ∩ V, ∫ z, (oyDiffusivePinnedOccupation N u q a b ℓ z)^2 := by
    simp_rw [F,integral_sq_oyCutOccupation]
    rw [integral_indicator (isOpen_oyJumpSimplex _ _ _).measurableSet,Measure.restrict_restrict
      (isOpen_oyJumpSimplex _ _ _).measurableSet]
    have he : oyJumpSimplex (r+1) 0 u ∩ S = oyJumpSimplex (r+1) 0 u ∩ V := by
      ext q
      constructor
      · exact fun h ↦ ⟨h.1,h.2.2⟩
      · exact fun h ↦ ⟨h.1,⟨h.1.1,fun j ↦ ⟨(h.1.2 j).1,(h.1.2 j).2.trans_le hu⟩⟩,h.2⟩
    rw [he]
  rw [hExact s hsT,hExact s' hs'T] at hLip
  exact hLip

/-- Compact-uniform quantitative increments in the actual ordered chaos on
one ambient bridge with fixed consecutive terminal indices. All geometric
rates are available simultaneously after shrinking the gap cutoff. -/
theorem exists_eventually_norm_sq_oyCoalescingWick_coefficient_duration_sub_le_geometric
    (m : ℕ) {t R B ρ : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ}, k+m ≤ N^2 →
      |oyConsecutivePinCenter N t k| ≤ R → ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x-y| ≤ 1 → ∀ r : ℕ,
        ‖orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k (t+x/√(N:ℝ))) -
          orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k (t+y/√(N:ℝ)))‖^2 ≤
            C*ρ^r*|x-y|^(oyConsecutiveEndpointMomentExponent (m+1)) := by
  obtain ⟨A,D,hA,hD,hEarly⟩ := exists_eventually_integral_prefix_sq_oyDiffusivePinnedOccupation_duration_sub_le
    (Nat.succ_pos m) ht hR hB
  obtain ⟨G,hG,hGap⟩ := geometric_initialGap_bound (show 0 < 2*t by positivity) hD hρ
  obtain ⟨H,hH,hLate⟩ := exists_eventually_integral_sq_oyDiffusivePinnedOccupation_upperStrip_duration_le_geometric
    (R := R) (Nat.succ_pos m) ht hρ
  let d₀ := min 1 (t/8)
  let p := oyConsecutiveExitExponent (m+1)+1
  let γ := oyConsecutiveEndpointMomentExponent (m+1)
  let U₀ := (A/d₀^p)^2*G
  let V₀ := 2*H*(d₀^(1/4:ℝ)+1)
  have hp : 0 < p := Nat.succ_pos _
  have hd₀ : 0 < d₀ := lt_min zero_lt_one (by positivity)
  have hγ : γ ≤ 1/4 := by
    have hp' : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
    unfold γ oyConsecutiveEndpointMomentExponent
    change 1/(8*(p:ℝ)) ≤ 1/4
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hp'])
  refine ⟨U₀+4*V₀,by unfold U₀ V₀; positivity,?_⟩
  have hS : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hEarly,hLate,hS.eventually_ge_atTop (16*B/t),eventually_gt_atTop (0:ℕ)]
    with N hEarlyN hLateN hLarge hN
  intro k hk hCenter x y hx hy he₁ r
  let s := t+x/√(N:ℝ)
  let s' := t+y/√(N:ℝ)
  let e := |x-y|
  have hRoot : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hRoot₁ : 1 ≤ √(N:ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hN)
  have hOffset (z : ℝ) (hz : |z| ≤ B) : |z/√(N:ℝ)| ≤ t/16 := by
    rw [abs_div,abs_of_pos hRoot]
    apply (div_le_iff₀ hRoot).mpr
    have h := (div_le_iff₀ ht).mp hLarge
    linarith only [hz,h]
  have hs : t/2 ≤ s := by unfold s; linarith only [ht,(abs_le.mp (hOffset x hx)).1]
  have hs' : t/2 ≤ s' := by unfold s'; linarith only [ht,(abs_le.mp (hOffset y hy)).1]
  have hsT : s ≤ 2*t := by unfold s; linarith only [ht,(abs_le.mp (hOffset x hx)).2]
  have hs'T : s' ≤ 2*t := by unfold s'; linarith only [ht,(abs_le.mp (hOffset y hy)).2]
  have hs₀ := (half_pos ht).trans_le hs
  have hs'₀ := (half_pos ht).trans_le hs'
  have hΔ : |s-s'| ≤ t/8 := by
    have h := abs_sub (x/√(N:ℝ)) (y/√(N:ℝ))
    unfold s s'
    rw [show t+x/√(N:ℝ)-(t+y/√(N:ℝ)) = x/√(N:ℝ)-y/√(N:ℝ) by ring]
    exact h.trans (by linarith only [hOffset x hx,hOffset y hy])
  have hΔe : |s-s'| ≤ e := by
    unfold s s'
    rw [show t+x/√(N:ℝ)-(t+y/√(N:ℝ)) = (x-y)/√(N:ℝ) by ring, abs_div,abs_of_pos hRoot]
    exact div_le_self (abs_nonneg _) hRoot₁
  by_cases he₀ : e = 0
  · have hxy : x = y := sub_eq_zero.mp (abs_eq_zero.mp he₀)
    rw [hxy,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have he : 0 < e := lt_of_le_of_ne (abs_nonneg _) (Ne.symm he₀)
  obtain ⟨δ,hδ,hδ₀,hCut,hPow⟩ := exists_occupation_increment_cutoff hp hd₀ he he₁
  have hδ₁ : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  let a := oyCoalescingStartPin m k
  let b := oyCoalescingEndPin m k
  have hab (i : Fin (m+1)) : a.val.level i ≤ b.val.level i := by
    simp [a,b,oyCoalescingStartPin,oyCoalescingEndPin,oyConsecutiveParticleConfiguration]
  let base := min s s'-δ
  let U := oyJumpSimplex (r+1) 0 (2*t)
  let P := U ∩ {q | q (Fin.last r) ≤ base}
  let Q := U ∩ {q | base < q (Fin.last r)}
  let F (v : ℝ) := oyCutOccupation (r := r) N (N^2) v a b
  let J (q : Fin (r+1) → ℝ) := ∫ z, (F s q z-F s' q z)^2
  obtain ⟨hJ,hEq⟩ := norm_sq_oyCoalescingWick_coefficient_duration_sub_eq (r := r) hN hk hs₀ hs'₀
  have hU : MeasurableSet U := (isOpen_oyJumpSimplex _ _ _).measurableSet
  have hQ : MeasurableSet Q := hU.inter (measurableSet_lt measurable_const (measurable_pi_apply _))
  have hSplit : P ∪ Q = U := by
    ext q
    simp only [P,Q,Set.mem_union,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦ (le_or_gt (q (Fin.last r)) base).elim
      (fun hh ↦ Or.inl ⟨h,hh⟩) (fun hh ↦ Or.inr ⟨h,hh⟩)⟩
  have hDis : Disjoint P Q := Set.disjoint_left.mpr fun q hP hQ ↦
    (show q (Fin.last r) ≤ base from hP.2).not_gt (show base < q (Fin.last r) from hQ.2)
  have hJU : (∫ q,J q) = ∫ q in U,J q := by
    rw [← integral_indicator hU]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq]
    · have hOut (v : ℝ) (hv : v ≤ 2*t) : q ∉ oyJumpSimplex (r+1) 0 v := fun h ↦ hq
        ⟨h.1,fun i ↦ ⟨(h.2 i).1,(h.2 i).2.trans_le hv⟩⟩
      simp only [J,F,oyCutOccupation,indicator_of_notMem (hOut s hsT),
        indicator_of_notMem (hOut s' hs'T),sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
        integral_zero,indicator_of_notMem hq]
  have hEarly' : (∫ q in P,J q) ≤ U₀*ρ^r*e^γ := by
    have heq : (∫ q in P,J q) = ∫ q in P,∫ z,(oyDiffusivePinnedOccupation N s q a b (N^2) z-
        oyDiffusivePinnedOccupation N s' q a b (N^2) z)^2 := by
      apply setIntegral_congr_fun (hU.inter (measurableSet_le (measurable_pi_apply _) measurable_const))
      intro q hq
      have hqs : q (Fin.last r) < s :=
        lt_of_le_of_lt hq.2 ((sub_lt_self _ hδ).trans_le (min_le_left _ _))
      have hqs' : q (Fin.last r) < s' :=
        lt_of_le_of_lt hq.2 ((sub_lt_self _ hδ).trans_le (min_le_right _ _))
      have hMem (v : ℝ) (hv : q (Fin.last r) < v) : q ∈ oyJumpSimplex (r+1) 0 v :=
        ⟨hq.1.1,fun i ↦ ⟨(hq.1.2 i).1,(hq.1.1.monotone (Fin.le_last i)).trans_lt hv⟩⟩
      simp only [J,F,oyCutOccupation,indicator_of_mem (hMem s hqs),indicator_of_mem (hMem s' hqs')]
    rw [heq]
    have h := hEarlyN hδ hδ₁ hk hCenter a b rfl rfl x y hx hy hs hs' r
    let M := D^(r+1)*√(2*t)*(∫ q in U,oyInverseSqrtGapProduct 0 (2*t) q)
    have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    calc
      _ ≤ ((A/δ^p)*e)^2*M := h.trans_eq (by unfold M; ring)
      _ ≤ ((A/d₀^p)^2*e^γ)*(G*ρ^r) := mul_le_mul (hCut A hA.le) (hGap r) hM (by positivity)
      _ = _ := by unfold U₀; ring
  have hWidth (v : ℝ) (hv : v = s ∨ v = s') :
      0 < v-base ∧ v-base ≤ v/2 ∧ v-base ≤ δ+e := by
    have hV : t/2 ≤ v := hv.elim (fun h ↦ h ▸ hs) (fun h ↦ h ▸ hs')
    have hMin : min s s' ≤ v := hv.elim (fun h ↦ h ▸ min_le_left _ _) (fun h ↦ h ▸ min_le_right _ _)
    have hWin : v-min s s' ≤ |s-s'| := by
      rcases le_total s s' with hle | hle
      · rw [min_eq_left hle]
        rcases hv with rfl | rfl
        · rw [sub_self]; exact abs_nonneg _
        · rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [min_eq_right hle]
        rcases hv with rfl | rfl
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [sub_self]; exact abs_nonneg _
    have hδt : δ ≤ t/8 := hδ₀.trans (min_le_right _ _)
    unfold base
    exact ⟨by linarith only [hMin,hδ],by linarith only [hδt,hΔ,hWin,hV],by linarith only [hWin,hΔe]⟩
  have hLateAt (v : ℝ) (hv : v=s ∨ v=s') :
      (∫ q in oyJumpSimplex (r+1) 0 v ∩ {q | base < q (Fin.last r)},
        ∫ z,(oyDiffusivePinnedOccupation N v q a b (N^2) z)^2) ≤ V₀*ρ^r*e^γ := by
    obtain ⟨hW,hW₁,hW₂⟩ := hWidth v hv
    have hvT : t/2 ≤ v ∧ v ≤ 2*t := hv.elim (fun h ↦ h ▸ ⟨hs,hsT⟩) (fun h ↦ h ▸ ⟨hs',hs'T⟩)
    have h := hLateN hk hCenter a b rfl rfl hvT.1 hvT.2 hW hW₁ r
    rw [sub_sub_cancel] at h
    have hPow' := duration_strip_width_rpow hδ.le he he₁ hγ hW.le hW₂ hPow
    exact h.trans ((mul_le_mul_of_nonneg_left hPow' (by positivity : 0 ≤ H*ρ^r)).trans_eq (by unfold V₀; ring))
  have hLate' : (∫ q in Q,J q) ≤ 4*V₀*ρ^r*e^γ := by
    have h := integral_sq_oyCutOccupation_sub_on_late_le (v := base) hN hk hs₀ hs'₀ hsT hs'T a b hab hJ
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (hLateAt s (Or.inl rfl)) (by norm_num : 0 ≤ (2:ℝ)))
      (mul_le_mul_of_nonneg_left (hLateAt s' (Or.inr rfl)) (by norm_num : 0 ≤ (2:ℝ)))).trans_eq (by ring))
  change ‖orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k s)-
    orderedWienerCoefficient (r+1) (oyCoalescingWickPartition m N k s')‖^2 ≤ (U₀+4*V₀)*ρ^r*e^γ
  rw [hEq,hJU,← hSplit,setIntegral_union hDis hQ hJ.integrableOn hJ.integrableOn]
  exact (add_le_add hEarly' hLate').trans_eq (by ring)

end HalfSpaceKPZ.Polymer
