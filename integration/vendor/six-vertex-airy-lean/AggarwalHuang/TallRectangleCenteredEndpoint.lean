import AggarwalHuang.TallRectangleEndpointRestriction

/-!
# Endpoint centering for Chapter 9

An admissible reference chosen from the finite net has a uniformly
bounded top because the discrete endpoint already has a full unit of
rank mass above its uniform lower bound. Recentring the reference at
its top preserves the rank modulus and the required tail envelope.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- The lower bound for the top of the selected continuum endpoint. -/
theorem tallEndpointMatches_top_ge {n k : ℕ} {B L U θ : ℝ}
    {G : ℝ → ℝ} {a : Fin n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hMass : (n:ℝ)/k = L^(3/2:ℝ))
    (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hG : TallRectangleEndpointProfile L U G) (ha : Antitone a)
    (hData : TallRectangleEndpointData k B a)
    (hMatch : TallEndpointMatches k θ G a) :
    -B-1 ≤ G 0 := by
  classical
  let η := θ/5+θ/5+θ/5
  let T := onScaleTime k
  let x (i : Fin n) := a i/(2*T^2)
  let i : Fin n := ⟨k-1,by omega⟩
  have hi : i.val+1 = k := Nat.sub_add_cancel hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hD : 0 < 2*T^2 := mul_pos (by norm_num) (sq_pos_of_pos (onScaleTime_pos hk))
  have hRank : onScaleRankHeight i.val = T^2 := by
    unfold onScaleRankHeight
    rw [show (i.val:ℝ)+1 = k by exact_mod_cast hi,onScaleTime_sq]
  have hLoc : -B*T^2-B*T^2 ≤ a i := by
    have h := (hData.1 i).1
    change -B*onScaleRankHeight i.val-B*T^2 ≤ a i at h
    rwa [hRank] at h
  have hXi : -B ≤ x i := by
    exact (le_div_iff₀ hD).mpr (by linarith only [hLoc])
  have hOrd : Antitone x := fun _ _ hij => div_le_div_of_nonneg_right (ha hij) hD.le
  have hTail : 1 ≤ tallEmpiricalTail k x (-B) := by
    have h := tallEmpiricalTail_lower (k := k) hOrd i hXi
    rw [show (i.val:ℝ)+1 = k by exact_mod_cast hi,div_self hk'.ne'] at h
    exact h
  have hH := (hMatch (-B)).2
  have hη : η < 1 := by dsimp [η]; linarith only [hθ.2]
  have hQ : 0 < tallEmpiricalTail k (tallRankReferenceSample G k n) (-B-η) := by
    change tallEmpiricalTail k x (-B) ≤
      tallEmpiricalTail k (tallRankReferenceSample G k n) (-B-η)+η at hH
    linarith only [hTail,hH,hη]
  unfold tallEmpiricalTail at hQ
  have hCard : 0 < (Finset.univ.filter fun j : Fin n =>
      -B-η ≤ tallRankReferenceSample G k n j).card := by
    have hp := (lt_div_iff₀ hk').mp hQ
    rw [zero_mul] at hp
    exact_mod_cast hp
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hCard
  have hj' : -B-η ≤ tallRankReferenceSample G k n j := (Finset.mem_filter.mp hj).2
  have hr := tallRectangleRank_mem (k := k) j
  rw [hMass] at hr
  have hTop := hG.2.1 ⟨le_rfl,hr.1.trans hr.2⟩ hr hr.1
  have hR := div_nonneg hr.1 hk'.le
  unfold tallRankReferenceSample at hj'
  linarith only [hj',hη,hTop,hR]

/-- Centring a rank profile translates its entire pushforward measure. -/
theorem tallRankProfileMeasure_map_sub_const
    {G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hG : AntitoneOn G (Icc 0 M)) (a : ℝ) :
    (tallRankProfileMeasure G M).map (fun z => z-a) =
      tallRankProfileMeasure (fun r => G r-a) M := by
  have hm : Measurable (fun z : ℝ => z-a) := measurable_id.sub_const a
  unfold tallRankProfileMeasure
  rw [Measure.map_map hm (measurable_tallRankProfile_of_antitoneOn hM hG)]
  rfl

theorem tallRankProfileMeasure_centered_tail
    {G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hG : AntitoneOn G (Icc 0 M))
    (a z : ℝ) :
    (tallRankProfileMeasure (fun r => G r-a) M).real (Ici z) =
      (tallRankProfileMeasure G M).real (Ici (z+a)) := by
  have hm : Measurable (fun w : ℝ => w-a) := measurable_id.sub_const a
  have he : (fun w : ℝ => w-a) ⁻¹' Ici z = Ici (z+a) := by
    ext x
    change z ≤ x-a ↔ z+a ≤ x
    exact le_sub_iff_add_le
  simp only [← tallRankProfileMeasure_map_sub_const hM hG a,measureReal_def,
    Measure.map_apply hm measurableSet_Ici,he]

/-- The centred reference endpoints satisfy the support, right-tail,
and gap conditions used in Assumptions 9.7, 9.9 and 9.10. -/
theorem centered_tallRectangleEndpoint_chapter9
    {L U D : ℝ} {G : ℝ → ℝ} (hL : 1 ≤ L) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hTop : -D ≤ G 0) (hG : TallRectangleEndpointProfile L U G) :
    let M := L^(3/2:ℝ)
    let H (r : ℝ) := G r-G 0
    let ν := tallRankProfileMeasure H M
    ν.real univ = M ∧ ν (Icc (-(2*U)*L) 0)ᶜ = 0 ∧
      (∀ z ≤ -1, ν.real (Ici z) ≤ U*(1+D)^(3/2:ℝ)*|z|^(3/2:ℝ)) ∧
      invertedHeight ν 0 = 0 ∧
      ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M, r ≤ s →
        invertedHeight ν r-invertedHeight ν s ≤ U*(s^(2/3:ℝ)-r^(2/3:ℝ)) := by
  let M := L^(3/2:ℝ)
  let H (r : ℝ) := G r-G 0
  let ν := tallRankProfileMeasure H M
  let ν₀ := tallRankProfileMeasure G M
  have hM : 0 < M := by dsimp [M]; positivity
  have hM0 : (0:ℝ) ∈ Icc 0 M := ⟨le_rfl,hM.le⟩
  have hOrd : AntitoneOn G (Icc 0 M) := hG.2.1
  have hH : AntitoneOn H (Icc 0 M) := fun _ hr _ hs h => sub_le_sub_right (hOrd hr hs h) _
  have hC : ContinuousOn H (Icc 0 M) := hG.1.sub continuousOn_const
  have hFun := measurable_tallRankProfile_of_antitoneOn hM.le hH
  have hFin : ν₀ univ ≠ ∞ := by
    have hT := hG.2.2.2.2.1
    change (ν₀ univ).toReal = M at hT
    intro h
    rw [h,ENNReal.toReal_top] at hT
    exact hM.ne' hT.symm
  have hScale (z : ℝ) (hz : z ≤ -1) : |z|^(3/2:ℝ) ≥ 1 := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [abs_of_nonpos (by linarith only [hz])]
    linarith only [hz]
  have hD1 : 1 ≤ (1+D)^(3/2:ℝ) := Real.one_le_rpow (le_add_of_nonneg_right hD) (by norm_num)
  refine ⟨tallRankProfileMeasure_total hM.le hFun,tallRankProfileMeasure_supported hFun ?_,?_,?_,?_⟩
  · intro r hr
    have hrange := (hG.2.2.1 r hr).1
    have htop := (hG.2.2.1 0 hM0).2
    have hUL := mul_le_mul_of_nonneg_left hL hU
    exact ⟨by change -(2*U)*L ≤ G r-G 0; nlinarith only [hrange,htop,hUL],
      sub_nonpos.mpr (hOrd hM0 hr hr.1)⟩
  · intro z hz
    change (tallRankProfileMeasure (fun r => G r-G 0) M).real (Ici z) ≤ _
    rw [tallRankProfileMeasure_centered_tail hM.le hOrd]
    by_cases hz' : z+G 0 ≤ -1
    · have hTail := hG.2.2.2.2.2.2.1 _ hz'
      have hw : |z+G 0| ≤ (1+D)*|z| := by
        rw [abs_of_nonpos (by linarith only [hz']),abs_of_nonpos (by linarith only [hz])]
        nlinarith only [hTop,mul_nonneg hD (show 0 ≤ -z-1 by linarith only [hz])]
      have hP := Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num : (0:ℝ) ≤ 3/2)
      rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hP
      exact hTail.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hP hU)
    · have hFin' : ν₀ (Ici (-1)) ≠ ∞ :=
        ne_top_of_le_ne_top hFin (measure_mono (subset_univ _))
      have hTail := (measureReal_mono (μ := ν₀) (Ici_subset_Ici.mpr (le_of_not_ge hz')) hFin').trans
        (hG.2.2.2.2.2.2.1 (-1) le_rfl)
      simp only [abs_neg,abs_one,Real.one_rpow,mul_one] at hTail
      have hA : U ≤ U*(1+D)^(3/2:ℝ) := le_mul_of_one_le_right hU hD1
      exact hTail.trans (hA.trans (le_mul_of_one_le_right (by positivity) (hScale z hz)))
  · rw [invertedHeight_tallRankProfileMeasure hM hC hH hM0]
    exact sub_self _
  · intro r hr s hs hrs
    rw [invertedHeight_tallRankProfileMeasure hM hC hH hr,
      invertedHeight_tallRankProfileMeasure hM hC hH hs]
    simpa only [H,sub_sub_sub_cancel_right] using hG.2.2.2.1 r hr s hs hrs

end

end AggarwalHuang
