module

public import HalfSpaceKPZ.Polymer.FullSpaceSpatialChaining
public import HalfSpaceKPZ.Polymer.FullSpaceParabolicProfile

/-! # The narrow-wedge spatial modulus and parabolic upper envelope -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A two-sided shrinking interval around zero has a uniform exponential
modulus-tail bound, with radius `A⁻⁴` and modulus threshold `B*L/A`. -/
theorem exists_fullSHESpatialOrigin_modulus_exp_bound_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c B L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < L₀ ∧
      ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ A L : ℝ, 1 ≤ A → L₀ ≤ L →
      whiteNoiseLaw {ω | ∃ x : ℝ, |x| ≤ 1/A^4 ∧ B*L/A <
        |fullSHEFixedTimeSpatialHeight ht F x ω-fullSHEFixedTimeSpatialHeight ht F 0 ω|} ≤
      ENNReal.ofReal (C*exp (-c*L*A)) := by
  obtain ⟨C,c,B,L₀,hC,hc,hB,hL₀,hTail⟩ :=
    exists_fullSHESpatialWindow_modulus_exp_bound_of_crossoverLaw F mF hLaw
  refine ⟨2*C,c,2*B,max L₀ 192,by positivity,hc,by positivity,
    hL₀.trans_le (le_max_left _ _),?_⟩
  intro t ht ht₀ A L hA hL
  let δ := 1/A^4
  let H := fullSHEFixedTimeSpatialHeight ht F
  have hA₀ : 0 < A := by linarith
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using one_le_pow₀ hA (n := 4))
  have hL' : L₀ ≤ L := (le_max_left _ _).trans hL
  have hL₁ : 64*(2+1) ≤ L := (by norm_num : 64*(2+1:ℝ) ≤ 192).trans
    ((le_max_right _ _).trans hL)
  let Bnd := B*L/A
  let U := {ω | ∃ x ∈ Icc (-δ) 0, Bnd < |H x ω-H (-δ) ω|}
  let V := {ω | ∃ x ∈ Icc 0 δ, Bnd < |H x ω-H 0 ω|}
  have hu : whiteNoiseLaw U ≤ ENNReal.ofReal (C*exp (-c*L*A)) := by
    have h' : |-δ|+1 ≤ 2 := by rw [abs_neg,abs_of_pos hδ]; linarith
    have hh := hTail ht ht₀ (-δ) 2 A L h' hA hL' hL₁
    change whiteNoiseLaw {ω | ∃ x ∈ Icc (-δ) (-δ+δ), Bnd < |H x ω-H (-δ) ω|} ≤ _ at hh
    simpa only [neg_add_cancel] using hh
  have hv : whiteNoiseLaw V ≤ ENNReal.ofReal (C*exp (-c*L*A)) := by
    have hh := hTail ht ht₀ 0 2 A L (by norm_num) hA hL' hL₁
    simpa only [zero_add] using hh
  refine ((measure_mono (t := U ∪ V) ?_).trans (measure_union_le _ _)).trans ?_
  · rintro ω ⟨x,hx,hbad⟩
    have hT : (2*B)*L/A = Bnd+Bnd := by unfold Bnd; ring
    rw [hT] at hbad
    by_cases hx₀ : 0 ≤ x
    · right
      refine ⟨x,⟨hx₀,(abs_le.mp hx).2⟩,?_⟩
      have hnn : 0 ≤ Bnd := by unfold Bnd; exact div_nonneg (mul_nonneg hB.le (hL₀.trans_le hL').le) hA₀.le
      linarith
    · by_contra hGood
      have hx' : x ∈ Icc (-δ) 0 := ⟨(abs_le.mp hx).1,le_of_not_ge hx₀⟩
      have hzero : (0:ℝ) ∈ Icc (-δ) 0 := ⟨by linarith,le_rfl⟩
      have h₁ : |H x ω-H (-δ) ω| ≤ Bnd := le_of_not_gt fun hn => hGood (Or.inl ⟨x,hx',hn⟩)
      have h₂ : |H 0 ω-H (-δ) ω| ≤ Bnd := le_of_not_gt fun hn => hGood (Or.inl ⟨0,hzero,hn⟩)
      have ht := abs_sub_le (H x ω) (H (-δ) ω) (H 0 ω)
      rw [abs_sub_comm (H (-δ) ω) (H 0 ω)] at ht
      linarith
  · refine (add_le_add hu hv).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- Uniform in large positive durations, the scaled origin modulus tends
to zero in probability on shrinking spatial intervals. -/
theorem fullSHESpatialOrigin_modulus_inProbability_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      whiteNoiseLaw {ω | ∃ x : ℝ, |x| ≤ δ ∧ ε <
        |fullSHEFixedTimeSpatialHeight ht F x ω-fullSHEFixedTimeSpatialHeight ht F 0 ω|} ≤
      ENNReal.ofReal p := by
  obtain ⟨C,c,B,L₀,hC,hc,hB,hL₀,hTail⟩ :=
    exists_fullSHESpatialOrigin_modulus_exp_bound_of_crossoverLaw F mF hLaw
  let L := L₀
  have hCL : -c*L < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hL₀
  have hE : Tendsto (fun n : ℕ => C*exp (-c*L*(n:ℝ))) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => -c*L*(n:ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hCL).mpr tendsto_natCast_atTop_atTop
    simpa only [mul_zero,Function.comp_def] using (tendsto_exp_atBot.comp hN).const_mul C
  have hM := tendsto_const_div_atTop_nhds_zero_nat (B*L)
  have hAll : ∀ᶠ n : ℕ in atTop, C*exp (-c*L*(n:ℝ)) < p ∧ B*L/(n:ℝ) < ε ∧ 1 ≤ n :=
    (hE.eventually_lt_const hp).and ((hM.eventually_lt_const hε).and (eventually_ge_atTop 1))
  obtain ⟨n,hn⟩ := hAll.exists
  let A : ℝ := n
  have hA : 1 ≤ A := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn.2.2
  have hA₀ : 0 < A := by linarith
  refine ⟨1/A^4,by positivity,?_⟩
  intro t ht hκ
  refine ((measure_mono (t := {ω | ∃ x : ℝ, |x| ≤ 1/A^4 ∧ B*L/A <
     |fullSHEFixedTimeSpatialHeight ht F x ω-fullSHEFixedTimeSpatialHeight ht F 0 ω|}) ?_).trans
    (hTail ht hκ A L hA le_rfl)).trans (ENNReal.ofReal_le_ofReal hn.1.le)
  rintro ω ⟨x,hx,hb⟩
  exact ⟨x,hx,hn.2.1.trans hb⟩

/-- The parabolically corrected scaled height has a uniform upper tail on
its first unit interval. -/
theorem exists_fullSHEParabolicSpatialHeight_unitUpperTail_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
      ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) → ∀ r : ℝ, r₀ ≤ r →
      whiteNoiseLaw {ω | ∃ x ∈ Icc (0:ℝ) 1, r < fullSHEParabolicSpatialHeight ht F x ω} ≤
      ENNReal.ofReal (C*exp (-c*r)) := by
  obtain ⟨C,c,B,L₀,hC,hc,hB,hL₀,hOsc⟩ :=
    exists_fullSHESpatialWindow_modulus_exp_bound_of_crossoverLaw F mF hLaw
  obtain ⟨D,d,hD,hd,hOne⟩ := exists_fullSHE_origin_height_exp_tails_of_crossoverLaw F mF hLaw
  let r₀ := max (4*B*max L₀ 128) 2
  refine ⟨C+D,min (c/(4*B)) (d/2),r₀,by positivity,lt_min (by positivity) (by positivity),
    (by norm_num : (0:ℝ)<2).trans_le (le_max_right _ _),?_⟩
  intro t ht hκ r hr
  let L := r/(4*B)
  let H := fullSHEFixedTimeSpatialHeight ht F
  let A := {ω | ∃ x ∈ Icc (0:ℝ) 1, r/4 < |H x ω-H 0 ω|}
  let E := {ω | r/2 < |H 0 ω|}
  have h4B : 0 < 4*B := by positivity
  have hr₂ : 2 ≤ r := (le_max_right _ _).trans hr
  have hL : max L₀ 128 ≤ L := (le_div_iff₀ h4B).2 (by
    have h := (le_max_left (4*B*max L₀ 128) (2:ℝ)).trans hr
    linarith)
  have hL₁ : 64*(1+1) ≤ L := (by norm_num : (64:ℝ)*(1+1) ≤ 128).trans ((le_max_right _ _).trans hL)
  have hO : whiteNoiseLaw A ≤ ENNReal.ofReal (C*exp (-c*L)) := by
    have hh := hOsc ht hκ 0 1 1 L (by norm_num) le_rfl ((le_max_left _ _).trans hL) hL₁
    have hE : B*L = r/4 := by unfold L; field_simp [hB.ne']
    simpa only [one_pow,div_one,zero_add,mul_one,hE] using hh
  have hOrigin : whiteNoiseLaw E ≤ ENNReal.ofReal (D*exp (-d*(r/2))) := by
    have hh := hOne t ht hκ (r/2) (by linarith)
    unfold E H fullSHEFixedTimeSpatialHeight
    simpa only [mul_zero] using hh
  refine ((measure_mono (t := A ∪ E) ?_).trans (measure_union_le _ _)).trans ?_
  · rintro ω ⟨x,hx,hBad⟩
    by_contra hn
    have hA : |H x ω-H 0 ω| ≤ r/4 := le_of_not_gt fun h => hn (Or.inl ⟨x,hx,h⟩)
    have hE : |H 0 ω| ≤ r/2 := le_of_not_gt fun h => hn (Or.inr h)
    have hX : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 2
    have hab := le_abs_self (H x ω-H 0 ω)
    have hzero := le_abs_self (H 0 ω)
    change r < H x ω+x^2/2 at hBad
    linarith
  · refine (add_le_add hO hOrigin).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let b := min (c/(4*B)) (d/2)
    have ha : -c*L ≤ -b*r := by
      have he : -c*L = -(c/(4*B))*r := by unfold L; ring
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (c/(4*B)) (d/2)) (by linarith : 0 ≤ r)]
    have hb : -d*(r/2) ≤ -b*r := by
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right (c/(4*B)) (d/2)) (by linarith : 0 ≤ r)]
    calc
      _ ≤ C*exp (-b*r)+D*exp (-b*r) := add_le_add
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) hC.le)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) hD.le)
      _ = _ := by ring

/-- Any strictly weaker parabolic correction than `x²/2` gives a uniform
upper tail for the scaled narrow-wedge supremum over the half-line. -/
theorem exists_fullSHESpatialHeight_parabolicHalfLine_upperTail_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
      ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ a r : ℝ, a < 1/2 → r₀ ≤ r →
      whiteNoiseLaw {ω | ∃ x : ℝ, 0 ≤ x ∧ r < fullSHEFixedTimeSpatialHeight ht F x ω+a*x^2} ≤
      ENNReal.ofReal (C/(1-exp (-c*(1/2-a)))*exp (-c*r)) := by
  obtain ⟨C,c,r₀,hC,hc,hr₀,hTail⟩ :=
    exists_fullSHEParabolicSpatialHeight_unitUpperTail_of_crossoverLaw F mF hLaw
  refine ⟨C,c,r₀,hC,hc,hr₀,?_⟩
  intro t ht hκ a r ha hr
  let b := 1/2-a
  have hb : 0 < b := sub_pos.mpr ha
  let q := exp (-c*b)
  have hq : 0 < q := exp_pos _
  have hq₁ : q < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hb)
  let G := fullSHEParabolicSpatialHeight ht F
  let A (j : ℕ) := {ω | ∃ x ∈ Icc (j:ℝ) ((j:ℝ)+1), r+b*j < G x ω}
  have hA (j : ℕ) : whiteNoiseLaw (A j) ≤ ENNReal.ofReal (C*exp (-c*(r+b*j))) := by
    unfold A G
    rw [measure_fullSHEParabolicSpatialHeight_block_eq_origin ht F mF]
    exact hTail ht hκ _ (hr.trans (le_add_of_nonneg_right (by positivity)))
  refine ((measure_mono (t := ⋃ j, A j) ?_).trans (measure_iUnion_le _)).trans ?_
  · rintro ω ⟨x,hx,hx'⟩
    let j := ⌊x⌋₊
    have hj : (j:ℝ) ≤ x := Nat.floor_le hx
    have hj' : x ≤ (j:ℝ)+1 := (Nat.lt_floor_add_one x).le
    have hJ : (j:ℝ) ≤ x^2 := by
      have hji : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (show j ≤ j^2 by
        cases j <;> nlinarith)
      exact hji.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
    refine mem_iUnion.mpr ⟨j,x,⟨hj,hj'⟩,?_⟩
    change r+b*j < fullSHEFixedTimeSpatialHeight ht F x ω+x^2/2
    unfold b at *
    nlinarith [mul_le_mul_of_nonneg_left hJ hb.le]
  · have hEq (j : ℕ) : ENNReal.ofReal (C*exp (-c*(r+b*j))) =
        ENNReal.ofReal (C*exp (-c*r)) * ENNReal.ofReal q ^ j := by
      rw [show -c*(r+b*j) = -c*r+(j:ℝ)*(-c*b) by ring,exp_add,exp_natCast_mul,
        ← mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ C*exp (-c*r)),ENNReal.ofReal_pow hq.le]
    refine (tsum_le_tsum hA).trans_eq ?_
    simp_rw [hEq]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hq.le,← div_eq_mul_inv,
      ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hq₁)]
    congr 1
    ring

end HalfSpaceKPZ.Polymer
