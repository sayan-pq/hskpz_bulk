import AggarwalHuang.CriticalSpatialProfiles
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The middle-block boundary input for Section 3.6
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def curvatureBoundaryProfile (t rank : ℝ) : ℝ :=
  -(t^2/Real.sqrt 2) - airyRankConstant * rank^(2/3:ℝ)

/-- Physical-coordinate form of (3.9) on ranks n+1 through 2n. -/
def curvatureBoundaryGood (n : ℕ) (A η : ℝ) : Set Ensemble :=
  let T := A * onScaleTime n
  {L | (∀ i : Fin n, ∀ t ∈ ({-T,T}:Set ℝ),
      |L (n+i) t - airyReferenceHeight (n+i) t| ≤ η*onScaleTime n^2) ∧
    (∀ t ∈ Icc (-T) T, |L (n-1) t - curvatureBoundaryProfile t n| ≤ η*onScaleTime n^2) ∧
    ∀ t ∈ Icc (-T) T, |L (2*n) t - curvatureBoundaryProfile t (2*n)| ≤ η*onScaleTime n^2}

theorem measurableSet_curvatureBoundaryGood_exterior (m : ℕ) (A η : ℝ) :
    let n := m+1
    let T := A*onScaleTime n
    MeasurableSet[exteriorSigma n m (-T) T] (curvatureBoundaryGood n A η) := by
  dsimp only
  let n := m+1
  let T := A*onScaleTime n
  let M := exteriorSigma n m (-T) T
  letI : MeasurableSpace Ensemble := M
  let E (i : Fin n) (t : ℝ) :=
    {L : Ensemble | |L (n+i) t - airyReferenceHeight (n+i) t| ≤ η*onScaleTime n^2}
  let F (i : ℕ) (x : ℝ) :=
    {L : Ensemble | ∀ t ∈ Icc (-T) T,
      |L i t - curvatureBoundaryProfile t x| ≤ η*onScaleTime n^2}
  have hEq : curvatureBoundaryGood n A η =
      (⋂ i : Fin n, E i (-T) ∩ E i T) ∩ (F (n-1) n ∩ F (2*n) (2*n)) := by
    ext L
    simp only [curvatureBoundaryGood, mem_inter_iff, mem_iInter, mem_setOf_eq,E,F]
    refine and_congr_left' ⟨fun h i => ⟨h i _ (mem_insert _ _),
      h i _ (mem_insert_of_mem _ (mem_singleton _))⟩, fun h i t ht => ?_⟩
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact (h i).1
    · rw [mem_singleton_iff.mp ht]
      exact (h i).2
  have hmE (i : Fin n) (t : ℝ) (ht : ¬t ∈ Ioo (-T) T) : MeasurableSet (E i t) := by
    have hM : Measurable[M] (fun L => L (n+i) t) :=
      measurable_eval_exterior _ _ _ _ _ _ (fun h => ht h.2)
    exact measurableSet_le (hM.sub_const _).abs measurable_const
  have hmF (i : ℕ) (x : ℝ) (hi : i ∉ Icc n (n+m)) : MeasurableSet (F i x) := by
    let d (L : Ensemble) (t : ℝ) := |L i t - curvatureBoundaryProfile t x| - η*onScaleTime n^2
    have hd (L : Ensemble) : Continuous (d L) := by unfold d curvatureBoundaryProfile; fun_prop
    have hv (t : ℝ) : Measurable (fun L : Ensemble => d L t) := by
      have hM : Measurable[M] (fun L => L i t) :=
        measurable_eval_exterior _ _ _ _ _ _ (fun h => hi h.1)
      exact ((hM.sub_const _).abs).sub_const _
    simpa only [F,d,sub_nonpos] using measurableSet_forall_continuous_nonpos_on _ d hd hv
  rw [hEq]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    exact (hmE i _ (by simp)).inter (hmE i _ (by simp))
  · exact (hmF _ _ (by dsimp only [n]; simp)).inter
      (hmF _ _ (by dsimp only [n]; simp only [mem_Icc, not_and]; omega))

set_option maxHeartbeats 1300000 in
/-- The mesh-free global law supplies the entire exterior boundary in
(3.27), at any fixed positive tolerance. -/
theorem eventually_curvatureBoundaryGood_high_probability
    {μ : Measure Ensemble} (hGlobal : HasGlobalLawEstimates μ)
    {A η ε : ℝ} (hA : 1 < A) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ m in atTop, μ (curvatureBoundaryGood (m+1) A η)ᶜ ≤ ENNReal.ofReal ε := by
  let B := max A 3
  let e := min (η/3) ε
  have hB : 1 < B := hA.trans_le (le_max_left _ _)
  have he : 0 < e := lt_min (div_pos hη (by norm_num)) hε
  have he0 : e ≤ ε := min_le_right _ _
  have heη : e ≤ η/3 := min_le_left _ _
  have hX : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hGlobal B hB e he),
    hX.eventually_ge_atTop (3*airyRankConstant/η)] with m hProb hLarge
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans
    (hProb.trans (ENNReal.ofReal_le_ofReal he0))
  intro L hL
  let n := m+1
  let T := A*onScaleTime n
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hCount : 2*n < ⌊B*(n:ℝ)⌋₊ := by
    apply Nat.lt_of_succ_le
    apply Nat.le_floor
    have hBN : 3*(n:ℝ) ≤ B*(n:ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le
    push_cast
    have hn' : 1 ≤ (n:ℝ) := by unfold n; exact_mod_cast Nat.succ_pos m
    linarith only [hBN,hn']
  have hTime : Icc (-T) T ⊆ onScaleInterval n B := by
    intro t ht
    have h := mul_le_mul_of_nonneg_right (le_max_left A (3:ℝ)) (onScaleTime_pos (Nat.succ_pos m)).le
    change _ ∈ Icc (-B*onScaleTime n) (B*onScaleTime n)
    exact ⟨by linarith only [ht.1,h], ht.2.trans h⟩
  have hNear (i : ℕ) (hi : i ≤ 2*n) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      |L i t - airyReferenceHeight i t| ≤ e*onScaleTime n^2 :=
    hL ⟨i,hi.trans_lt hCount⟩ t (hTime ht)
  have hUp (t : ℝ) : airyReferenceHeight (n-1) t = curvatureBoundaryProfile t n := by
    have hN : 1 ≤ n := Nat.succ_pos m
    have he : ((n-1:ℕ):ℝ)+1 = (n:ℝ) := by rw [Nat.cast_sub hN]; simp
    unfold airyReferenceHeight curvatureBoundaryProfile
    rw [he]
    rfl
  have hDown (t : ℝ) : |airyReferenceHeight (2*n) t - curvatureBoundaryProfile t (2*n)| ≤
      η * onScaleTime n^2 / 3 := by
    have hX : 0 < (2:ℝ)*(n:ℝ) := by positivity
    have hE := twoThirdsPower_rank_displacement hX (show (0:ℝ) ≤ 1 by norm_num)
    rw [one_mul] at hE
    have hK := mul_le_mul_of_nonneg_left hE airyRankConstant_nonneg
    have hR : (2*(n:ℝ))^(-(1/3:ℝ)) ≤ (n:ℝ)^(-(1/3:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn (by linarith) (by norm_num)
    have hL : airyRankConstant ≤ η*(n:ℝ)/3 := by
      have hh := (div_le_iff₀ hη).mp hLarge
      have hCast : (n:ℝ) = (m:ℝ)+1 := by unfold n; push_cast; rfl
      rw [← hCast] at hh
      linarith only [hh]
    have hP := mul_le_mul hL hR (Real.rpow_nonneg hX.le _) (by positivity)
    have hMul : (η*(n:ℝ)/3)*(n:ℝ)^(-(1/3:ℝ)) = η*onScaleTime n^2/3 := by
      rw [onScaleTime_sq, show η*(n:ℝ)/3 = (η/3)*(n:ℝ) by ring, mul_assoc]
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn]
      norm_num
      ring
    rw [hMul] at hP
    have heq : airyReferenceHeight (2*n) t - curvatureBoundaryProfile t (2*n) =
        -(airyRankConstant*(((2:ℝ)*(n:ℝ)+1)^(2/3:ℝ) - ((2:ℝ)*(n:ℝ))^(2/3:ℝ))) := by
      unfold airyReferenceHeight curvatureBoundaryProfile airyRankConstant
      push_cast
      ring
    rw [heq,abs_neg,abs_of_nonneg (mul_nonneg airyRankConstant_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow hX.le (by linarith : (2:ℝ)*(n:ℝ) ≤ 2*(n:ℝ)+1) (by norm_num))))]
    exact hK.trans hP
  have hEtol : e*onScaleTime n^2 ≤ η*onScaleTime n^2/3 := by
    have h := mul_le_mul_of_nonneg_right heη (sq_nonneg (onScaleTime n))
    linarith only [h]
  have hPos : 0 ≤ η*onScaleTime n^2 := mul_nonneg hη.le (sq_nonneg _)
  refine ⟨fun i t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · have ht' : t ∈ Icc (-T) T := by
      have hT : 0 < T := mul_pos (zero_lt_one.trans hA) (onScaleTime_pos (Nat.succ_pos m))
      rcases mem_insert_iff.mp ht with rfl | ht
      · exact ⟨le_rfl, by linarith⟩
      · rw [mem_singleton_iff.mp ht]
        exact ⟨by linarith, le_rfl⟩
    exact (hNear (n+i) (by have := i.isLt; omega) t ht').trans
      (hEtol.trans (by linarith only [hPos]))
  · rw [← hUp]
    exact (hNear (n-1) (by omega) t ht).trans (hEtol.trans (by linarith only [hPos]))
  · have h := abs_add_le (L (2*n) t - airyReferenceHeight (2*n) t)
      (airyReferenceHeight (2*n) t - curvatureBoundaryProfile t (2*n))
    rw [sub_add_sub_cancel] at h
    have h' := ((hNear (2*n) le_rfl t ht).trans hEtol)
    exact h.trans (by linarith only [h',hDown t,hPos])


private theorem spatialProfileVectors_nonempty_of_nonneg (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (spatialProfileVectors m B).Nonempty := by
  refine ⟨fun _ => 0, (fun _ => 0), ⟨contDiffOn_const, ?_⟩, ?_⟩
  · intro k hk u hu
    have hD : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have h := (iteratedDerivWithin_const_mul (n := k) (f := fun _ : ℝ => (1:ℝ)) hu hD 0
      contDiffWithinAt_const)
    simpa only [sub_zero, zero_mul, abs_zero] using (show
      |iteratedDerivWithin k (fun x : ℝ => (0:ℝ) * (fun _ : ℝ => (1:ℝ)) x)
        (Icc (0:ℝ) 1) u| ≤ B by rw [h, zero_mul, abs_zero]; exact hB)
  · intro i
    rfl

def smoothParabolicProfile (T ε : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc (-T) T) ∧
    ∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ g s ∧ DifferentiableAt ℝ (deriv g) s ∧
      |deriv (deriv g) s + Real.sqrt 2| ≤ ε

/-- The conclusion of the curvature theorem for a single line, with the
constant matching the second derivative of the reference parabola. -/
def normalizedBridgeCurvatureEvent {m : ℕ} (A ε : ℝ) (j : Fin (m+1)) : Set (Block m) :=
  let n := m+1
  let T := A * onScaleTime n
  {Z | ∃ g : ℝ → ℝ, smoothParabolicProfile (A/2) ε g ∧
    ∀ t : UnitTime, |physicalTime (-T) T t| ≤ T/2 →
      |Z j t - onScaleTime n^2 * g ((onScaleTime n)⁻¹ * physicalTime (-T) T t)| <
      (n:ℝ)^(-(1/5:ℝ))}

theorem measurableSet_normalizedBridgeCurvatureEvent {m : ℕ} (A ε : ℝ) (j : Fin (m+1)) :
    MeasurableSet (normalizedBridgeCurvatureEvent A ε j) := by
  let n := m+1
  let T := A*onScaleTime n
  let D : Set UnitTime := {t | |physicalTime (-T) T t| ≤ T/2}
  let e := (n:ℝ)^(-(1/5:ℝ))
  have hClosed : IsClosed D := isClosed_le (physicalTime (-T) T).continuous.abs continuous_const
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hClosed.isCompact
  have hU (g : ℝ → ℝ) (hg : smoothParabolicProfile (A/2) ε g) :
      IsOpen {Z : Block m | ∀ t : UnitTime, |physicalTime (-T) T t| ≤ T/2 →
        |Z j t - onScaleTime n^2*g ((onScaleTime n)⁻¹*physicalTime (-T) T t)| < e} := by
    let r := onScaleTime n
    have hr : 0 < r := onScaleTime_pos (Nat.succ_pos m)
    let time (t : D) := r⁻¹*physicalTime (-T) T t
    have ht (t : D) : time t ∈ Icc (-(A/2)) (A/2) := by
      have hv : |physicalTime (-T) T t| ≤ T/2 := t.property
      apply abs_le.mp
      unfold time
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
      have hh := mul_le_mul_of_nonneg_left hv (inv_pos.mpr hr).le
      have he : r⁻¹*(T/2) = A/2 := by
        change r⁻¹*(A*r/2) = A/2
        field_simp [hr.ne']
      exact hh.trans_eq he
    have htC : Continuous time := continuous_const.mul
      ((physicalTime (-T) T).continuous.comp continuous_subtype_val)
    have hgC : Continuous (fun t : D => r^2*g (time t)) :=
      continuous_const.mul (hg.1.comp_continuous htC ht)
    let Q : C(D,ℝ) := ⟨_,hgC⟩
    let V (Z : Block m) : C(D,ℝ) := (Z j).comp ⟨Subtype.val,continuous_subtype_val⟩ - Q
    have hV : Continuous V := ((ContinuousMap.continuous_precomp _).comp (continuous_apply j)).sub
      continuous_const
    have eq : {Z : Block m | ∀ t : UnitTime, |physicalTime (-T) T t| ≤ T/2 →
        |Z j t - onScaleTime n^2*g ((onScaleTime n)⁻¹*physicalTime (-T) T t)| < e} =
        V ⁻¹' {p : C(D,ℝ) | MapsTo p univ (Ioo (-e) e)} := by
      ext Z
      simp only [mem_preimage,mem_setOf_eq,MapsTo,mem_univ,true_implies, V,Q,
        ContinuousMap.sub_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Subtype.forall,
        mem_Ioo, D, time, r]
      exact ⟨fun h t ht hx => abs_lt.mp (h t ht hx),fun h t ht hx => abs_lt.mpr (h t ht hx)⟩
    rw [eq]
    exact (ContinuousMap.isOpen_setOf_mapsTo isCompact_univ isOpen_Ioo).preimage hV
  have he : normalizedBridgeCurvatureEvent A ε j =
      ⋃ g : {g : ℝ → ℝ // smoothParabolicProfile (A/2) ε g},
        {Z : Block m | ∀ t : UnitTime, |physicalTime (-T) T t| ≤ T/2 →
          |Z j t - onScaleTime n^2*g.val ((onScaleTime n)⁻¹*physicalTime (-T) T t)| < e} := by
    ext Z
    simp only [normalizedBridgeCurvatureEvent, mem_iUnion, mem_setOf_eq, Subtype.exists, exists_prop, n,T,e]
  rw [he]
  exact (isOpen_iUnion fun g : {g : ℝ → ℝ // smoothParabolicProfile (A/2) ε g} => hU g.val g.property).measurableSet

/-- The curvature theorem needed in §3.6, specialized to the parabolic
reference and the prescribed middle-rank range. The top boundary and
bottom boundary are those of the actual middle block. -/
def HasNormalizedBridgeCurvature : Prop :=
  ∀ (A B : ℝ), 1 < A → 1 < B →
    ∃ η₀ > 0, ∃ C > 0, ∀ η ∈ Ioo (0:ℝ) η₀, ∀ᶠ m : ℕ in atTop,
      let n := m+1
      let T := A*onScaleTime n
      let V (L : Ensemble) := avoidanceBlockMeasure 1 (-T) T n m L
      ∀ L ∈ curvatureBoundaryGood n A η,
        (∀ t ∈ Icc (-T) T, L (2*n) t < L (n-1) t) →
        (∀ i ≤ m, L (n+i+1) (-T) < L (n+i) (-T) ∧
          L (n+i+1) T < L (n+i) T) →
        L n (-T) < L (n-1) (-T) → L n T < L (n-1) T →
        IsProbabilityMeasure (V L) →
        (∀ t : UnitTime, ∃ F : Set (Block m), MeasurableSet F ∧
          V L Fᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-(20:ℝ))) ∧
          ∀ Z ∈ F, ∃ g : ℝ → ℝ, spatialProfileClass B g ∧
            ∀ i : Fin (m+1), |(n:ℝ)^(-(2/3:ℝ))*Z i t -
              g (((i.val:ℝ)+1)/(n:ℝ))| ≤ (n:ℝ)^(-(19/20:ℝ))) →
        ∀ j : Fin (m+1), (n:ℝ)/3 ≤ (j.val:ℝ)+1 → (j.val:ℝ)+1 ≤ 2*(n:ℝ)/3 →
          V L (normalizedBridgeCurvatureEvent A (η^(1/8:ℝ) +
            (Real.log (n:ℝ))^(-(1/4:ℝ))) j)ᶜ ≤ ENNReal.ofReal (C*(n:ℝ)^(-(10:ℝ)))


private theorem rescale_smoothParabolicProfile {g : ℝ → ℝ} {A ε r T : ℝ}
    (hr : 0 < r) (hCap : T ≤ r*A)
    (h : smoothParabolicProfile A ε g) :
    smoothParabolicProfile T ε (fun t => r^2 * g (r⁻¹*t)) := by
  have hC : 0 < r⁻¹ := inv_pos.mpr hr
  have hLe : r⁻¹*T ≤ A := by
    rw [inv_mul_le_iff₀ hr]
    exact hCap
  have hClosed : MapsTo (fun t : ℝ => r⁻¹*t) (Icc (-T) T) (Icc (-A) A) := by
    intro t ht
    have ht' := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hC.le
    rw [← abs_of_pos hC, ← abs_mul] at ht'
    exact abs_le.mp (ht'.trans (by simpa only [abs_of_pos hC] using hLe))
  have hOpen : MapsTo (fun t : ℝ => r⁻¹*t) (Ioo (-T) T) (Ioo (-A) A) := by
    intro t ht
    have hAbs : |t| < T := abs_lt.mpr ht
    have hLt := mul_lt_mul_of_pos_left hAbs hC
    rw [← abs_of_pos hC, ← abs_mul] at hLt
    exact abs_lt.mp (hLt.trans_le (by simpa only [abs_of_pos hC] using hLe))
  have hm : Continuous (fun t : ℝ => r⁻¹*t) := continuous_const.mul continuous_id
  refine ⟨continuousOn_const.mul (h.1.comp hm.continuousOn hClosed), ?_⟩
  intro s hs
  obtain ⟨hg,hg',hCurv⟩ := h.2 _ (hOpen hs)
  have hm' : DifferentiableAt ℝ (fun t : ℝ => r⁻¹*t) s :=
    (differentiableAt_id.const_mul _)
  have hd : DifferentiableAt ℝ (fun t => r^2*g (r⁻¹*t)) s :=
    (hg.comp s hm').const_mul _
  have hD : deriv (fun t => r^2*g (r⁻¹*t)) = fun t => r^2 * (r⁻¹ * deriv g (r⁻¹*t)) := by
    funext t
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have hD' : DifferentiableAt ℝ (deriv (fun t => r^2*g (r⁻¹*t))) s := by
    rw [hD]
    exact ((hg'.comp s hm').const_mul _).const_mul _
  refine ⟨hd,hD',?_⟩
  rw [hD, deriv_const_mul_field, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have he : r^2 * (r⁻¹ * (r⁻¹ * deriv (deriv g) (r⁻¹*s))) =
      deriv (deriv g) (r⁻¹*s) := by field_simp [hr.ne']
  rwa [he]

/-- The physical time and height rescaling preserves the curvature
constant since the height multiplier is the square of the time scale. -/
theorem liftedBridgeCurvature_center {m M : ℕ} {A δ ε : ℝ} (hA : 0 < A) {L : Ensemble}
    (j : Fin (m+1)) (hj : (m+1)+j.val = M+1)
    (hT : criticalRadius M δ ≤ A*onScaleTime (m+1)/2)
    (hTower : (m+1:ℝ)^(-(1/5:ℝ)) < criticalCount M^(-(1/6:ℝ)))
    (hε : ε ≤ δ)
    (h : extractBlock (-(A*onScaleTime (m+1))) (A*onScaleTime (m+1)) (m+1) m L ∈
      normalizedBridgeCurvatureEvent A ε j) :
    L ∈ criticalCurvatureGood M δ := by
  let n := m+1
  let r := onScaleTime n
  let T := A*r
  let U := criticalRadius M δ
  have hr : 0 < r := onScaleTime_pos (Nat.succ_pos m)
  have ht : 0 < T := mul_pos hA hr
  have hab : -T < T := (neg_lt_zero.mpr ht).trans ht
  obtain ⟨g,hg,hClose⟩ := h
  have hs : U ≤ r*(A/2) := by dsimp [T] at *; linarith only [hT]
  let H (t : ℝ) := r^2*g (r⁻¹*t)
  obtain ⟨hc,hderiv⟩ := rescale_smoothParabolicProfile hr hs hg
  refine ⟨H,hc,fun t ht' => ?_,fun t ht' => ?_⟩
  · obtain ⟨h1,h2,h3⟩ := hderiv t ht'
    exact ⟨h1,h2,h3.trans hε⟩
  · have htI : t ∈ Icc (-T) T := by
      have hB : U ≤ T := by linarith only [ht,hT]
      exact ⟨(neg_le_neg hB).trans ht'.1, ht'.2.trans hB⟩
    let u := unitTimeOfInterval (-T) T hab ⟨t,htI⟩
    have htEq : physicalTime (-T) T u = t := by
      dsimp only [u]
      rw [physicalTime_apply, unitTimeOfInterval_val]
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]
      ring
    have hU : |physicalTime (-T) T u| ≤ T/2 := by
      rw [htEq]
      exact (abs_le.mpr ht').trans hT
    have hp := hClose u hU
    change |L (n+j.val) (physicalTime (-T) T u) -
      r^2*g (r⁻¹*physicalTime (-T) T u)| < (n:ℝ)^(-(1/5:ℝ)) at hp
    rw [htEq, show n+j.val = M+1 from hj] at hp
    have hCast : (n:ℝ) = (m:ℝ)+1 := by dsimp [n]; push_cast; rfl
    rw [hCast] at hp
    exact hp.trans hTower


private def centeredCurvatureNeighborhood (M : ℕ) (δ : ℝ) : Set Probe.ContinuousPath :=
  {p | ∃ g : ℝ → ℝ, smoothParabolicProfile (criticalRadius M δ) δ g ∧
    ∀ t ∈ Icc (-criticalRadius M δ) (criticalRadius M δ),
      |p t - g t| < criticalCount M^(-(1/6:ℝ))}

private theorem isOpen_centeredCurvatureNeighborhood (M : ℕ) (δ : ℝ) :
    IsOpen (centeredCurvatureNeighborhood M δ) := by
  let T := criticalRadius M δ
  let E := criticalCount M^(-(1/6:ℝ))
  let C := Icc (-T) T
  have hU (g : ℝ → ℝ) (hg : smoothParabolicProfile T δ g) :
      IsOpen {p : Probe.ContinuousPath | ∀ t ∈ C, |p t - g t| < E} := by
    let r : C → ℝ := fun t => g t
    have hr : Continuous r := continuousOn_iff_continuous_restrict.mp hg.1
    let f (p : Probe.ContinuousPath) : C(C,ℝ) :=
      p.comp ⟨Subtype.val,continuous_subtype_val⟩ - ⟨r,hr⟩
    have hf : Continuous f := (ContinuousMap.continuous_precomp _).sub continuous_const
    have hNorm : IsOpen {p : C(C,ℝ) | MapsTo p univ (Ioo (-E) E)} :=
      ContinuousMap.isOpen_setOf_mapsTo (by exact isCompact_univ) isOpen_Ioo
    have : {p : Probe.ContinuousPath | ∀ t ∈ C, |p t - g t| < E} =
        f ⁻¹' {p : C(C,ℝ) | MapsTo p univ (Ioo (-E) E)} := by
      ext p
      simp only [mem_setOf_eq, mem_preimage, MapsTo, mem_univ, true_implies, f,
        ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, r,
        mem_Ioo, Subtype.forall]
      constructor
      · exact fun h t ht => abs_lt.mp (h t ht)
      · exact fun h t ht => abs_lt.mpr (h t ht)
    rw [this]
    exact hNorm.preimage hf
  have he : centeredCurvatureNeighborhood M δ =
      ⋃ g : {g : ℝ → ℝ // smoothParabolicProfile T δ g},
        {p : Probe.ContinuousPath | ∀ t ∈ C, |p t - g.val t| < E} := by
    ext p
    simp only [centeredCurvatureNeighborhood, mem_setOf_eq, mem_iUnion, Subtype.exists, exists_prop, T, E, C]
  rw [he]
  exact isOpen_iUnion fun g => hU g.val g.property

theorem measurableSet_criticalCurvatureGood_exterior (M : ℕ) (δ : ℝ) :
    MeasurableSet[exteriorSigma 0 M (-criticalRadius M δ) (criticalRight M)]
      (criticalCurvatureGood M δ) := by
  let W := exteriorSigma 0 M (-criticalRadius M δ) (criticalRight M)
  let ev (p : Probe.ContinuousPath) (q : ℚ) : ℝ := p q
  letI : PolishSpace Probe.ContinuousPath := by infer_instance
  have hEv : MeasurableEmbedding ev := by
    apply (Measurable.of_eval (fun _ => (continuous_eval_const _).measurable)).measurableEmbedding
    intro p r he
    ext t
    exact Rat.denseRange_cast.induction_on t (isClosed_eq p.continuous r.continuous)
      (fun q => congrFun he q)
  have hData : @Measurable Ensemble (ℚ → ℝ) W inferInstance
      ((ev) ∘ (fun L : Ensemble => L (M+1))) := by
    apply Measurable.of_eval
    intro q
    exact measurable_eval_exterior _ _ _ _ _ _ (by simp)
  have hPath : @Measurable Ensemble Probe.ContinuousPath W inferInstance
      (fun L : Ensemble => L (M+1)) := hEv.measurable_comp_iff.mp hData
  have hEq : criticalCurvatureGood M δ =
      (fun L : Ensemble => L (M+1)) ⁻¹' centeredCurvatureNeighborhood M δ := by
    ext L
    simp only [mem_preimage, criticalCurvatureGood, centeredCurvatureNeighborhood, mem_setOf_eq,
      smoothParabolicProfile, and_assoc]
  rw [hEq]
  exact hPath (isOpen_centeredCurvatureNeighborhood M δ).measurableSet


/-- The count of paths in the middle block of the curvature proof. -/
def curvatureBlockCount (M : ℕ) : ℕ := 2*(M+1)/3

private theorem curvatureBlockCount_eventual_comparisons :
    ∀ᶠ M in atTop,
      let n := curvatureBlockCount M
      let j := M+1-n
      let X := M+1
      1 ≤ n ∧ n ≤ M+1 ∧ j < n ∧ X ≤ 2*n ∧ n ≤ 3*(j+1) ∧ 3*(j+1) ≤ 2*n := by
  filter_upwards [eventually_ge_atTop (60:ℕ)] with M hM
  dsimp only [curvatureBlockCount]
  omega

private theorem tendsto_curvatureBlock_lastIndex :
    Tendsto (fun M => curvatureBlockCount M-1) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨3*(b+1), fun M hM => ?_⟩
  unfold curvatureBlockCount
  omega

private theorem eventually_curvature_lift_error :
    ∀ᶠ M in atTop,
      ((((curvatureBlockCount M-1):ℕ):ℝ)+1)^(-(1/5:ℝ)) < criticalCount M^(-(1/6:ℝ)) := by
  have hx : Tendsto criticalCount atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hBig : Tendsto (fun M => criticalCount M^(1/30:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hx
  filter_upwards [curvatureBlockCount_eventual_comparisons,
    hBig.eventually_gt_atTop (2:ℝ)] with M hn hl
  let n := curvatureBlockCount M
  let X := criticalCount M
  have hxpos := criticalCount_pos M
  have hn1 : 1 ≤ n := hn.1
  have hCast : (((n-1):ℕ):ℝ)+1 = (n:ℝ) := by rw [Nat.cast_sub hn1]; simp
  rw [hCast]
  have hInv : X/2 ≤ (n:ℝ) := by
    have h : ((M+1:ℕ):ℝ) ≤ (2:ℝ)*(n:ℝ) := by exact_mod_cast hn.2.2.2.1
    rw [Nat.cast_add, Nat.cast_one] at h
    change X ≤ 2*(n:ℝ) at h
    linarith only [h]
  have hPower := Real.rpow_le_rpow_of_nonpos (half_pos hxpos) hInv
    (by norm_num : -(1/5:ℝ) ≤ 0)
  rw [show X/2 = 2⁻¹*X by ring, Real.mul_rpow (by norm_num) hxpos.le] at hPower
  have hConst : (2⁻¹:ℝ)^(-(1/5:ℝ)) ≤ 2 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (-1:ℝ)*(-(1/5)) ≤ 1)
  have hPower' := hPower.trans (mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hxpos.le _))
  have h := mul_lt_mul_of_pos_right hl (Real.rpow_pos_of_pos hxpos (-(1/5:ℝ)))
  change 2*X^(-(1/5:ℝ)) < X^(1/30:ℝ)*X^(-(1/5:ℝ)) at h
  rw [← Real.rpow_add hxpos, show (1/30:ℝ) + -(1/5) = -(1/6) by norm_num] at h
  exact hPower'.trans_lt h


private theorem ae_strictAnti_of_Gibbs {μ : Measure Ensemble}
    (hG : HasBrownianGibbs 1 μ) : ∀ᵐ L ∂μ, ∀ t, StrictAnti (fun i : ℕ => L i t) := by
  filter_upwards [hG.2.1] with L hL t
  exact strictAnti_nat_of_succ_lt (fun i => hL i t)

set_option maxHeartbeats 2800000 in
/-- Lemma 3.23 follows from the spatial and global laws and the
normalized deterministic bridge curvature estimate. The interior
tolerance is chosen after the theorem's constants are available. -/
theorem hasCriticalCurvatureEstimates_of_normalized
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hDecay : HasParabolicDecay μ) (hGlobal : HasGlobalLawEstimates μ)
    (hReg : HasSpatialRegularityEstimates μ) (hCurv : HasNormalizedBridgeCurvature) :
    HasCriticalCurvatureEstimates μ := by
  intro δ hδ
  let A := 4/δ
  have hA : 1 < A := (lt_div_iff₀ hδ.1).mpr (by linarith only [hδ.2])
  have hA0 := zero_lt_one.trans hA
  obtain ⟨B,hB,hRegE⟩ := eventually_spatialBridgeProfile_conditional hG hDecay hReg hA
    (show 0 < δ/8 by exact div_pos hδ.1 (by norm_num))
  obtain ⟨η₀,hη₀,C,hC,hCurvE⟩ := hCurv A B hA hB
  let η := min (η₀/2) ((δ/4)^(8:ℕ))
  have hη : 0 < η := lt_min (half_pos hη₀) (pow_pos (div_pos hδ.1 (by norm_num)) _)
  have hη₀' : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
  have hη8 : η^(1/8:ℝ) ≤ δ/4 := by
    have h := Real.rpow_le_rpow hη.le (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ.1.le (by norm_num))] at h
    norm_num at h
    exact h
  let m (M : ℕ) := curvatureBlockCount M-1
  have hm : Tendsto m atTop atTop := tendsto_curvatureBlock_lastIndex
  have hk : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun k : ℕ => C*((k:ℝ)+1)^(-(10:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 10)).comp hk).const_mul C
  have hLogSmall : Tendsto (fun k : ℕ => (Real.log ((k:ℝ)+1))^(-(1/4:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp (Real.tendsto_log_atTop.comp hk)
  filter_upwards [hm.eventually hRegE, hm.eventually (hCurvE η ⟨hη,hη₀'⟩),
    hm.eventually (eventually_curvatureBoundaryGood_high_probability hGlobal (A := A) hA hη
      (show 0 < δ/8 by exact div_pos hδ.1 (by norm_num))),
    hm.eventually eventually_log_rank_profileTolerance,
    hm.eventually (hSmall.eventually_lt_const (show 0 < δ/8 by exact div_pos hδ.1 (by norm_num))),
    hm.eventually (hLogSmall.eventually_lt_const (show 0 < δ/4 by exact div_pos hδ.1 (by norm_num))),
    curvatureBlockCount_eventual_comparisons, eventually_curvature_lift_error]
    with M hRegM hCurvM hGlobalM hProfile hTail hLog hRanks hLiftErr
  let k := m M
  let n := k+1
  let T := A*onScaleTime n
  have hN : n = curvatureBlockCount M := by
    have h' : 1 ≤ curvatureBlockCount M := hRanks.1
    unfold n k m
    omega
  have hNcast : (n:ℝ) = (k:ℝ)+1 := by unfold n; push_cast; rfl
  have hn' : 0 < (n:ℝ) := by unfold n; positivity
  have hT : 0 < T := mul_pos hA0 (onScaleTime_pos (Nat.succ_pos _))
  have hab : -T < T := (neg_lt_zero.mpr hT).trans hT
  let Y := curvatureBoundaryGood n A η
  let J := spatialBridgeProfileEvent k B (((n:ℝ)⁻¹)*(Real.log (n:ℝ))^(7:ℕ))
  obtain ⟨R,hRm,hRp,hRF⟩ := hRegM
  have hYm : MeasurableSet[exteriorSigma n k (-T) T] Y :=
    measurableSet_curvatureBoundaryGood_exterior k A η
  have hR0 : MeasurableSet R := exteriorSigma_le n k (-T) T R hRm
  have hY0 : MeasurableSet Y := exteriorSigma_le n k (-T) T Y hYm
  let G := R ∩ Y
  have hGM : MeasurableSet[exteriorSigma n k (-T) T] G :=
    @MeasurableSet.inter _ (exteriorSigma n k (-T) T) _ _ hRm hYm
  have hG0 : MeasurableSet G := hR0.inter hY0
  have hGp : μ Gᶜ ≤ ENNReal.ofReal (δ/4) := by
    change μ (R∩Y)ᶜ ≤ _
    rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hRp hGlobalM).trans_eq ?_)
    have h0 : 0 ≤ δ/8 := div_nonneg hδ.1.le (by norm_num)
    rw [← ENNReal.ofReal_add h0 h0]
    congr 1
    ring
  have hjNat : M+1-n < n := by rw [hN]; exact hRanks.2.2.1
  let j : Fin (k+1) := ⟨M+1-n,hjNat⟩
  have hj : n+j.val = M+1 := by
    have h' : n ≤ M+1 := by rw [hN]; exact hRanks.2.1
    change n+(M+1-n) = M+1
    exact Nat.add_sub_of_le h'
  have hjL : (n:ℝ)/3 ≤ (j.val:ℝ)+1 := by
    have h : n ≤ 3*(j.val+1) := by
      change n ≤ 3*((M+1-n)+1)
      rw [hN]
      exact hRanks.2.2.2.2.1
    have h' : (n:ℝ) ≤ 3*((j.val:ℝ)+1) := by exact_mod_cast h
    linarith only [h']
  have hjR : (j.val:ℝ)+1 ≤ 2*(n:ℝ)/3 := by
    have h : 3*(j.val+1) ≤ 2*n := by
      change 3*((M+1-n)+1) ≤ 2*n
      rw [hN]
      exact hRanks.2.2.2.2.2
    have h' : 3*((j.val:ℝ)+1) ≤ 2*(n:ℝ) := by exact_mod_cast h
    linarith only [h']
  have hTime : criticalRadius M δ ≤ T/2 := by
    have h : (M+1:ℕ) ≤ 2*n := by rw [hN]; exact hRanks.2.2.2.1
    have hN2 : criticalCount M ≤ 2*(n:ℝ) := by
      change (M:ℝ)+1 ≤ 2*(n:ℝ)
      exact_mod_cast h
    have hR := Real.rpow_le_rpow (criticalCount_pos M).le hN2 (by norm_num : (0:ℝ) ≤ 1/3)
    rw [Real.mul_rpow (by norm_num) hn'.le] at hR
    have h2 : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤2) (by norm_num : (1/3:ℝ)≤1)
    have hh := hR.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn'.le _))
    change criticalTimeScale M ≤ 2*onScaleTime n at hh
    unfold criticalRadius
    apply (div_le_iff₀ hδ.1).mpr
    change criticalTimeScale M ≤ ((4/δ)*onScaleTime n/2)*δ
    have he : ((4/δ)*onScaleTime n/2)*δ = 2*onScaleTime n := by field_simp [hδ.1.ne']; ring
    rwa [he]
  let e := η^(1/8:ℝ) + (Real.log (n:ℝ))^(-(1/4:ℝ))
  have he : e ≤ δ := by
    change (Real.log ((k:ℝ)+1))^(-(1/4:ℝ)) < δ/4 at hLog
    unfold e
    rw [hNcast]
    linarith only [hη8,hLog,hδ.1]
  let F := normalizedBridgeCurvatureEvent A e j
  have hF : MeasurableSet F := measurableSet_normalizedBridgeCurvatureEvent _ _ _
  let W := avoidanceBlockMeasure 1 (-T) T n k
  have hP : ∀ᵐ L ∂μ, L ∈ G → W L Fᶜ ≤ ENNReal.ofReal (C*(n:ℝ)^(-(10:ℝ))) := by
    filter_upwards [ae_strictAnti_of_Gibbs hG, (hG.2.2 (-T) T n k hab).1] with L hOrd hPos hL
    have hWell : IsProbabilityMeasure (W L) := avoidanceBlockMeasure_isProbability 1 _ _ _ _ _ hPos
    have hRoof (t : ℝ) : L (2*n) t < L (n-1) t := hOrd t (by omega)
    have hInside (i : ℕ) (hi : i ≤ k) :
        L (n+i+1) (-T) < L (n+i) (-T) ∧ L (n+i+1) T < L (n+i) T :=
      ⟨hOrd (-T) (by omega),hOrd T (by omega)⟩
    have hTopL : L n (-T) < L (n-1) (-T) := hOrd (-T) (by omega)
    have hTopR : L n T < L (n-1) T := hOrd T (by omega)
    apply hCurvM L hL.2 (fun t _ => hRoof t) hInside hTopL hTopR hWell _ j hjL hjR
    intro t
    refine ⟨J,measurableSet_spatialBridgeProfileEvent _ _ _,hRF L hL.1,?_⟩
    intro Z hZ
    have hT' : ((n:ℝ)⁻¹)*(Real.log (n:ℝ))^(7:ℕ) < (n:ℝ)^(-(19/20:ℝ)) := by
      rw [hNcast]
      exact hProfile
    obtain ⟨g,hg,hz⟩ := spatialProfileEvent_exists_witness
      (spatialProfileVectors_nonempty_of_nonneg k (show 0 ≤ B by linarith only [hB])) hT' (hZ t)
    refine ⟨g,hg,fun i => ?_⟩
    rw [hNcast]
    have hi := (hz i).le
    rw [hNcast] at hi
    exact hi
  let E := criticalCurvatureGood M δ
  have hEm : MeasurableSet[exteriorSigma 0 M (-criticalRadius M δ) (criticalRight M)] E :=
    measurableSet_criticalCurvatureGood_exterior M δ
  refine ⟨E,hEm,?_,subset_rfl⟩
  have hSub : extractBlock (-T) T n k ⁻¹' F ⊆ E := by
    intro L hL
    exact liftedBridgeCurvature_center hA0 j hj hTime hLiftErr he hL
  have hExt :
      μ (G ∩ extractBlock (-T) T n k ⁻¹' Fᶜ) = ∫⁻ L in G, W L Fᶜ ∂μ :=
    ((hG.2.2 (-T) T n k hab).2 _ hF.compl).2 G hGM
  have hBound : μ (G ∩ extractBlock (-T) T n k ⁻¹' Fᶜ) ≤ ENNReal.ofReal (δ/8) := by
    rw [hExt]
    have hAe : ∀ᵐ L ∂μ.restrict G, W L Fᶜ ≤ ENNReal.ofReal (C*(n:ℝ)^(-(10:ℝ))) := by
      rwa [ae_restrict_iff' hG0]
    have h := lintegral_mono_ae hAe
    rw [lintegral_const, Measure.restrict_apply_univ] at h
    refine h.trans ?_
    have hTail' : C*(n:ℝ)^(-(10:ℝ)) ≤ δ/8 := by rw [hNcast]; exact hTail.le
    exact (mul_le_mul_right (prob_le_one (μ := μ) (s := G)) _).trans
      (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hTail')
  have hCover : Eᶜ ⊆ Gᶜ ∪ (G ∩ extractBlock (-T) T n k ⁻¹' Fᶜ) := by
    intro L hL
    by_cases h : L ∈ G
    · exact Or.inr ⟨h,fun h' => hL (hSub h')⟩
    · exact Or.inl h
  refine ((measure_mono hCover).trans (measure_union_le _ _)).trans ((add_le_add hGp hBound).trans ?_)
  have h1 : 0 ≤ δ/4 := div_nonneg hδ.1.le (by norm_num)
  have h2 : 0 ≤ δ/8 := div_nonneg hδ.1.le (by norm_num)
  rw [← ENNReal.ofReal_add h1 h2]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hδ.1])

end

end AggarwalHuang
