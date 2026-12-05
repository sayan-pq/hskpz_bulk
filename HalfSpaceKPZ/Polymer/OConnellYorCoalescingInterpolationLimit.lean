module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCompactModulus
public import HalfSpaceKPZ.Polymer.OConnellYorGaussianBridgeWick

/-! # The fixed-time coalescing ranked interpolation limit -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_oyCoalescingAdjacentTerminalPin (m : ℕ) {t : ℝ} (ht : 0 < t)
    (y : ℝ) {e : ℕ} (he : e ≤ 1) :
    let k (N : ℕ) := (⌊oyCoalescingTerminalCoordinate m N t y⌋+(e:ℤ)).toNat
    Tendsto (fun N ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun N ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 (-y)) := by
  intro k
  let j (N : ℕ) := ⌊oyCoalescingTerminalCoordinate m N t y⌋+(e:ℤ)
  let c (N : ℕ) := ((j N:ℝ)-(N:ℝ)*t)/√(N:ℝ)
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRoot : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hInv : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRoot
  have hErr (N : ℕ) : |(j N:ℝ)-oyCoalescingTerminalCoordinate m N t y| ≤ 1 := by
    unfold j
    push_cast
    rw [abs_le]
    have he' : (e:ℝ) ≤ 1 := by exact_mod_cast he
    constructor <;> linarith [Int.floor_le (oyCoalescingTerminalCoordinate m N t y),
      Int.lt_floor_add_one (oyCoalescingTerminalCoordinate m N t y), Nat.cast_nonneg (α := ℝ) e]
  have hCentre : Tendsto c atTop (𝓝 (-y)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hInvM : Tendsto (fun N : ℕ ↦ (√(N:ℝ))⁻¹*((m:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hInv.mul_const ((m:ℝ)+1)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hInvM
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hS : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    have hEq : c N - (-y) = ((j N:ℝ)-oyCoalescingTerminalCoordinate m N t y-(m:ℝ))/√(N:ℝ) := by
      unfold c oyCoalescingTerminalCoordinate
      field_simp [hS.ne']
      ring
    rw [Real.dist_eq,hEq,abs_div,abs_of_pos hS,div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS.le)
    have h' := abs_sub ((j N:ℝ)-oyCoalescingTerminalCoordinate m N t y) (m:ℝ)
    rw [show |(m:ℝ)| = (m:ℝ) from abs_of_nonneg (Nat.cast_nonneg m)] at h'
    linarith [hErr N]
  have hDrift : Tendsto (fun N ↦ (j N:ℝ)/(N:ℝ)) atTop (𝓝 t) := by
    have h : Tendsto (fun N : ℕ ↦ t+c N*(√(N:ℝ))⁻¹) atTop (𝓝 t) := by
      simpa only [mul_zero,add_zero] using (hCentre.mul hInv).const_add t
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hS : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    unfold c
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg N)]
    field_simp
    ring
  have hCast : ∀ᶠ N in atTop, (k N:ℝ) = (j N:ℝ) := by
    filter_upwards [hDrift.eventually_const_lt ht,eventually_gt_atTop (0:ℕ)] with N hD hN
    have hPos : 0 < (j N:ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN)).mp hD
    have hj : 0 ≤ j N := by exact_mod_cast hPos.le
    change ((j N).toNat:ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg hj
  exact ⟨hDrift.congr' (hCast.mono fun N h ↦ by dsimp only; rw [h]),
    hCentre.congr' (hCast.mono fun N h ↦ by dsimp only [c]; rw [h])⟩

/-- Both lattice vertices around a physical endpoint have the same
coalescing limit, so their polygonal interpolation converges in measure
at that endpoint on the common white-noise space. -/
theorem tendstoInMeasure_oyInterpolatedCoalescingWickPartition
    (m : ℕ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    TendstoInMeasure whiteNoiseLaw (fun N ↦ oyInterpolatedCoalescingWickPartition m N t y) atTop
      (oyGaussianCoalescingWickLimit m t (-y) ht) := by
  let u (N : ℕ) := oyCoalescingTerminalCoordinate m N t y
  let F (N : ℕ) (j : ℤ) := oyCoalescingWickPartition m N j.toNat t
  let G := oyGaussianCoalescingWickLimit m t (-y) ht
  obtain ⟨hk₀,hx₀⟩ := tendsto_oyCoalescingAdjacentTerminalPin m ht y (e := 0) (by decide)
  obtain ⟨hk₁,hx₁⟩ := tendsto_oyCoalescingAdjacentTerminalPin m ht y (e := 1) (by decide)
  have h₀ : TendstoInMeasure whiteNoiseLaw (fun N ↦ ⇑(F N ⌊u N⌋)) atTop G := by
    simpa only [F,u,Nat.cast_zero,add_zero] using
      (tendstoInMeasure_of_tendsto_Lp (tendsto_oyCoalescingWickPartition m ht hk₀ hx₀))
  have h₁ : TendstoInMeasure whiteNoiseLaw (fun N ↦ ⇑(F N (⌊u N⌋+1))) atTop G := by
    simpa only [F,u,Nat.cast_one] using
      (tendstoInMeasure_of_tendsto_Lp (tendsto_oyCoalescingWickPartition m ht hk₁ hx₁))
  rw [tendstoInMeasure_iff_dist] at h₀ h₁ ⊢
  intro δ hδ
  have he : 0 < δ/2 := by positivity
  have hLim := (h₀ _ he).add (h₁ _ he)
  rw [add_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ ↦ zero_le) (fun N ↦ ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra hBad
  have hL : |F N ⌊u N⌋ ω-G ω| ≤ δ/2 := by
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    exact hBad (Or.inl (show δ/2 ≤ dist (F N ⌊u N⌋ ω) (G ω) by rw [Real.dist_eq]; exact h))
  have hR : |F N (⌊u N⌋+1) ω-G ω| ≤ δ/2 := by
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    exact hBad (Or.inr (show δ/2 ≤ dist (F N (⌊u N⌋+1) ω) (G ω) by rw [Real.dist_eq]; exact h))
  have hC := abs_linearInterpolate_sub_le (fun j ↦ F N j ω)
    (show u N ∈ Icc (⌊u N⌋:ℝ) ((⌊u N⌋:ℝ)+1) from
      ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩) hL hR
  change δ ≤ dist (linearInterpolate (fun j ↦ F N j ω) (u N)) (G ω) at hω
  rw [Real.dist_eq] at hω
  linarith

private theorem uniformIncrementTail_of_tendstoInMeasure {D Ω : Type*} [PseudoMetricSpace D]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → D → Ω → ℝ} {Y : D → Ω → ℝ}
    {M β p : ℝ} (hPoint : ∀ x, TendstoInMeasure μ (fun n ↦ X n x) atTop (Y x))
    (hTail : ∀ᶠ n in atTop, UniformIncrementTail μ (X n) M β p) :
    UniformIncrementTail μ Y (M*(2:ℝ)^p) β p := by
  intro x y τ hτ
  let A := ENNReal.ofReal (M * dist x y^β / (τ/2)^p)
  let E := {ω | τ < dist (Y x ω) (Y y ω)}
  let L (n : ℕ) := {ω | τ/4 ≤ dist (X n x ω) (Y x ω)}
  let R (n : ℕ) := {ω | τ/4 ≤ dist (X n y ω) (Y y ω)}
  have hL : Tendsto (fun n ↦ μ (L n)) atTop (𝓝 0) := tendstoInMeasure_iff_dist.mp (hPoint x) _ (by positivity)
  have hR : Tendsto (fun n ↦ μ (R n)) atTop (𝓝 0) := tendstoInMeasure_iff_dist.mp (hPoint y) _ (by positivity)
  have hLim : Tendsto (fun n ↦ A + (μ (L n)+μ (R n))) atTop (𝓝 A) := by
    simpa only [add_zero] using (hL.add hR).const_add A
  have hE : μ E ≤ A := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    filter_upwards [hTail] with n hn
    let B := {ω | τ/2 < dist (X n x ω) (X n y ω)}
    have hInc : E ⊆ B ∪ (L n ∪ R n) := by
      intro ω hω
      by_contra hNo
      have hB : dist (X n x ω) (X n y ω) ≤ τ/2 := le_of_not_gt (fun h ↦ hNo (Or.inl h))
      have h₁ : dist (X n x ω) (Y x ω) < τ/4 := lt_of_not_ge (fun h ↦ hNo (Or.inr (Or.inl h)))
      have h₂ : dist (X n y ω) (Y y ω) < τ/4 := lt_of_not_ge (fun h ↦ hNo (Or.inr (Or.inr h)))
      have hT := dist_triangle (Y x ω) (X n x ω) (Y y ω)
      rw [dist_comm (Y x ω) (X n x ω)] at hT
      have hT' := dist_triangle (X n x ω) (X n y ω) (Y y ω)
      change τ < dist (Y x ω) (Y y ω) at hω
      linarith only [hω,hB,h₁,h₂,hT,hT']
    exact (measure_mono hInc).trans ((measure_union_le _ _).trans
      (add_le_add (hn x y _ (by positivity)) (measure_union_le _ _)))
  refine hE.trans_eq ?_
  unfold A
  congr 1
  rw [Real.div_rpow hτ.le (by norm_num)]
  have hpτ := Real.rpow_pos_of_pos hτ p
  have hp₂ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) p
  field_simp

theorem continuous_of_local_holder {D : Type*} [PseudoMetricSpace D] {f : D → ℝ}
    {α C : ℝ} (hα : 0 < α)
    (h : ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ C*dist x y^α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hD : Tendsto (fun x ↦ dist x y) (𝓝 y) (𝓝 0) := by
    have h' : Continuous (fun x : D ↦ dist x y) := continuous_id.dist continuous_const
    simpa only [dist_self] using (h'.continuousAt (x := y)).tendsto
  have hPow : Tendsto (fun x ↦ C*dist x y^α) (𝓝 y) (𝓝 0) := by
    have h' := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hD
    simpa only [Function.comp_def,Real.zero_rpow hα.ne',mul_zero] using h'.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hPow
  filter_upwards [hD.eventually_le_const zero_lt_one] with x hx
  exact h x y hx

/-- The fixed-time canonical continuum coalescing Wick partition has a
locally Hölder modification on the compact terminal interval, and the
actual polygonal O'Connell–Yor partitions converge uniformly there in
probability on their common physical white noise. -/
theorem exists_holder_tendsto_uniform_oyInterpolatedCoalescingWickPartition
    (m : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ Y : Icc (-R) R → (NoiseTests → ℝ) → ℝ,
      (∀ y, ⇑(oyGaussianCoalescingWickLimit m t (-y.val) ht) =ᵐ[whiteNoiseLaw] Y y) ∧
      (∀ᵐ ω ∂whiteNoiseLaw, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist x y ≤ 1 →
        dist (Y x ω) (Y y ω) ≤ C*dist x y^(oyConsecutiveEndpointMomentExponent (m+1)/4)) ∧
      ∀ a : ℝ, 0 < a →
        Tendsto (fun N ↦ whiteNoiseLaw {ω | ∃ y,
          a ≤ |oyInterpolatedCoalescingWickPartition m N t y.val ω-Y y ω|}) atTop (𝓝 0) := by
  let D := Icc (-R) R
  let X (N : ℕ) (y : D) := oyInterpolatedCoalescingWickPartition m N t y.val
  let G (y : D) := (oyGaussianCoalescingWickLimit m t (-y.val) ht : (NoiseTests → ℝ) → ℝ)
  let α := oyConsecutiveEndpointMomentExponent (m+1)/4
  have hα : 0 < α := div_pos (oyConsecutiveEndpointMomentExponent_pos _) (by norm_num)
  have hPoint (y : D) : TendstoInMeasure whiteNoiseLaw (fun N ↦ X N y) atTop (G y) :=
    tendstoInMeasure_oyInterpolatedCoalescingWickPartition m ht y.val
  have hG (y : D) : Measurable (G y) := (Lp.stronglyMeasurable _).measurable
  obtain ⟨M,β,p,hM,hβ,hRate,hTail⟩ := exists_eventually_uniformIncrementTail_oyInterpolatedCoalescingWickPartition m ht hR
  have hTailG := uniformIncrementTail_of_tendstoInMeasure hPoint hTail
  let : Nonempty D := ⟨⟨0,by constructor <;> linarith⟩⟩
  obtain ⟨L,hL⟩ := exists_nat_gt R
  let f (x : D) : Fin 1 → ℝ := fun _ ↦ x.val
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_pi_const]
    rfl
  obtain ⟨grid,pick,hCover⟩ := exists_geometricGrids_of_isometry f hf L
    (fun x _ ↦ (abs_le.mpr x.property).trans hL.le)
  obtain ⟨Y,hY,hHolder⟩ := exists_holder_modification_of_uniformIncrementTail G hG
    (mul_nonneg hM (by positivity)) hβ hα hTailG ((2*L+1)^1) (2^1)
    (by simpa only [α,pow_one,Nat.cast_ofNat] using hRate) grid pick hCover
  have hCont : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun y ↦ Y y ω) := by
    filter_upwards [hHolder] with ω hω
    obtain ⟨C,_,hC⟩ := hω
    exact continuous_of_local_holder hα (C := C) hC
  have hMod (η : ℝ) (hη : 0 < η) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
        whiteNoiseLaw {ω | ∃ y z : D, dist y z < δ ∧ η < |X N y ω-X N z ω|} ≤ ε := by
    obtain ⟨δ,hδ,hBound⟩ := eventually_modulus_oyInterpolatedCoalescingWickPartition m ht hR hη hε
    refine ⟨δ,hδ,hBound.mono fun N hN ↦ (measure_mono ?_).trans hN⟩
    intro ω hω
    obtain ⟨y,z,hd,he⟩ := hω
    exact ⟨y.val,y.property,z.val,z.property,hd,he⟩
  exact ⟨Y,hY,hHolder,fun a ha ↦ tendsto_measure_uniform_error_of_pointwise X Y
    (fun y ↦ (hPoint y).congr_right (hY y)) (fun y ↦ (hG y).aemeasurable.congr (hY y)) hCont hMod ha⟩

end HalfSpaceKPZ.Polymer
