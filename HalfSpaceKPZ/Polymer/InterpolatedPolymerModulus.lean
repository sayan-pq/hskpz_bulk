module

public import HalfSpaceKPZ.Polymer.JointPolymerInterpolation
public import HalfSpaceKPZ.Polymer.LandscapeEndpointCharts
public import HalfSpaceKPZ.Polymer.LogGammaLatticeModulus

/-! # Uniform increment moments on compact endpoint boxes -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def chartCoordinate (b : LandscapeEndpointChart) (u : UnitCube (Fin 4)) (i : Fin 4) : ℝ :=
  b.lower i+b.width i*(u i:ℝ)

private theorem chartCoordinate_bounds (b : LandscapeEndpointChart) (u : UnitCube (Fin 4))
    (i : Fin 4) : b.lower i ≤ chartCoordinate b u i ∧
      chartCoordinate b u i ≤ b.lower i+b.width i := by
  unfold chartCoordinate
  constructor
  · have := mul_nonneg (b.width_pos i).le (u i).property.1
    linarith
  · have := mul_le_mul_of_nonneg_left (u i).property.2 (b.width_pos i).le
    linarith

private def gridDenominator (N : ℕ) (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 2 then sqrt N else N

private def GridInChart (b : LandscapeEndpointChart) (N : ℕ) (z : Fin 4 → ℤ) : Prop :=
  ∀ i, ⌊b.lower i*gridDenominator N i/2⌋ ≤ z i ∧
    z i ≤ ⌊(b.lower i+b.width i)*gridDenominator N i/2⌋+1

private theorem gridInChart_bounds {b : LandscapeEndpointChart} {N : ℕ} {z : Fin 4 → ℤ}
    (hz : GridInChart b N z) (i : Fin 4) :
    b.lower i*gridDenominator N i/2-1 ≤ (z i:ℝ) ∧
      (z i:ℝ) ≤ (b.lower i+b.width i)*gridDenominator N i/2+1 := by
  have h₁ : (⌊b.lower i*gridDenominator N i/2⌋:ℝ) ≤ (z i:ℝ) := by exact_mod_cast (hz i).1
  have h₂ : (z i:ℝ) ≤ (⌊(b.lower i+b.width i)*gridDenominator N i/2⌋:ℝ)+1 := by
    exact_mod_cast (hz i).2
  refine ⟨(Int.sub_one_lt_floor _).le.trans h₁,?_⟩
  linarith [Int.floor_le ((b.lower i+b.width i)*gridDenominator N i/2)]

private theorem gridDenominator_nonneg (N : ℕ) (i : Fin 4) : 0 ≤ gridDenominator N i := by
  unfold gridDenominator
  split <;> positivity

private theorem gridInChart_displacement {b : LandscapeEndpointChart} {N : ℕ}
    {z z' : Fin 4 → ℤ} (hz : GridInChart b N z) (hz' : GridInChart b N z')
    (i : Fin 4) (hN : 4 ≤ gridDenominator N i) : |(z' i:ℝ)-(z i:ℝ)| ≤ gridDenominator N i := by
  have hw := mul_le_mul_of_nonneg_right (b.width_le i) (gridDenominator_nonneg N i)
  have h := gridInChart_bounds hz i
  have h' := gridInChart_bounds hz' i
  rw [abs_le]
  constructor <;> nlinarith

private def gridSource (z : Fin 4 → ℤ) : EvenSite := evenPolymerGridSite (z 0) (z 1)

private def gridTarget (z : Fin 4 → ℤ) : EvenSite := evenPolymerGridSite (z 2) (z 3)

private theorem gridInChart_duration {b : LandscapeEndpointChart} {N : ℕ} {z : Fin 4 → ℤ}
    (hz : GridInChart b N z) (hN : 4 ≤ (N:ℝ))
    (hLarge : 8 ≤ (b.lower 3-(b.lower 1+b.width 1))*N) :
    time (gridSource z) ≤ time (gridTarget z) ∧
    (b.lower 3-(b.lower 1+b.width 1))/2*N ≤ (stepCount (gridSource z) (gridTarget z):ℝ) ∧
    (stepCount (gridSource z) (gridTarget z):ℝ) ≤ (b.lower 3+b.width 3-b.lower 1+1)*N := by
  have h₁ := gridInChart_bounds hz 1
  have h₃ := gridInChart_bounds hz 3
  norm_num [gridDenominator] at h₁ h₃
  have ht : (2*(z 1:ℝ)) ≤ 2*(z 3:ℝ) := by nlinarith [h₁.2,h₃.1]
  have hztime : time (gridSource z) ≤ time (gridTarget z) := by
    simp only [gridSource,gridTarget,time_evenPolymerGridSite]
    exact_mod_cast ht
  have hc : (stepCount (gridSource z) (gridTarget z):ℝ) =
      2*(z 3:ℝ)-2*(z 1:ℝ) := by
    rw [stepCount,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hztime)]
    simp [gridSource,gridTarget]
  refine ⟨hztime,?_⟩
  rw [hc]
  constructor <;> nlinarith [h₁.1,h₁.2,h₃.1,h₃.2]

private theorem gridInChart_positions {b : LandscapeEndpointChart} {N : ℕ} {z : Fin 4 → ℤ}
    (hz : GridInChart b N z) (h : 0 ≤ b.lower 0 ∧ 0 ≤ b.lower 2) :
    0 ≤ position (gridSource z) ∧ 0 ≤ position (gridTarget z) := by
  have hs (i : Fin 4) (hi : 0 ≤ b.lower i) : 0 ≤ z i :=
    (Int.floor_nonneg.mpr (div_nonneg (mul_nonneg hi (gridDenominator_nonneg N i)) (by norm_num))).trans (hz i).1
  simpa [gridSource,gridTarget] using
    And.intro (mul_nonneg (by decide : (0:ℤ) ≤ 2) (hs 0 h.1))
      (mul_nonneg (by decide : (0:ℤ) ≤ 2) (hs 2 h.2))

private def latticeValue (N : ℕ) (kind : WalkKind) (α : ℝ) (z : Fin 4 → ℤ) : Environment → ℝ :=
  normalizedLogGammaPartition N kind α (gridSource z) (gridTarget z)

set_option maxHeartbeats 600000 in
private theorem eventually_latticeValue_chart_increment (b : LandscapeEndpointChart)
    (kind : WalkKind) (α : ℝ) (hDom : kind = .full ∨ (0 ≤ b.lower 0 ∧ 0 ≤ b.lower 2))
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 4) (z z' : Fin 4 → ℤ),
      GridInChart b N z → GridInChart b N z' → (∀ j, j ≠ i → z j = z' j) →
      HasLpIncrement (environmentLaw (latticeTheta N)) ((2*r:ℕ):ℝ≥0∞)
        (latticeValue N kind α z) (latticeValue N kind α z')
        (H*((2/gridDenominator N i)*|(z i:ℝ)-(z' i:ℝ)|)^(1/8:ℝ)) := by
  let τ := (b.lower 3-(b.lower 1+b.width 1))/2
  let T := b.lower 3+b.width 3-b.lower 1+1
  have hτ : 0 < τ := half_pos (sub_pos.mpr b.time_separated)
  have hT : 0 < T := by
    unfold T
    linarith [b.time_separated,b.width_pos 1,b.width_pos 3]
  obtain ⟨C,hC,hInit⟩ := eventually_normalizedLogGammaPartition_initial_hasLpIncrement α hτ hT r hr
  obtain ⟨D,hD,hTerm⟩ := eventually_normalizedLogGammaPartition_terminal_hasLpIncrement α hτ hT r hr
  refine ⟨max C D, hC.trans (le_max_left ..), ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSqrt := tendsto_sqrt_atTop.comp hNat
  have hLarge : ∀ᶠ N : ℕ in atTop, 8 ≤ (b.lower 3-(b.lower 1+b.width 1))*(N:ℝ) :=
    (hNat.const_mul_atTop (sub_pos.mpr b.time_separated)).eventually_ge_atTop _
  filter_upwards [hInit,hTerm,hNat.eventually_ge_atTop 4,hSqrt.eventually_ge_atTop 4,hLarge]
    with N hInit hTerm hN hS hLarge
  change 4 ≤ (N:ℝ) at hN
  change 4 ≤ sqrt (N:ℝ) at hS
  have hDen (i : Fin 4) : 4 ≤ gridDenominator N i := by
    unfold gridDenominator
    split <;> assumption
  let _ : Fact (1 ≤ ((2*r:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*r by omega)⟩
  have hOrdered (i : Fin 4) (z z' : Fin 4 → ℤ)
      (hz : GridInChart b N z) (hz' : GridInChart b N z')
      (hSame : ∀ j, j ≠ i → z j = z' j) (hOrd : z i ≤ z' i) :
      HasLpIncrement (environmentLaw (latticeTheta N)) ((2*r:ℕ):ℝ≥0∞)
        (latticeValue N kind α z') (latticeValue N kind α z)
        (max C D*((2/gridDenominator N i)*|(z i:ℝ)-(z' i:ℝ)|)^(1/8:ℝ)) := by
    let u := (z' i-z i).toNat
    have hu : (u:ℤ) = z' i-z i := Int.toNat_of_nonneg (sub_nonneg.mpr hOrd)
    have huR : (u:ℝ) = (z' i:ℝ)-(z i:ℝ) := by exact_mod_cast hu
    have hAdd : z' i = z i+(u:ℤ) := by omega
    have hAbs : |(z i:ℝ)-(z' i:ℝ)| = (u:ℝ) := by rw [abs_sub_comm,← huR,abs_of_nonneg (Nat.cast_nonneg _)]
    have hU : (u:ℝ) ≤ gridDenominator N i := by
      rw [← hAbs,abs_sub_comm]
      exact gridInChart_displacement hz hz' i (hDen i)
    have hRatio : (u:ℝ)/gridDenominator N i ≤ (2/gridDenominator N i)*|(z i:ℝ)-(z' i:ℝ)| := by
      rw [hAbs,div_mul_eq_mul_div, mul_comm (2:ℝ)]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) u]) (gridDenominator_nonneg N i)
    have hBound {K : ℝ} (hK : 0 ≤ K) (hKC : K ≤ max C D) :
        K*((u:ℝ)/gridDenominator N i)^(1/8:ℝ) ≤
          max C D*((2/gridDenominator N i)*|(z i:ℝ)-(z' i:ℝ)|)^(1/8:ℝ) :=
      mul_le_mul hKC (rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (gridDenominator_nonneg N i)) hRatio
        (by norm_num)) (rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (gridDenominator_nonneg N i)) _)
        (hK.trans hKC)
    obtain ⟨ht,hl,hh⟩ := gridInChart_duration hz hN hLarge
    obtain ⟨ht',hl',hh'⟩ := gridInChart_duration hz' hN hLarge
    have hp : kind = .full ∨ (0 ≤ position (gridSource z) ∧ 0 ≤ position (gridSource z') ∧
        0 ≤ position (gridTarget z)) := hDom.imp_right fun h ↦
      ⟨(gridInChart_positions hz h).1,(gridInChart_positions hz' h).1,(gridInChart_positions hz h).2⟩
    have hq : kind = .full ∨ (0 ≤ position (gridSource z) ∧ 0 ≤ position (gridTarget z) ∧
        0 ≤ position (gridTarget z')) := hDom.imp_right fun h ↦
      ⟨(gridInChart_positions hz h).1,(gridInChart_positions hz h).2,(gridInChart_positions hz' h).2⟩
    have hStart (h : i = 2 ∨ i = 3) : gridSource z = gridSource z' := by
      unfold gridSource
      rw [hSame 0 (by rcases h with h|h <;> rw [h] <;> decide),
        hSame 1 (by rcases h with h|h <;> rw [h] <;> decide)]
    have hEnd (h : i = 0 ∨ i = 1) : gridTarget z' = gridTarget z := by
      unfold gridTarget
      rw [hSame 2 (by rcases h with h|h <;> rw [h] <;> decide),
        hSame 3 (by rcases h with h|h <;> rw [h] <;> decide)]
    fin_cases i
    · have he := hEnd (Or.inl rfl)
      rw [he] at ht' hl' hh'
      have h := (hInit kind _ _ _ ht ht' hl hl' hh hh' hp).1 u
        (by simpa [gridDenominator] using hU)
        (by simp [gridSource,hSame 1 (by decide)])
        (by
          simp only [gridSource,position_evenPolymerGridSite]
          have hIndex : (⟨0, by decide⟩ : Fin 4) = 0 := Fin.ext (by decide)
          rw [← hIndex]
          simpa only [mul_add] using congrArg (fun x : ℤ ↦ 2*x) hAdd)
      unfold latticeValue
      rw [he]
      exact h.mono (by simpa [gridDenominator] using hBound hC (le_max_left C D))
    · have he := hEnd (Or.inr rfl)
      rw [he] at ht' hl' hh'
      have h := (hInit kind _ _ _ ht ht' hl hl' hh hh' hp).2 u
        (by exact_mod_cast (show (u:ℝ) ≤ N by simpa [gridDenominator] using hU))
        (by simp [gridSource,hSame 0 (by decide)])
        (by
          simp only [gridSource,time_evenPolymerGridSite]
          have hIndex : (⟨1, by decide⟩ : Fin 4) = 1 := Fin.ext (by decide)
          rw [← hIndex]
          simpa only [mul_add] using congrArg (fun x : ℤ ↦ 2*x) hAdd)
      unfold latticeValue
      rw [he]
      exact h.mono (by simpa [gridDenominator] using hBound hC (le_max_left C D))
    · have he := hStart (Or.inl rfl)
      rw [← he] at ht' hl' hh'
      have h := (hTerm kind _ _ _ ht ht' hl hl' hh hh' hq).1 u
        (by simpa [gridDenominator] using hU)
        (by simp [gridTarget,hSame 3 (by decide)])
        (by
          simp only [gridTarget,position_evenPolymerGridSite]
          have hIndex : (⟨2, by decide⟩ : Fin 4) = 2 := Fin.ext (by decide)
          rw [← hIndex]
          simpa only [mul_add] using congrArg (fun x : ℤ ↦ 2*x) hAdd)
      unfold latticeValue
      rw [← he]
      exact h.mono (by simpa [gridDenominator] using hBound hD (le_max_right C D))
    · have he := hStart (Or.inr rfl)
      rw [← he] at ht' hl' hh'
      have h := (hTerm kind _ _ _ ht ht' hl hl' hh hh' hq).2 u
        (by exact_mod_cast (show (u:ℝ) ≤ N by simpa [gridDenominator] using hU))
        (by simp [gridTarget,hSame 2 (by decide)])
        (by
          simp only [gridTarget,time_evenPolymerGridSite]
          have hIndex : (⟨3, by decide⟩ : Fin 4) = 3 := Fin.ext (by decide)
          rw [← hIndex]
          simpa only [mul_add] using congrArg (fun x : ℤ ↦ 2*x) hAdd)
      unfold latticeValue
      rw [← he]
      exact h.mono (by simpa [gridDenominator] using hBound hD (le_max_right C D))
  intro i z z' hz hz' hSame
  rcases le_total (z i) (z' i) with h|h
  · exact (hOrdered i z z' hz hz' hSame h).symm
  · simpa only [abs_sub_comm (z' i:ℝ)] using
      hOrdered i z' z hz' hz (fun j hj ↦ (hSame j hj).symm) h

private def chartMesh (b : LandscapeEndpointChart) (N : ℕ) (u : UnitCube (Fin 4)) (i : Fin 4) : ℝ :=
  chartCoordinate b u i*gridDenominator N i/2

private theorem chartMesh_monotone (b : LandscapeEndpointChart) (N : ℕ) (i : Fin 4)
    {u v : UnitCube (Fin 4)} (h : (u i:ℝ) ≤ (v i:ℝ)) :
    chartMesh b N u i ≤ chartMesh b N v i := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine mul_le_mul_of_nonneg_right ?_ (gridDenominator_nonneg N i)
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (b.width_pos i).le) _

private theorem gridInChart_of_chartMesh {b : LandscapeEndpointChart} {N : ℕ}
    {u v : UnitCube (Fin 4)} {z : Fin 4 → ℤ}
    (h : ∀ i, ⌊chartMesh b N u i⌋ ≤ z i ∧ z i ≤ ⌊chartMesh b N v i⌋+1) :
    GridInChart b N z := by
  intro i
  have hScale (a c : ℝ) (hac : a ≤ c) : a*gridDenominator N i/2 ≤ c*gridDenominator N i/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hac (gridDenominator_nonneg N i)) (by norm_num)
  exact ⟨(Int.floor_mono (hScale _ _ (chartCoordinate_bounds b u i).1)).trans (h i).1,
    (h i).2.trans (add_le_add_left (Int.floor_mono (hScale _ _ (chartCoordinate_bounds b v i).2)) _)⟩

private theorem chart_point_eq_multilinear (N : ℕ) (kind : WalkKind) (α : ℝ)
    (b : LandscapeEndpointChart) (u : UnitCube (Fin 4)) (ω : Environment) :
    interpolatedLogGammaPartition N kind α (b.point u).val.1 (b.point u).val.2 ω =
      multilinearInterpolate 4 (fun z ↦ latticeValue N kind α z ω) (chartMesh b N u) := by
  rw [interpolatedLogGammaPartition_eq_multilinear]
  congr 1
  funext i
  fin_cases i <;> simp [chartMesh,chartCoordinate,gridDenominator,
    LandscapeEndpointChart.point,landscapeEndpointBox]

set_option maxHeartbeats 600000 in
/-- All sufficiently fine interpolants obey the same moment bound for
increments on an endpoint box, including chart faces at the wall. -/
theorem eventually_interpolatedLogGammaPartition_chart_increment (b : LandscapeEndpointChart)
    (kind : WalkKind) (α : ℝ) (hDom : kind = .full ∨ (0 ≤ b.lower 0 ∧ 0 ≤ b.lower 2))
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ (u v : UnitCube (Fin 4)) (δ : ℝ), 0 ≤ δ →
      (∀ i, |(u i:ℝ)-(v i:ℝ)| ≤ δ) →
      HasLpIncrement (environmentLaw (latticeTheta N)) ((2*r:ℕ):ℝ≥0∞)
        (interpolatedLogGammaPartition N kind α (b.point u).val.1 (b.point u).val.2)
        (interpolatedLogGammaPartition N kind α (b.point v).val.1 (b.point v).val.2)
        (H*δ^(1/8:ℝ)) := by
  obtain ⟨B,hB,hGrid⟩ := eventually_latticeValue_chart_increment b kind α hDom r hr
  refine ⟨12*B,by positivity,?_⟩
  filter_upwards [hGrid,eventually_gt_atTop 0] with N hGrid hN
  let _ : Fact (1 ≤ ((2*r:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*r by omega)⟩
  let P (u : UnitCube (Fin 4)) := interpolatedLogGammaPartition N kind α (b.point u).val.1 (b.point u).val.2
  have hDen (i : Fin 4) : 0 < gridDenominator N i := by
    have := Nat.cast_pos (α := ℝ) |>.mpr hN
    unfold gridDenominator
    split <;> positivity
  have hAxis (i : Fin 4) (u v : UnitCube (Fin 4)) (hOrd : (u i:ℝ) ≤ (v i:ℝ))
      (hSame : ∀ j, j ≠ i → u j = v j) :
      HasLpIncrement (environmentLaw (latticeTheta N)) ((2*r:ℕ):ℝ≥0∞) (P v) (P u)
        (3*B*|(u i:ℝ)-(v i:ℝ)|^(1/8:ℝ)) := by
    have he : (2/gridDenominator N i)*(chartMesh b N v i-chartMesh b N u i) =
        b.width i*((v i:ℝ)-(u i:ℝ)) := by
      unfold chartMesh chartCoordinate
      field_simp [(hDen i).ne']
      ring
    have hLe : (2/gridDenominator N i)*(chartMesh b N v i-chartMesh b N u i) ≤
        |(u i:ℝ)-(v i:ℝ)| := by
      rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hOrd)]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hOrd) (b.width_le i)
    have h := hasLpIncrement_multilinearInterpolate_coordinate
      (μ := environmentLaw (latticeTheta N)) (p := ((2*r:ℕ):ℝ≥0∞))
      (latticeValue N kind α) (chartMesh b N u) (chartMesh b N v) i hB
      (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)
      (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (hDen i).le) (chartMesh_monotone b N i hOrd)
      (fun j hj ↦ by simp only [chartMesh,chartCoordinate,hSame j hj])
      (fun s t hs ht hst ↦ hGrid i s t (gridInChart_of_chartMesh hs) (gridInChart_of_chartMesh ht) hst)
    have hh := h.mono (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by rw [he]; exact mul_nonneg (b.width_pos i).le (sub_nonneg.mpr hOrd)) hLe (by norm_num : (0:ℝ) ≤ 1/8)) (by positivity))
    exact hh.of_ae_eq (ae_of_all _ fun ω ↦ (chart_point_eq_multilinear N kind α b v ω).symm)
      (ae_of_all _ fun ω ↦ (chart_point_eq_multilinear N kind α b u ω).symm)
  have hAxis' (i : Fin 4) (u v : UnitCube (Fin 4)) (δ : ℝ)
      (hi : |(u i:ℝ)-(v i:ℝ)| ≤ δ) (hSame : ∀ j, j ≠ i → u j = v j) :
      HasLpIncrement (environmentLaw (latticeTheta N)) ((2*r:ℕ):ℝ≥0∞) (P u) (P v)
        (3*B*δ^(1/8:ℝ)) := by
    have hNrm := mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hi
      (show (0:ℝ) ≤ 1/8 by norm_num)) (show 0 ≤ 3*B by positivity)
    rcases le_total (u i:ℝ) (v i:ℝ) with h|h
    · exact (hAxis i u v h hSame).symm.mono hNrm
    · apply (hAxis i v u h (fun j hj ↦ (hSame j hj).symm)).mono
      rwa [abs_sub_comm (v i:ℝ)]
  intro u v δ _ hδ
  let w₁ : UnitCube (Fin 4) := ![v 0,u 1,u 2,u 3]
  let w₂ : UnitCube (Fin 4) := ![v 0,v 1,u 2,u 3]
  let w₃ : UnitCube (Fin 4) := ![v 0,v 1,v 2,u 3]
  have h₁ := hAxis' 0 u w₁ δ (by simpa [w₁] using hδ 0)
    (by intro j hj; fin_cases j <;> first | exact (hj rfl).elim | rfl)
  have h₂ := hAxis' 1 w₁ w₂ δ (by simpa [w₁,w₂] using hδ 1)
    (by intro j hj; fin_cases j <;> first | exact (hj rfl).elim | rfl)
  have h₃ := hAxis' 2 w₂ w₃ δ (by simpa [w₂,w₃] using hδ 2)
    (by intro j hj; fin_cases j <;> first | exact (hj rfl).elim | rfl)
  have h₄ := hAxis' 3 w₃ v δ (by simpa [w₃] using hδ 3)
    (by intro j hj; fin_cases j <;> first | exact (hj rfl).elim | rfl)
  exact (h₁.trans (h₂.trans (h₃.trans h₄))).mono (by linarith)

set_option maxHeartbeats 600000 in
/-- The interpolants have a common modulus in probability on each
time-separated box. The exceptional probability decays geometrically
with the dyadic scale. -/
theorem exists_interpolatedLogGammaPartition_chart_modulus (b : LandscapeEndpointChart)
    (kind : WalkKind) (α : ℝ) (hDom : kind = .full ∨ (0 ≤ b.lower 0 ∧ 0 ≤ b.lower 2)) :
    ∃ A q : ℝ, 0 < A ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      (environmentLaw (latticeTheta N)) {ω | ∃ u v : UnitCube (Fin 4),
        (∀ j, |(u j:ℝ)-(v j:ℝ)| ≤ 1/(2:ℝ)^m) ∧ A*q^m <
          |interpolatedLogGammaPartition N kind α (b.point u).val.1 (b.point u).val.2 ω -
            interpolatedLogGammaPartition N kind α (b.point v).val.1 (b.point v).val.2 ω|} ≤
      2592*(1/2:ℝ≥0∞)^m := by
  obtain ⟨H,hH,hGrid⟩ := eventually_interpolatedLogGammaPartition_chart_increment b kind α hDom 40 (by decide)
  let q := ((2:ℝ)^(1/16:ℝ))⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) (by norm_num))
  have hqPow (n : ℕ) : (1/(2:ℝ)^n)^(1/8:ℝ) = q^n*q^n := by
    rw [← pow_two,← pow_mul]
    unfold q
    rw [one_div,inv_rpow (by positivity),inv_pow,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    ring_nf
  have hq80 : q^80 = (1/2:ℝ)^5 := by
    unfold q
    rw [inv_pow,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  let M := max 1 H
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  let A := M+2*(M*q/(1-q))
  have hqdiv : 0 < 1-q := sub_pos.mpr hq₁
  refine ⟨A,q,by unfold A; positivity,hq,hq₁,?_⟩
  filter_upwards [hGrid] with N hGrid
  intro m
  let μ := environmentLaw (latticeTheta N)
  let P (u : UnitCube (Fin 4)) := interpolatedLogGammaPartition N kind α (b.point u).val.1 (b.point u).val.2
  have hCont (ω : Environment) : Continuous (fun u ↦ P u ω) :=
    (continuous_interpolatedLogGammaPartition N kind α ω).comp (continuous_subtypeVal.comp b.point.continuous)
  let I (n : ℕ) := DyadicCubeGrid (Fin 4) n × (Fin 4 → Fin 3)
  let E (n : ℕ) (j : I n) := {ω | M*q^n <
    |P (dyadicCubePoint n (dyadicCubeNeighbor j.1 j.2)) ω-P (dyadicCubePoint n j.1) ω|}
  have hE (n : ℕ) (j : I n) : μ (E n j) ≤ ((1/2:ℝ≥0∞)^5)^n := by
    obtain ⟨F,hF,hBound⟩ := hGrid (dyadicCubePoint n (dyadicCubeNeighbor j.1 j.2))
      (dyadicCubePoint n j.1) (1/(2:ℝ)^n) (by positivity) (dyadicCubeNeighbor_close j.1 j.2)
    change ‖F‖ ≤ H*(1/(2:ℝ)^n)^(1/8:ℝ) at hBound
    rw [hqPow] at hBound
    have hTh : 0 < M*q^n := by positivity
    have hB : ‖F‖ ≤ (M*q^n)*q^n := hBound.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    have hP := measure_lt_dist_le_of_ae_eq_Lp (k := 80) (by decide) F hF hTh
    simp only [Real.dist_eq] at hP
    apply hP.trans
    let _ : Fact (1 ≤ ((2*40:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
    have hPow : ‖F‖^80 / (M*q^n)^80 ≤ (q^n)^80 := by
      apply (div_le_iff₀ (pow_pos hTh _)).mpr
      exact (pow_le_pow_left₀ (norm_nonneg F) hB 80).trans_eq
        ((mul_pow (M*q^n) (q^n) 80).trans (mul_comm _ _))
    refine (ENNReal.ofReal_le_ofReal hPow).trans_eq ?_
    have hHalf : ENNReal.ofReal (1/2:ℝ) = (1/2:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
      simp
    calc
      ENNReal.ofReal ((q^n)^80) = ENNReal.ofReal ((q^80)^n) := by rw [← pow_mul,Nat.mul_comm n 80,pow_mul]
      _ = ((1/2:ℝ≥0∞)^5)^n := by
        rw [hq80,ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ (1/2)^5),
          ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),hHalf]
  have hCard (n : ℕ) : Fintype.card (I n) ≤ 1296*2^(4*n) := by
    change Fintype.card ((Fin 4 → Fin (2^n+1)) × (Fin 4 → Fin 3)) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    have h : 2^n+1 ≤ 2*2^n := by
      have hh : 0 < (2:ℕ)^n := by positivity
      omega
    calc
      _ ≤ (2*2^n)^4*3^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)
      _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm n 4]; ring
  have hUnion (n : ℕ) : μ (⋃ j, E n j) ≤ 1296*(1/2:ℝ≥0∞)^n := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum (hE n)).trans ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hC : (Fintype.card (I n):ℝ≥0∞) ≤ 1296*2^(4*n) := by exact_mod_cast hCard n
    have h : (Fintype.card (I n):ℝ≥0∞)*((1/2:ℝ≥0∞)^5)^n ≤
        (1296*2^(4*n))*((1/2:ℝ≥0∞)^5)^n := by gcongr
    refine h.trans_eq ?_
    have hBase : (2:ℝ≥0∞)^4*(1/2)^5 = 1/2 := by
      rw [one_div,pow_succ ((2:ℝ≥0∞)⁻¹) 4,← mul_assoc,← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul]
    rw [pow_mul 2 4 n,mul_assoc,← mul_pow,hBase]
  have hSubset : {ω | ∃ u v : UnitCube (Fin 4),
        (∀ j, |(u j:ℝ)-(v j:ℝ)| ≤ 1/(2:ℝ)^m) ∧ A*q^m < |P u ω-P v ω|} ⊆
      ⋃ k : ℕ, ⋃ j, E (m+k) j := by
    intro ω hω
    by_contra hn
    obtain ⟨u,v,huv,hBad⟩ := hω
    have hEdge (n : ℕ) (hn' : m ≤ n) (i : DyadicCubeGrid (Fin 4) n) (c : Fin 4 → Fin 3) :
        ‖P (dyadicCubePoint n (dyadicCubeNeighbor i c)) ω-P (dyadicCubePoint n i) ω‖ ≤ M*q^n := by
      rw [Real.norm_eq_abs]
      by_contra! h
      apply hn
      refine mem_iUnion.mpr ⟨n-m,?_⟩
      rw [Nat.add_sub_of_le hn']
      exact mem_iUnion.mpr ⟨(i,c),h⟩
    have h := norm_cube_sub_le_of_dyadic_neighbors (fun z ↦ P z ω) (hCont ω) m hM.le hq.le hq₁ hEdge u v huv
    rw [Real.norm_eq_abs] at h
    have he : M*q^m+2*(M*q^(m+1)/(1-q)) = A*q^m := by rw [pow_succ]; unfold A; ring
    exact (not_lt_of_ge (h.trans_eq he)) hBad
  refine (measure_mono hSubset).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun k ↦ hUnion (m+k)).trans_eq ?_))
  simp_rw [pow_add,← mul_assoc]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,
    show (1-(1/2:ℝ≥0∞))⁻¹ = 2 by norm_num]
  calc
    _ = (1296*2:ℝ≥0∞)*(1/2)^m := by ac_rfl
    _ = _ := by norm_num

end HalfSpaceKPZ.Polymer
