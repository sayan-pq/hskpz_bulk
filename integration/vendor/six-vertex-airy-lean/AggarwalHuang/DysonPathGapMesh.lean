import AggarwalHuang.SmallSupportDysonLemma424FixedTime
import AggarwalHuang.HermitianUniformRigidity

/-!
# A left-mesh reduction for simultaneous Dyson gaps

The gap allowance grows with the square root of physical time.
Choosing the mesh point to the left preserves its leading coefficient.
A path modulus supplies the remaining error uniformly over ranks.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

local instance (n : ℕ) : MeasurableSpace (VectorUnitPath n) := borel _
local instance (n : ℕ) : BorelSpace (VectorUnitPath n) := ⟨rfl⟩

theorem exists_heatMeshTime_left_near {q : ℕ} (hq : 0 < q) (u : UnitTime) :
    ∃ j : Fin (q+1),(heatMeshTime q j:ℝ) ≤ u ∧
      |(u:ℝ)-(heatMeshTime q j:ℝ)| ≤ (q:ℝ)⁻¹ := by
  let j := ⌊(u:ℝ)*(q:ℝ)⌋₊
  have hqReal : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hj : j ≤ q := Nat.floor_le_of_le (mul_le_of_le_one_left hqReal.le u.property.2)
  have hLower : (j:ℝ) ≤ (u:ℝ)*(q:ℝ) := Nat.floor_le (mul_nonneg u.property.1 hqReal.le)
  have hUpper : (u:ℝ)*(q:ℝ) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,(div_le_iff₀ hqReal).mpr hLower,?_⟩
  change |(u:ℝ)-(j:ℝ)/(q:ℝ)| ≤ (q:ℝ)⁻¹
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hqReal).mpr hLower)),← one_div]
  apply (le_div_iff₀ hqReal).mpr
  rw [sub_mul,div_mul_cancel₀ _ hqReal.ne']
  linarith only [hUpper]

def spectralPathModulusFailure (n : ℕ) (H : ℝ) : Set (VectorUnitPath n) :=
  {p | ∃ i : Fin n,∃ s t : UnitTime,H*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t i-p s i|}

def spectralPathGapFailure (n : ℕ) (a B R η : ℝ) : Set (VectorUnitPath n) :=
  {p | ∃ u : UnitTime,a ≤ B*(u:ℝ) ∧ p u ∈ spectralAbsoluteGapFailure n (R*Real.sqrt (B*(u:ℝ))) η}

def spectralPathMeshGapFailure (n q : ℕ) (a B R η : ℝ) (j : Fin (q+1)) : Set (VectorUnitPath n) :=
  {p | a/2 ≤ B*(heatMeshTime q j:ℝ) ∧
    p (heatMeshTime q j) ∈ spectralAbsoluteGapFailure n (R*Real.sqrt (B*(heatMeshTime q j:ℝ))) η}

theorem isOpen_spectralAbsoluteGapFailure (n : ℕ) (R η : ℝ) :
    IsOpen (spectralAbsoluteGapFailure n R η) := by
  have hEq : spectralAbsoluteGapFailure n R η=⋃ i : Fin n,⋃ j : Fin n,
      ⋃ (_ : i < j),⋃ (_ : j.val < n/2),
        {z : Fin n → ℝ | R*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i < |z i.rev-z j.rev|} := by
    ext z
    simp only [spectralAbsoluteGapFailure,mem_setOf_eq,mem_iUnion,exists_prop]
  rw [hEq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by fun_prop)

theorem isOpen_spectralPathModulusFailure (n : ℕ) (H : ℝ) :
    IsOpen (spectralPathModulusFailure n H) := by
  have hEq : spectralPathModulusFailure n H=⋃ i : Fin n,⋃ s : UnitTime,⋃ t : UnitTime,
      {p : VectorUnitPath n | H*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t i-p s i|} := by
    ext p
    simp only [spectralPathModulusFailure,mem_setOf_eq,mem_iUnion]
  rw [hEq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by fun_prop)

theorem isOpen_spectralPathGapFailure (n : ℕ) (a B R η : ℝ) :
    IsOpen (spectralPathGapFailure n a B R η) := by
  have hEq : spectralPathGapFailure n a B R η=⋃ u : {u : UnitTime // a ≤ B*(u:ℝ)},
      (fun p : VectorUnitPath n => p u.val) ⁻¹'
        spectralAbsoluteGapFailure n (R*Real.sqrt (B*(u.val:ℝ))) η := by
    ext p
    simp only [spectralPathGapFailure,mem_setOf_eq,mem_iUnion,mem_preimage,Subtype.exists,exists_prop]
  rw [hEq]
  exact isOpen_iUnion fun u => (isOpen_spectralAbsoluteGapFailure n _ _).preimage (continuous_eval_const u.val)

theorem spectralAbsoluteGapFailure_mono_error {n : ℕ} {R η η' : ℝ} (hη : η ≤ η') :
    spectralAbsoluteGapFailure n R η' ⊆ spectralAbsoluteGapFailure n R η := by
  rintro p ⟨i,j,hij,hj,hFail⟩
  refine ⟨i,j,hij,hj,?_⟩
  have hInv : 0 ≤ onScaleInverseRank i := Real.rpow_nonneg (by positivity) _
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hη hInv) _).trans_lt hFail

theorem spectralPathGapFailure_mono_error {n : ℕ} {a B R η η' : ℝ} (hη : η ≤ η') :
    spectralPathGapFailure n a B R η' ⊆ spectralPathGapFailure n a B R η := by
  rintro p ⟨u,hu,hFail⟩
  exact ⟨u,hu,spectralAbsoluteGapFailure_mono_error hη hFail⟩

theorem spectralPathGapFailure_subset_mesh_and_modulus
    {n q : ℕ} (hq : 0 < q) {a B R η η' H : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H) (hCut : B*(q:ℝ)⁻¹ ≤ a/2)
    (hSlack : ∀ i : Fin n,2*H*((q:ℝ)⁻¹)^(1/3:ℝ) ≤ η'*onScaleInverseRank i) :
    spectralPathGapFailure n a B R (η+η') ⊆ spectralPathModulusFailure n H ∪
      ⋃ j : Fin (q+1),spectralPathMeshGapFailure n q a B R η j := by
  intro p hp
  by_contra hBad
  have hNoMod : p ∉ spectralPathModulusFailure n H := fun h => hBad (Or.inl h)
  have hNoMesh (j : Fin (q+1)) : p ∉ spectralPathMeshGapFailure n q a B R η j :=
    fun h => hBad (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  obtain ⟨u,hu,i,j,hij,hj,hFail⟩ := hp
  obtain ⟨k,hLeft,hNear⟩ := exists_heatMeshTime_left_near hq u
  let v := heatMeshTime q k
  have hTime : a/2 ≤ B*(v:ℝ) := by
    have hDifference : (u:ℝ)-(v:ℝ) ≤ (q:ℝ)⁻¹ := (le_abs_self _).trans hNear
    have h := mul_le_mul_of_nonneg_left hDifference hB
    linarith only [hu,h,hCut]
  have hPoint : |p v i.rev-p v j.rev| ≤
      R*Real.sqrt (B*(v:ℝ))*(onScaleRankHeight j-onScaleRankHeight i)+η*onScaleInverseRank i :=
    not_lt.mp (fun h => hNoMesh k ⟨hTime,i,j,hij,hj,h⟩)
  let e := H*((q:ℝ)⁻¹)^(1/3:ℝ)
  have hMove (l : Fin n) : |p u l-p v l| ≤ e := by
    have h := not_lt.mp (fun h => hNoMod ⟨l,v,u,h⟩)
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hNear (by norm_num : (0:ℝ) ≤ 1/3)) hH)
  have hRank : 0 ≤ onScaleRankHeight j-onScaleRankHeight i := by
    apply sub_nonneg.mpr
    unfold onScaleRankHeight
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) _) (by norm_num)
  have hCoefficient : R*Real.sqrt (B*(v:ℝ))*(onScaleRankHeight j-onScaleRankHeight i) ≤
      R*Real.sqrt (B*(u:ℝ))*(onScaleRankHeight j-onScaleRankHeight i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLeft hB)) hR) hRank
  have hTriangle : |p u i.rev-p u j.rev| ≤
      |p v i.rev-p v j.rev|+|p u i.rev-p v i.rev|+|p u j.rev-p v j.rev| := by
    have hEq : p u i.rev-p u j.rev=(p v i.rev-p v j.rev)+
        (p u i.rev-p v i.rev)-(p u j.rev-p v j.rev) := by ring
    rw [hEq]
    exact (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
  have hSlackI : 2*e ≤ η'*onScaleInverseRank i := by simpa only [e,mul_assoc] using hSlack i
  have hI := hMove i.rev
  have hJ := hMove j.rev
  rw [add_mul] at hFail
  linarith only [hFail,hPoint,hCoefficient,hTriangle,hSlackI,hI,hJ]

theorem measure_spectralPathGapFailure_le_mesh_and_modulus
    {n q : ℕ} (hq : 0 < q) (μ : Measure (VectorUnitPath n)) {a B R η η' H : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H) (hCut : B*(q:ℝ)⁻¹ ≤ a/2)
    (hSlack : ∀ i : Fin n,2*H*((q:ℝ)⁻¹)^(1/3:ℝ) ≤ η'*onScaleInverseRank i)
    {pMod pGap : ℝ≥0∞} (hMod : μ (spectralPathModulusFailure n H) ≤ pMod)
    (hPoints : ∀ j : Fin (q+1),μ (spectralPathMeshGapFailure n q a B R η j) ≤ pGap) :
    μ (spectralPathGapFailure n a B R (η+η')) ≤ pMod+((q+1:ℕ):ℝ≥0∞)*pGap := by
  have hSub := spectralPathGapFailure_subset_mesh_and_modulus (η:=η) hq hB hR hH hCut hSlack
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hMod ?_))
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun j _ => hPoints j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end AggarwalHuang
