module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsZigzag

/-! # The finite symmetric gRSK ensemble for the half-space polymer -/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The independent input logs, including the diagonal factor of one
half, for the actual Robin environment. -/
@[expose] noncomputable def halfSpaceGibbsArrayInput (T : ℕ) (θ α : ℝ) (ω : Environment)
    (p : GRSKTrapezoidLowerIndex (T:ℤ) 0) : ℝ :=
  let v := (grskTrapezoidLowerEquivSites (T:ℤ) 0 p).val
  log (grskSymmetricScale p.val * halfWeights (bulkWeight ω) (boundaryWeight θ α ω) v)

/-- The logarithmic output array at height time `2*T`, in the
independent lower-triangle coordinates. -/
@[expose] noncomputable def halfSpaceGibbsArray (T : ℕ) (θ α : ℝ) (ω : Environment) :
    GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ :=
  grskTrapezoidLogSweep (T:ℤ) 0 (halfSpaceGibbsArrayInput T θ α ω)

theorem map_halfSpaceGibbsArray_eq_density (T : ℕ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) :
    (environmentLaw θ).map (halfSpaceGibbsArray T θ α) =
      volume.withDensity (grskTrapezoidLogOutputDensity (T := (T:ℤ)) (m := 0) le_rfl (by positivity) θ α) := by
  let A (ω : Environment) (v : wallTailTrapezoid (T:ℤ) 0) :=
    halfWeights (bulkWeight ω) (boundaryWeight θ α ω) v.val
  let B (w : wallTailTrapezoid (T:ℤ) 0 → ℝ) (p : GRSKTrapezoidLowerIndex (T:ℤ) 0) :=
    w (grskTrapezoidLowerEquivSites (T:ℤ) 0 p)
  let L (u : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (p : GRSKTrapezoidLowerIndex (T:ℤ) 0) :=
    log (grskSymmetricScale p.val*u p)
  let G := grskTrapezoidLogSweep (T:ℤ) 0
  have mA : Measurable A := by
    apply Measurable.of_eval
    intro v
    unfold A halfWeights
    split_ifs
    · exact measurable_environment_bulkWeight _
    · exact measurable_environment_boundaryWeight _ _ _
    · exact measurable_const
  have mB : Measurable B := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mL : Measurable L := Measurable.of_eval fun p ↦ ((measurable_pi_apply p).const_mul _).log
  have mG : Measurable G := (measurePreserving_log_grskReflectedTrapezoid (T:ℤ) 0).measurable
  change (environmentLaw θ).map (G ∘ L ∘ B ∘ A) = _
  rw [← Measure.map_map mG (mL.comp (mB.comp mA)),← Measure.map_map mL (mB.comp mA),
    ← Measure.map_map mB mA,map_environment_to_wallTailTrapezoid hθ hα,
    map_wallTailTrapezoidLaw_to_lower hθ hα]
  exact map_grskTrapezoidLogSweep_density le_rfl (Int.natCast_nonneg T) hθ hα

/-- The array rewritten as line number versus spatial offset. -/
@[expose] noncomputable def halfSpaceGibbsLines (T : ℕ) (θ α : ℝ) (ω : Environment)
    (z : HalfSpaceZigzagIndex T) : ℝ := halfSpaceGibbsArray T θ α ω (halfSpaceZigzagEquiv T z)

theorem ae_halfSpaceGibbsLines_exp_top_eq_partition (T : ℕ) {θ α : ℝ} (hθ : 0 < θ)
    (hα : 0 < θ+α) : ∀ᵐ ω ∂environmentLaw θ, ∀ j : ℕ, ∀ hj : j ≤ T,
    2*exp (halfSpaceGibbsLines T θ α ω ⟨(2*j,0),by dsimp; omega⟩) =
      partition (halfWeights (bulkWeight ω) (boundaryWeight θ α ω)) (0,0) ((T:ℤ)+j,(T:ℤ)-j) := by
  filter_upwards [ae_bulkWeight_pos hθ] with ω hBulk j hj
  let bulk := bulkWeight ω
  let wall := boundaryWeight θ α ω
  let S := symmetricWeights bulk wall
  have hPos (p : Site) : 0 < S p := by
    unfold S symmetricWeights
    split_ifs
    · exact hBulk _
    · exact div_pos (boundaryWeight_pos hα _ _) two_pos
    · exact hBulk _
  let W : GRSKRectangle ((2*(T:ℤ)).toNat+1) ((2*(T:ℤ)).toNat+1) :=
    fun p ↦ ⟨S (p.2.val,p.1.val),hPos _⟩
  have hW : grskTranspose W = W := by
    funext p
    apply Subtype.ext
    change S (p.1.val,p.2.val) = S (p.2.val,p.1.val)
    exact symmetricWeights_swap bulk wall (p.2.val,p.1.val)
  have hA : halfSpaceGibbsArrayInput T θ α ω = logArray (grskRestrictTrapezoidLower W) := by
    funext p
    have hp : (p.val.val.2.val:ℤ) ≤ p.val.val.1.val := by exact_mod_cast p.val.property
    have hpE : ((p.val.val.2.val:ℤ) = p.val.val.1.val) ↔ p.val.val.1 = p.val.val.2 := by
      simp only [Int.ofNat_inj,Fin.ext_iff,eq_comm]
    let i : ℤ := p.val.val.1.val
    let j : ℤ := p.val.val.2.val
    change j ≤ i at hp
    change (j=i ↔ _) at hpE
    change log (grskSymmetricScale p.val*halfWeights bulk wall (max i j,min i j)) = log (S (j,i))
    rw [max_eq_left hp,min_eq_right hp,show S (j,i) = S (i,j) from symmetricWeights_swap bulk wall (i,j)]
    congr 1
    rcases lt_or_eq_of_le hp with hp' | hp'
    · have hn : p.val.val.1 ≠ p.val.val.2 := fun h ↦ hp'.ne (hpE.mpr h)
      simp [halfWeights,S,symmetricWeights,hp',grskSymmetricScale,hn]
    · have he := hpE.mp hp'
      rw [grskSymmetricScale]
      simp [halfWeights,S,he,hp']
      ring
  let z : HalfSpaceZigzagIndex T := ⟨(2*j,0),by dsimp; omega⟩
  let p := (halfSpaceZigzagEquiv T z).val.val
  let X := grskSweep (grskReflectedTrapezoidOrder (T:ℤ) 0) W
  have hShape : halfSpaceGibbsLines T θ α ω z = log (X p).val := by
    unfold halfSpaceGibbsLines halfSpaceGibbsArray
    rw [hA]
    have he := grskSweep_eqOn_of_orderIdeal (grskReflectedTrapezoid (T := (T:ℤ)) 0)
      (fun _ _ ↦ grskReflectedTrapezoid_downward) (grskReflectedTrapezoidOrder (T:ℤ) 0)
      (fun q hq ↦ (mem_grskReflectedTrapezoidOrder q).mp hq)
      (fun _ hq ↦ grskReflectLower_expArray_pad_log_eqOn hW hq) p (halfSpaceZigzagEquiv T z).property
    exact congrArg (fun a : PositiveWeight ↦ log a.val) he
  change 2*exp (halfSpaceGibbsLines T θ α ω z) = _
  rw [hShape,exp_log (X p).property]
  have hj' : (j:ℤ) ∈ Finset.Icc (0:ℤ) (T:ℤ) := Finset.mem_Icc.mpr ⟨by positivity,by exact_mod_cast hj⟩
  have hCorner : p.swap = grskReflectedTrapezoidCorner le_rfl hj' := by
    obtain ⟨h₁,h₂⟩ := halfSpaceZigzag_top_even T j hj
    change p.1.val = T+j at h₁
    change p.2.val = T-j at h₂
    apply Prod.ext <;> apply Fin.ext
    · change p.2.val = ((T:ℤ)-j).toNat
      omega
    · change p.1.val = ((T:ℤ)+j).toNat
      omega
  have hX : grskTranspose X = X := grskReflectedTrapezoidSweep_symmetric _ _ W hW
  have he : (X p).val = (X (p.swap)).val := congrArg Subtype.val (congrFun hX p).symm
  rw [he,hCorner,show ((X (grskReflectedTrapezoidCorner le_rfl hj')).val) =
      partition S (0,0) (robinWallTailSite (T:ℤ) j) from
      grskReflectedTrapezoidSweep_corner_eq_partition le_rfl hj' _ W (fun _ ↦ rfl)]
  exact (partition_half_eq_two_symmetric_of_diagonal bulk wall 0 (by
    change 0 ≤ ((T:ℤ)+j)-((T:ℤ)-j)
    omega)).1.symm

end HalfSpaceKPZ.Polymer
