module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidType
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidVolume
public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleTransform
public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # The log-gamma output density of the reflected Barraquand–Wang trapezoid -/

noncomputable section

public section

open MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem sum_lower_ideal {n : ℕ} (D : Finset (Fin n × Fin n)) (F : GRSKLowerIndex n → ℝ) :
    (∑ p : {p : GRSKLowerIndex n // p.val ∈ D}, F p.val) =
      ∑ p : GRSKLowerIndex n, if p.val ∈ D then F p else 0 := by
  classical
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem sum_lower_ideal_scale {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ p, p.swap ∈ D ↔ p ∈ D) (f : Fin n × Fin n → ℝ) (hf : ∀ p, f p.swap = f p) :
    (∑ p : {p : GRSKLowerIndex n // p.val ∈ D}, grskSymmetricScale p.val * f p.val.val) =
      (∑ p ∈ D, f p)/2 := by
  classical
  let g (p : Fin n × Fin n) := if p ∈ D then f p else 0
  have hg p : g p.swap = g p := by simp [g,hD,hf]
  have he : (∑ p : GRSKLowerIndex n, if p.val ∈ D then grskSymmetricScale p * f p.val else 0) =
      ∑ p : GRSKLowerIndex n, grskSymmetricScale p * g p.val := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.val ∈ D <;> simp [g,h]
  rw [sum_lower_ideal D (fun p => grskSymmetricScale p * f p.val),he,sum_grskSymmetricScale_mul g hg]
  have hset : Finset.univ.filter (fun p => p ∈ D) = D := by ext p; simp
  simp only [g,← Finset.sum_filter,hset]

private theorem sum_lower_ideal_shape {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ p, p.swap ∈ D ↔ p ∈ D) (θ α : ℝ) (f : Fin n × Fin n → ℝ)
    (hf : ∀ p, f p.swap = f p) :
    (∑ p : {p : GRSKLowerIndex n // p.val ∈ D}, grskSymmetricShape θ α p.val * f p.val.val) =
      θ * (∑ p ∈ D, f p) + α * ∑ i : Fin n, if (i,i) ∈ D then f (i,i) else 0 := by
  classical
  let g (p : Fin n × Fin n) := if p ∈ D then f p else 0
  have hg p : g p.swap = g p := by simp [g,hD,hf]
  have he (p : GRSKLowerIndex n) :
      (if p.val ∈ D then grskSymmetricShape θ α p * f p.val else 0) =
        θ*(if p.val.1 = p.val.2 then g p.val else 2*g p.val) +
          α*(if p.val.1 = p.val.2 then g p.val else 0) := by
    unfold grskSymmetricShape g
    split_ifs <;> ring
  rw [sum_lower_ideal D (fun p => grskSymmetricShape θ α p * f p.val)]
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,sum_symmetric_lower g hg,sum_lower_diagonal]
  have hset : Finset.univ.filter (fun p => p ∈ D) = D := by ext p; simp
  simp only [g,← Finset.sum_filter,hset]

private theorem diagonal_sum_ideal {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (f : Fin ((2*T).toNat+1) → ℝ) :
    let i := grskReflectedTrapezoidLastDiagonal hm hT
    (∑ p, if (p,p) ∈ grskReflectedTrapezoid m then f p else 0) =
      ∑ r : Fin (i.val+1), f (Fin.castLE i.isLt r) := by
  classical
  intro i
  have hi : (i.val:ℤ) = T-m := Int.toNat_of_nonneg (sub_nonneg.mpr hT)
  have hmem p : (p,p) ∈ grskReflectedTrapezoid m ↔ p ≤ i := by
    simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and,or_self]
    change ((p.val:ℤ)+p.val ≤ 2*T ∧ (p.val:ℤ) ≤ T-m) ↔ p.val ≤ i.val
    omega
  simp_rw [hmem,← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter]
  rw [Finset.subtype_univ]
  let e : {p : Fin ((2*T).toNat+1) // p ≤ i} ≃ Fin (i.val+1) :=
    { toFun := fun p => ⟨p.val.val,Nat.lt_succ_of_le p.property⟩
      invFun := fun r => ⟨Fin.castLE i.isLt r,Nat.le_of_lt_succ r.isLt⟩
      left_inv := fun p => Subtype.ext (Fin.ext rfl)
      right_inv := fun r => Fin.ext rfl }
  apply Fintype.sum_equiv e
  intro p
  rfl

/-- The output density of the reciprocal-gamma reflected trapezoid, evaluated at positive
symmetric array coordinates. -/
@[expose] def grskTrapezoidOutputDensity {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T) (θ α : ℝ)
    (X : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) : ℝ≥0∞ :=
  let i := grskReflectedTrapezoidLastDiagonal hm hT
  ENNReal.ofReal ((∏ p : GRSKTrapezoidLowerIndex T m,
      grskSymmetricScale p.val ^ grskSymmetricShape θ α p.val / Real.Gamma (grskSymmetricShape θ α p.val)) *
    Real.exp (-grskEnergyOn (grskReflectedTrapezoid m) X/2 - θ*grskTrapezoidLogType T m X -
      α*(grskAlternatingLog X i - 2*(((i.val+1)/2:ℕ):ℝ)*Real.log 2)))

private theorem grskTrapezoid_input_density_eq {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α)
    (W : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) (hW : grskTranspose W = W) :
    (∏ p : GRSKTrapezoidLowerIndex T m, logInverseGammaDensity
        (grskSymmetricShape θ α p.val) (grskSymmetricScale p.val) (logArray (grskRestrictTrapezoidLower W) p)) =
      grskTrapezoidOutputDensity hm hT θ α (grskSweep (grskReflectedTrapezoidOrder T m) W) := by
  let D := @grskReflectedTrapezoid T m
  let L (p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) := Real.log (W p).val
  let V (p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) := (W p).val⁻¹
  let X := grskSweep (grskReflectedTrapezoidOrder T m) W
  have hco p : W p.swap = W p := congrFun hW p
  have hL p : L p.swap = L p := congrArg (fun a : PositiveWeight => Real.log a.val) (hco p)
  have hV p : V p.swap = V p := congrArg (fun a : PositiveWeight => a.val⁻¹) (hco p)
  have hlog (p : GRSKTrapezoidLowerIndex T m) : logArray (grskRestrictTrapezoidLower W) p = L p.val.val := rfl
  have hinv (p : GRSKTrapezoidLowerIndex T m) : Real.exp (-L p.val.val) = V p.val.val := by
    simp only [L,V,Real.exp_neg,Real.exp_log (W _).property]
  rw [logInverseGammaDensity_prod (I := GRSKTrapezoidLowerIndex T m)
    (fun p => grskSymmetricShape θ α p.val) (fun p => grskSymmetricScale p.val) _
    (fun p => grskSymmetricShape_pos hθ hα p.val) (fun p => grskSymmetricScale_pos p.val)]
  unfold grskTrapezoidOutputDensity
  congr 2
  congr 1
  simp_rw [hlog, hinv, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sum_lower_ideal_shape D mem_grskReflectedTrapezoid_swap θ α L hL,
    sum_lower_ideal_scale D mem_grskReflectedTrapezoid_swap V hV,
    diagonal_sum_ideal hm hT (fun i => L (i,i))]
  have hE : grskEnergyOn D X = ∑ p ∈ D, V p := by
    simpa only [one_div] using grskEnergyOn_reflectedTrapezoidSweep T m W
  have hT' : grskTrapezoidLogType T m X = ∑ p ∈ D, L p := grskTrapezoidLogType_reflectedSweep hm hT W
  rw [← hE,← hT', grskAlternatingLog_reflectedTrapezoidSweep hm hT W hW]
  unfold L
  ring

private theorem grskTrapezoidOutputDensity_congr {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (θ α : ℝ) {X Y : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)}
    (h : ∀ p ∈ grskReflectedTrapezoid m, X p = Y p) :
    grskTrapezoidOutputDensity hm hT θ α X = grskTrapezoidOutputDensity hm hT θ α Y := by
  let i := grskReflectedTrapezoidLastDiagonal hm hT
  have hi : (i.val:ℤ) = T-m := Int.toNat_of_nonneg (sub_nonneg.mpr hT)
  have hdiag : (i,i) ∈ grskReflectedTrapezoid m := by
    simp [grskReflectedTrapezoid,hi]
    omega
  have hE : grskEnergyOn (grskReflectedTrapezoid m) X = grskEnergyOn (grskReflectedTrapezoid m) Y := by
    unfold grskEnergyOn
    apply Finset.sum_congr rfl
    intro p hp
    have hN := h (previousIndex p.1,p.2) (grskReflectedTrapezoid_downward hp ⟨Nat.sub_le ..,le_rfl⟩)
    have hW := h (p.1,previousIndex p.2) (grskReflectedTrapezoid_downward hp ⟨le_rfl,Nat.sub_le ..⟩)
    simp [grskIncoming,hN,hW,h p hp]
  have hprod (p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) (hp : p ∈ grskReflectedTrapezoid m) (k : ℕ) :
      grskDiagonalProduct X p.1 p.2 k = grskDiagonalProduct Y p.1 p.2 k := by
    unfold grskDiagonalProduct
    apply Finset.prod_congr rfl
    intro r _
    rw [h _ (grskReflectedTrapezoid_downward hp ⟨Nat.sub_le ..,Nat.sub_le ..⟩)]
  have hType : grskTrapezoidLogType T m X = grskTrapezoidLogType T m Y := by
    unfold grskTrapezoidLogType
    apply Finset.sum_congr rfl
    intro r _
    let j := grskTrapezoidRowFrontier T m r
    have hp : (r,j) ∈ grskReflectedTrapezoid m :=
      (mem_grskReflectedTrapezoid_iff_le_frontier hm hT r j).mpr le_rfl
    have hprev := grskReflectedTrapezoid_downward hp (show (previousIndex r,j) ≤ (r,j) from ⟨Nat.sub_le ..,le_rfl⟩)
    unfold grskTrapezoidRowType
    dsimp only
    rw [hprod (r,j) hp,hprod (previousIndex r,j) hprev]
  have hA : grskAlternatingLog X i = grskAlternatingLog Y i := by
    unfold grskAlternatingLog
    apply Finset.sum_congr rfl
    intro r _
    rw [h _ (grskReflectedTrapezoid_downward hdiag ⟨Nat.sub_le ..,Nat.sub_le ..⟩)]
  unfold grskTrapezoidOutputDensity
  rw [hE,hType]
  change ENNReal.ofReal (_ * Real.exp (_ - α*(grskAlternatingLog X i - _))) = _
  rw [hA]

private theorem measurable_grskTrapezoidOutputDensity_expArray {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (θ α : ℝ) :
    Measurable (fun x : (Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) → ℝ =>
      grskTrapezoidOutputDensity hm hT θ α (expArray x)) := by
  let n := (2*T).toNat+1
  let i := grskReflectedTrapezoidLastDiagonal hm hT
  have hE : Measurable (fun x : (Fin n × Fin n) → ℝ => grskEnergyOn (grskReflectedTrapezoid m) (expArray x)) := by
    unfold grskEnergyOn
    apply Finset.measurable_sum
    intro p _
    unfold grskIncoming
    split_ifs <;> simp only [expArray] <;> fun_prop
  have hp (r c : Fin n) (k : ℕ) :
      Measurable (fun x : (Fin n × Fin n) → ℝ => grskDiagonalProduct (expArray x) r c k) := by
    unfold grskDiagonalProduct
    exact Finset.measurable_prod _ fun _ _ => Real.measurable_exp.comp (measurable_pi_apply _)
  have hType : Measurable (fun x : (Fin n × Fin n) → ℝ => grskTrapezoidLogType T m (expArray x)) := by
    unfold grskTrapezoidLogType
    apply Finset.measurable_sum
    intro r _
    let j := grskTrapezoidRowFrontier T m r
    apply Measurable.log
    unfold grskTrapezoidRowType
    dsimp only
    split_ifs
    · exact (hp r j _).div_const 1
    · exact (hp r j _).div (hp (previousIndex r) j _)
  have hA := measurable_grskAlternatingLog_expArray n i
  unfold grskTrapezoidOutputDensity
  exact (measurable_const.mul (((hE.neg.div_const 2).sub (hType.const_mul θ)).sub
    ((hA.sub_const (2*(((i.val+1)/2:ℕ):ℝ)*Real.log 2)).const_mul α)).exp).ennreal_ofReal

/-- The density with respect to Lebesgue measure on the ideal's independent log coordinates. -/
@[expose] def grskTrapezoidLogOutputDensity {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T) (θ α : ℝ)
    (x : GRSKTrapezoidLowerIndex T m → ℝ) : ℝ≥0∞ :=
  grskTrapezoidOutputDensity hm hT θ α
    (grskReflectLower (expArray (grskTrapezoidPadLogCoordinates T m x)))

theorem measurable_grskTrapezoidLogOutputDensity {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (θ α : ℝ) : Measurable (grskTrapezoidLogOutputDensity hm hT θ α) := by
  let n := (2*T).toNat+1
  let b (x : GRSKTrapezoidLowerIndex T m → ℝ) (p : Fin n × Fin n) :=
    grskTrapezoidPadLogCoordinates T m x (grskLowerRepresentative p)
  have hb : Measurable b := Measurable.of_eval fun p => by
    unfold b grskTrapezoidPadLogCoordinates
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  exact (measurable_grskTrapezoidOutputDensity_expArray hm hT θ α).comp hb

/-- The input product log-gamma law pushes forward to the explicit ideal output density. -/
theorem map_grskTrapezoidLogSweep_density {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) :
    (logGammaArrayLaw (fun p : GRSKTrapezoidLowerIndex T m => grskSymmetricShape θ α p.val)
      (fun p => grskSymmetricScale p.val)).map (grskTrapezoidLogSweep T m) =
        volume.withDensity (grskTrapezoidLogOutputDensity hm hT θ α) := by
  unfold logGammaArrayLaw
  rw [map_log_scale_inverseGammaPi (I := GRSKTrapezoidLowerIndex T m)
    (fun p => grskSymmetricShape θ α p.val) (fun p => grskSymmetricScale p.val)
    (fun p => grskSymmetricShape_pos hθ hα p.val)
    (fun p => grskSymmetricScale_pos p.val)]
  let F := grskTrapezoidLogOutputDensity hm hT θ α
  have he : (fun x : GRSKTrapezoidLowerIndex T m → ℝ =>
      ∏ p : GRSKTrapezoidLowerIndex T m, logInverseGammaDensity
        (grskSymmetricShape θ α p.val) (grskSymmetricScale p.val) (x p)) =
      F ∘ grskTrapezoidLogSweep T m := by
    funext x
    let W := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates T m x))
    let X := grskSweep (grskReflectedTrapezoidOrder T m) W
    have hW : grskTranspose W = W := grskTranspose_reflectLower _
    have hX : grskTranspose X = X := grskReflectedTrapezoidSweep_symmetric T m W hW
    have hx (p : GRSKTrapezoidLowerIndex T m) : logArray (grskRestrictTrapezoidLower W) p = x p := by
      have hrep : grskLowerRepresentative p.val.val = p.val := dite_eq_left p.val.property
      simp only [W,logArray,grskRestrictTrapezoidLower,grskReflectLower,hrep,expArray,Real.log_exp,
        grskTrapezoidPadLogCoordinates,dite_eq_left p.property]
    have hcomp := grskTrapezoid_input_density_eq hm hT hθ hα W hW
    simp_rw [hx] at hcomp
    change _ = grskTrapezoidOutputDensity hm hT θ α
      (grskReflectLower (expArray (grskTrapezoidPadLogCoordinates T m (logArray (grskRestrictTrapezoidLower X)))))
    rw [hcomp]
    exact grskTrapezoidOutputDensity_congr hm hT θ α (fun p hp =>
      (grskReflectLower_expArray_pad_log_eqOn hX hp).symm)
  rw [he]
  exact map_withDensity_of_comp (measurePreserving_log_grskReflectedTrapezoid T m) F
    (measurable_grskTrapezoidLogOutputDensity hm hT θ α)

/-- The original half-space sites and the independent symmetric input indices are equivalent. -/
@[expose] def grskTrapezoidLowerEquivSites (T m : ℤ) :
    GRSKTrapezoidLowerIndex T m ≃ wallTailTrapezoid T m where
  toFun p := ⟨grskTrapezoidLowerSite p.val.val, (mem_grskReflectedTrapezoid_iff_lowerSite p.val.val).mp p.property⟩
  invFun v := by
    have hv := (mem_wallTailTrapezoid T m v.val).mp v.property
    let r : Fin ((2*T).toNat+1) := ⟨v.val.1.toNat,by omega⟩
    let c : Fin ((2*T).toNat+1) := ⟨v.val.2.toNat,by omega⟩
    have hle : c ≤ r := by change v.val.2.toNat ≤ v.val.1.toNat; omega
    refine ⟨⟨(r,c),hle⟩, (mem_grskReflectedTrapezoid_iff_lowerSite (r,c)).mpr ?_⟩
    have he : grskTrapezoidLowerSite (r,c) = v.val := by
      simp only [grskTrapezoidLowerSite,r,c,
        Int.toNat_of_nonneg (show 0 ≤ v.val.1 by omega),Int.toNat_of_nonneg hv.1,
        max_eq_left hv.2.2.1,min_eq_right hv.2.2.1]
    rw [he]
    exact v.property
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · have h : (p.val.val.2.val:ℤ) ≤ p.val.val.1.val := by exact_mod_cast p.val.property
      simp [grskTrapezoidLowerSite,max_eq_left h]
    · have h : (p.val.val.2.val:ℤ) ≤ p.val.val.1.val := by exact_mod_cast p.val.property
      simp [grskTrapezoidLowerSite,min_eq_right h]
  right_inv v := by
    apply Subtype.ext
    have hv := (mem_wallTailTrapezoid T m v.val).mp v.property
    have h₁ : 0 ≤ v.val.1 := by omega
    have h₂ : v.val.2 ≤ v.val.1 := hv.2.2.1
    change (max ((v.val.1.toNat:ℕ):ℤ) ((v.val.2.toNat:ℕ):ℤ),
      min ((v.val.1.toNat:ℕ):ℤ) ((v.val.2.toNat:ℕ):ℤ)) = v.val
    rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg hv.1, max_eq_left h₂, min_eq_right h₂]

private theorem grskTrapezoidLowerEquivSites_diagonal {T m : ℤ} (p : GRSKTrapezoidLowerIndex T m) :
    (grskTrapezoidLowerEquivSites T m p).val.1 = (grskTrapezoidLowerEquivSites T m p).val.2 ↔
      p.val.val.1 = p.val.val.2 := by
  have h : (p.val.val.2.val:ℤ) ≤ p.val.val.1.val := by exact_mod_cast p.val.property
  change (grskTrapezoidLowerSite p.val.val).1 = (grskTrapezoidLowerSite p.val.val).2 ↔
    p.val.val.1 = p.val.val.2
  simp only [grskTrapezoidLowerSite,max_eq_left h,min_eq_right h, Int.ofNat_inj,Fin.ext_iff]

theorem map_wallTailTrapezoidLaw_to_lower {T m : ℤ} {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) :
    (wallTailTrapezoidLaw T m θ (θ+α)).map (fun w p => w (grskTrapezoidLowerEquivSites T m p)) =
      Measure.pi (fun p : GRSKTrapezoidLowerIndex T m => inverseGammaMeasure (grskSymmetricShape θ α p.val)) := by
  let shape (v : wallTailTrapezoid T m) := if v.val.1 = v.val.2 then θ+α else 2*θ
  let _ (v : wallTailTrapezoid T m) : IsProbabilityMeasure (inverseGammaMeasure (shape v)) :=
    isProbabilityMeasure_inverseGammaMeasure (by unfold shape; split_ifs <;> positivity)
  change (Measure.pi fun v => inverseGammaMeasure (shape v)).map _ = _
  rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj
    (grskTrapezoidLowerEquivSites T m).injective, Measure.infinitePi_eq_pi]
  congr 1
  funext p
  simp only [shape,grskTrapezoidLowerEquivSites_diagonal,grskSymmetricShape]

/-- The independent index of a terminal corner. -/
@[expose] def grskTrapezoidTerminalIndex {T m k : ℤ} (hm : 0 ≤ m) (hk : k ∈ Finset.Icc m T) :
    GRSKTrapezoidLowerIndex T m :=
  ⟨grskLowerRepresentative (grskReflectedTrapezoidCorner hm hk), by
    have hp := grskReflectedTrapezoidCorner_mem hm hk
    unfold grskLowerRepresentative
    split_ifs
    · exact hp
    · exact (mem_grskReflectedTrapezoid_swap _).mpr hp⟩

/-- Twice the sum of the terminal corner weights in independent logarithmic output coordinates. -/
@[expose] def grskTrapezoidCornerSum {T m : ℤ} (hm : 0 ≤ m) (y : GRSKTrapezoidLowerIndex T m → ℝ) : ℝ :=
  2 * ∑ k ∈ (Finset.Icc m T).attach, Real.exp (y (grskTrapezoidTerminalIndex hm k.property))

private theorem measurable_grskTrapezoidCornerSum {T m : ℤ} (hm : 0 ≤ m) :
    Measurable (grskTrapezoidCornerSum (T := T) hm) :=
  (Finset.measurable_sum _ (fun _ _ => (measurable_pi_apply _).exp)).const_mul 2

private theorem ae_wallTailTrapezoidLaw_pos (T m : ℤ) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) :
    ∀ᵐ w ∂wallTailTrapezoidLaw T m θ (θ+α), ∀ v, 0 < w v := by
  let shape (v : wallTailTrapezoid T m) := if v.val.1 = v.val.2 then θ+α else 2*θ
  let _ (v : wallTailTrapezoid T m) : IsProbabilityMeasure (inverseGammaMeasure (shape v)) :=
    isProbabilityMeasure_inverseGammaMeasure (by unfold shape; split_ifs <;> positivity)
  rw [ae_all_iff]
  intro v
  exact (measurePreserving_eval (fun u => inverseGammaMeasure (shape u)) v).quasiMeasurePreserving.ae
    (inverseGammaMeasure_ae_pos (shape v))

/-- The finite trapezoid Laplace transform in the independent log-gamma gRSK output coordinates. -/
theorem wallTailTrapezoidLaplace_eq_grsk_integral {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (u : ℝ) :
    (∫ w, Real.exp (-(u*wallTailTrapezoidObservable T m w)) ∂wallTailTrapezoidLaw T m θ (θ+α)) =
      ∫ y, Real.exp (-(u*grskTrapezoidCornerSum (T := T) hm y)) ∂
        volume.withDensity (grskTrapezoidLogOutputDensity hm hT θ α) := by
  let e := grskTrapezoidLowerEquivSites T m
  let B (w : wallTailTrapezoid T m → ℝ) (p : GRSKTrapezoidLowerIndex T m) := w (e p)
  let L (z : GRSKTrapezoidLowerIndex T m → ℝ) (p : GRSKTrapezoidLowerIndex T m) :=
    Real.log (grskSymmetricScale p.val * z p)
  let A := L ∘ B
  let G := grskTrapezoidLogSweep T m
  let test (y : GRSKTrapezoidLowerIndex T m → ℝ) := Real.exp (-(u*grskTrapezoidCornerSum (T := T) hm y))
  have mB : Measurable B := Measurable.of_eval fun p => measurable_pi_apply (e p)
  have mL : Measurable L := Measurable.of_eval fun p => ((measurable_pi_apply p).const_mul _).log
  have mG : Measurable G := (measurePreserving_log_grskReflectedTrapezoid T m).measurable
  have mt : Measurable test := ((measurable_grskTrapezoidCornerSum hm).const_mul u).neg.exp
  have hlaw : (wallTailTrapezoidLaw T m θ (θ+α)).map (G ∘ A) =
      volume.withDensity (grskTrapezoidLogOutputDensity hm hT θ α) := by
    unfold A
    rw [← Measure.map_map mG (mL.comp mB), ← Measure.map_map mL mB]
    have hB := map_wallTailTrapezoidLaw_to_lower (T := T) (m := m) hθ hα
    change (wallTailTrapezoidLaw T m θ (θ+α)).map B = _ at hB
    rw [hB]
    exact map_grskTrapezoidLogSweep_density hm hT hθ hα
  change _ = ∫ y, test y ∂_
  rw [← hlaw, integral_map (mG.comp (mL.comp mB)).aemeasurable mt.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_wallTailTrapezoidLaw_pos T m hθ hα] with w hw
  let W := grskReflectedTrapezoidInput w hw
  let X := grskSweep (grskReflectedTrapezoidOrder T m) W
  have hW := grskReflectedTrapezoidInput_symmetric w hw
  have hX : grskTranspose X = X := grskReflectedTrapezoidSweep_symmetric T m W hW
  have hA : A w = logArray (grskRestrictTrapezoidLower W) := by
    funext p
    change Real.log (grskSymmetricScale p.val * w (e p)) = Real.log (W p.val.val).val
    congr 1
    have hp := grskReflectedTrapezoidInput_apply w hw p.property
    change (W p.val.val).val = if p.val.val.1 = p.val.val.2 then w (e p)/2 else w (e p) at hp
    rw [hp,grskSymmetricScale]
    split_ifs <;> ring
  have hG : G (A w) = logArray (grskRestrictTrapezoidLower X) := by
    rw [hA]
    funext p
    have heq := grskSweep_eqOn_of_orderIdeal (@grskReflectedTrapezoid T m)
      (fun _ _ => grskReflectedTrapezoid_downward) (grskReflectedTrapezoidOrder T m)
      (fun q hq => (mem_grskReflectedTrapezoidOrder q).mp hq)
      (fun _ hq => grskReflectLower_expArray_pad_log_eqOn hW hq) p.val.val p.property
    exact congrArg (fun a : PositiveWeight => Real.log a.val) heq
  change Real.exp (-(u*wallTailTrapezoidObservable T m w)) = test (G (A w))
  rw [hG]
  unfold test grskTrapezoidCornerSum
  rw [wallTailTrapezoidObservable_eq_twice_grskReflectedTrapezoid_corners hm w hw]
  congr 3
  apply congrArg (fun a : ℝ => 2*a)
  apply Finset.sum_congr rfl
  intro p _
  simp only [logArray,Real.exp_log (X _).property,grskRestrictTrapezoidLower,grskTrapezoidTerminalIndex]
  change (X (grskReflectedTrapezoidCorner hm p.property)).val =
    (X (grskLowerRepresentative (grskReflectedTrapezoidCorner hm p.property)).val).val
  unfold grskLowerRepresentative
  split_ifs
  · rfl
  · exact congrArg Subtype.val (congrFun hX _).symm

/-- At the aligned cutoff the raw finite distributional identity is equivalent to the
comparison of the two explicit weighted gRSK integrals. -/
theorem raw_map_eq_iff_grsk_array_laplace {N : ℕ} {α t x : ℝ} (ha : 1 ≤ latticeTheta N+α)
    (hm : 0 ≤ ⌊x*Real.sqrt (N:ℝ)/2⌋) (hT : ⌊x*Real.sqrt (N:ℝ)/2⌋ ≤ ⌊t*(N:ℝ)/2⌋) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) ↔
    let T := ⌊t*(N:ℝ)/2⌋
    let m := ⌊x*Real.sqrt (N:ℝ)/2⌋
    let θ := latticeTheta N
    let r := (T+m).toNat
    let c := (T-m).toNat
    ∀ n : ℕ,
      (∫ y, Real.exp (-((n:ℝ)*grskTrapezoidCornerSum hm y))
        ∂volume.withDensity (grskTrapezoidLogOutputDensity hm hT θ α)) =
      ∫ y : (Fin (r+1) × Fin (c+1)) → ℝ, Real.exp (-((n:ℝ)*Real.exp (y (Fin.last r,Fin.last c)))) ∂
        (volume.withDensity (fun y => grskRectangularSpectralDensity
          (wallTailRectangleRowParameter r θ (θ+α)) (fun _ => θ) (expArray y))) := by
  let T := ⌊t*(N:ℝ)/2⌋
  let m := ⌊x*Real.sqrt (N:ℝ)/2⌋
  let θ := latticeTheta N
  have hθ : 0 < θ := by unfold θ latticeTheta; positivity
  have hα : 0 < θ+α := zero_lt_one.trans_le ha
  rw [raw_map_eq_iff_finite_array_laplace ha t x]
  refine forall_congr' fun n => ?_
  have ht := wallTailTrapezoidLaplace_eq_grsk_integral hm hT hθ hα (n:ℝ)
  have hr := wallTailRectangleLaplace_eq_grsk_integral (sub_nonneg.mpr hT)
    (show 0 ≤ T+m by omega) hθ hα (n:ℝ)
  simp only [neg_mul] at ht hr ⊢
  rw [ht,hr]

end HalfSpaceKPZ.Polymer
