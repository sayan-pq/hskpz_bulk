module

public import HalfSpaceKPZ.Polymer.StationaryGammaAlgebra

/-! # Product invariance for the alternating half-space ratio slices -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- False indexes a horizontal ratio and true a vertical ratio. -/
abbrev StationaryGammaEdge := Bool × ℕ

/-- A slice uses the previous edge ratios, the fresh bulk ratios, and one
fresh diagonal ratio. The diagonal input is discarded on an odd slice. -/
abbrev StationaryGammaSliceSource := StationaryGammaEdge ⊕ (ℕ ⊕ Unit)

/-- The two edge families are independent and have the horizontal and
vertical gamma shapes. -/
@[expose] noncomputable def stationaryGammaEdgeLaw (a b : ℝ) (p : StationaryGammaEdge) : Measure ℝ :=
  if p.1 then gammaMeasure b 1 else gammaMeasure a 1

/-- The complete independent input law for one time update. -/
@[expose] noncomputable def stationaryGammaSliceSourceLaw (a b : ℝ) :
    StationaryGammaSliceSource → Measure ℝ
  | .inl p => stationaryGammaEdgeLaw a b p
  | .inr (.inl _) => gammaMeasure (a + b) 1
  | .inr (.inr _) => gammaMeasure b 1

private theorem isProbabilityMeasure_stationaryGammaSliceSourceLaw {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (p : StationaryGammaSliceSource) :
    IsProbabilityMeasure (stationaryGammaSliceSourceLaw a b p) := by
  rcases p with ⟨flag, n⟩ | n | n
  · cases flag
    · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
  · exact isProbabilityMeasure_gammaMeasure (add_pos ha hb) zero_lt_one
  · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one

/-- The block labelled by none is a wall update. -/
abbrev stationaryGammaSliceWall (i : Option ℕ) : Bool := i.isNone

/-- Route the previous horizontal and vertical ratios and the fresh weight
to each site. When the old time is odd, its first horizontal ratio is unused. -/
@[expose] def stationaryGammaSliceInputIndex (odd : Bool) :
    (Σ i : Option ℕ, StationaryGammaInArm (stationaryGammaSliceWall i)) →
      StationaryGammaSliceSource
  | ⟨none, _⟩ => .inr (.inr ())
  | ⟨some n, j⟩ =>
    if j.val = 0 then .inl (false, n + if odd then 1 else 0)
    else if j.val = 1 then .inl (true, n)
    else .inr (.inl n)

theorem stationaryGammaSliceInputIndex_injective (odd : Bool) :
    Function.Injective (stationaryGammaSliceInputIndex odd) := by
  rintro ⟨m, i⟩ ⟨n, j⟩ h
  cases m with
  | none =>
    cases n with
    | none =>
      have : i = j := Fin.ext (by
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        omega)
      subst j
      rfl
    | some n =>
      fin_cases j <;> simp [stationaryGammaSliceInputIndex] at h
  | some m =>
    cases n with
    | none =>
      fin_cases i <;> simp [stationaryGammaSliceInputIndex] at h
    | some n =>
      fin_cases i <;> fin_cases j <;>
        simp [stationaryGammaSliceInputIndex] at h <;> subst n <;> rfl

private theorem stationaryGammaSliceInputIndex_law (a b : ℝ) (odd : Bool)
    (p : Σ i : Option ℕ, StationaryGammaInArm (stationaryGammaSliceWall i)) :
    stationaryGammaSliceSourceLaw a b (stationaryGammaSliceInputIndex odd p) =
      stationaryGammaInArmLaw a b (stationaryGammaSliceWall p.1) p.2 := by
  rcases p with ⟨p, j⟩
  cases p
  · rfl
  · fin_cases j <;> rfl

/-- Read the next edge families from the outgoing ratios. When the old time
was odd, index zero of the new vertical family is the wall ratio. -/
@[expose] def stationaryGammaSliceOutputIndex (odd : Bool) :
    StationaryGammaEdge → Σ i : Option ℕ, StationaryGammaArm (stationaryGammaSliceWall i)
  | (false, n) => ⟨some n, 0⟩
  | (true, n) =>
    if odd then
      match n with
      | 0 => ⟨none, 0⟩
      | k + 1 => ⟨some k, 1⟩
    else ⟨some n, 1⟩

theorem stationaryGammaSliceOutputIndex_injective (odd : Bool) :
    Function.Injective (stationaryGammaSliceOutputIndex odd) := by
  rintro ⟨p, m⟩ ⟨q, n⟩ h
  cases odd <;> cases p <;> cases q <;> cases m <;> cases n <;>
    simp_all [stationaryGammaSliceOutputIndex]

private theorem stationaryGammaSliceOutputIndex_law (a b : ℝ) (odd : Bool) (p : StationaryGammaEdge) :
    stationaryGammaArmLaw a b (stationaryGammaSliceWall (stationaryGammaSliceOutputIndex odd p).1)
        (stationaryGammaSliceOutputIndex odd p).2 =
      stationaryGammaEdgeLaw a b p := by
  rcases p with ⟨flag, n⟩
  cases odd <;> cases flag <;> cases n <;> rfl

/-- The reciprocal ratio update on one complete half-space time slice.
The parity flag is true when the old slice has odd time. -/
@[expose] noncomputable def stationaryGammaSliceStep (odd : Bool) (x : StationaryGammaSliceSource → ℝ)
    (p : StationaryGammaEdge) : ℝ :=
  let q := stationaryGammaSliceOutputIndex odd p
  let wall := stationaryGammaSliceWall q.1
  let inputs := stationaryGammaInputEquiv wall (fun j ↦ x (stationaryGammaSliceInputIndex odd ⟨q.1,j⟩))
  stationaryGammaOutputEquiv wall (stationaryGammaBlockUpdate wall inputs) q.2

/-- The independent stationary edge law is invariant under either parity of
the half-space ratio update, including the fresh diagonal. -/
theorem map_stationaryGammaSliceStep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (odd : Bool) :
    (Measure.infinitePi (stationaryGammaSliceSourceLaw a b)).map (stationaryGammaSliceStep odd) =
      Measure.infinitePi (stationaryGammaEdgeLaw a b) := by
  let inputLaw := stationaryGammaSliceSourceLaw a b
  let wall := stationaryGammaSliceWall
  let routeIn := stationaryGammaSliceInputIndex odd
  let routeOut := stationaryGammaSliceOutputIndex odd
  let f (x : StationaryGammaSliceSource → ℝ) (p : Σ i, StationaryGammaInArm (wall i)) := x (routeIn p)
  let g (x : (Σ i, StationaryGammaInArm (wall i)) → ℝ) (i : Option ℕ) :=
    stationaryGammaInputEquiv (wall i) (fun j ↦ x ⟨i,j⟩)
  let h (x : (i : Option ℕ) → StationaryGammaInput (wall i)) (p : Σ i, StationaryGammaArm (wall i)) :=
    stationaryGammaOutputEquiv (wall p.1) (stationaryGammaBlockUpdate (wall p.1) (x p.1)) p.2
  let t (x : (Σ i, StationaryGammaArm (wall i)) → ℝ) (p : StationaryGammaEdge) := x (routeOut p)
  let instInput (p : StationaryGammaSliceSource) : IsProbabilityMeasure (inputLaw p) :=
    isProbabilityMeasure_stationaryGammaSliceSourceLaw ha hb p
  let instArm (p : Σ i, StationaryGammaArm (wall i)) :
      IsProbabilityMeasure (stationaryGammaArmLaw a b (wall p.1) p.2) :=
    isProbabilityMeasure_stationaryGammaArmLaw ha hb (wall p.1) p.2
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun i ↦
    (stationaryGammaInputEquiv (wall i)).measurable.comp
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hh : Measurable h := Measurable.of_eval fun p ↦
    (measurable_pi_apply p.2).comp ((stationaryGammaOutputEquiv (wall p.1)).measurable.comp
      ((measurable_stationaryGammaBlockUpdate (wall p.1)).comp (measurable_pi_apply p.1)))
  have ht : Measurable t := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hrouteIn : (Measure.infinitePi inputLaw).map f =
      Measure.infinitePi (fun p : Σ i, StationaryGammaInArm (wall i) ↦
        stationaryGammaInArmLaw a b (wall p.1) p.2) := by
    rw [show (Measure.infinitePi inputLaw).map f = Measure.infinitePi (fun p ↦ inputLaw (routeIn p)) from
      Measure.map_infinitePi_infinitePi_of_inj (stationaryGammaSliceInputIndex_injective odd)]
    simp_rw [show ∀ p, inputLaw (routeIn p) = stationaryGammaInArmLaw a b (wall p.1) p.2 from
      stationaryGammaSliceInputIndex_law a b odd]
    rfl
  change (Measure.infinitePi inputLaw).map (t ∘ h ∘ g ∘ f) = _
  rw [← Measure.map_map ht (hh.comp (hg.comp hf)), ← Measure.map_map hh (hg.comp hf),
    ← Measure.map_map hg hf, hrouteIn, map_stationaryGammaPackInputs ha hb wall,
    map_stationaryGammaBlocks_arms ha hb wall]
  rw [show (Measure.infinitePi fun p : Σ i, StationaryGammaArm (wall i) ↦
      stationaryGammaArmLaw a b (wall p.1) p.2).map t =
        Measure.infinitePi (fun p ↦ stationaryGammaArmLaw a b (wall (routeOut p).1) (routeOut p).2) from
    Measure.map_infinitePi_infinitePi_of_inj (stationaryGammaSliceOutputIndex_injective odd)]
  simp_rw [show ∀ p,
    stationaryGammaArmLaw a b (wall (routeOut p).1) (routeOut p).2 = stationaryGammaEdgeLaw a b p from
      stationaryGammaSliceOutputIndex_law a b odd]

theorem stationaryGammaSliceStep_even_bulk (x : StationaryGammaSliceSource → ℝ) (n : ℕ) :
    (stationaryGammaSliceStep false x (false,n), stationaryGammaSliceStep false x (true,n)) =
      stationaryGammaUpdate ((x (.inl (false,n)), x (.inl (true,n))), x (.inr (.inl n))) := rfl

theorem stationaryGammaSliceStep_odd_bulk (x : StationaryGammaSliceSource → ℝ) (n : ℕ) :
    (stationaryGammaSliceStep true x (false,n), stationaryGammaSliceStep true x (true,n+1)) =
      stationaryGammaUpdate ((x (.inl (false,n+1)), x (.inl (true,n))), x (.inr (.inl n))) := rfl

theorem stationaryGammaSliceStep_odd_wall (x : StationaryGammaSliceSource → ℝ) :
    stationaryGammaSliceStep true x (true,0) = x (.inr (.inr ())) := rfl

/-- The spatial log increment between two consecutive sites on an even
slice. The common starting height of the two edges cancels. -/
@[expose] noncomputable def stationaryGammaLogIncrement (x : StationaryGammaEdge → ℝ) (i : ℕ) : ℝ :=
  Real.log (x (true,i)) - Real.log (x (false,i))

/-- A stationary log increment has the vertical gamma logarithm minus the
independent horizontal gamma logarithm. -/
@[expose] noncomputable def stationaryGammaLogIncrementLaw (a b : ℝ) : Measure ℝ :=
  ((gammaMeasure a 1).prod (gammaMeasure b 1)).map
    (fun z ↦ Real.log z.2 - Real.log z.1)

/-- All spatial log increments on an even stationary slice are independent
and have the same log-gamma difference law. -/
theorem map_stationaryGammaLogIncrement {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Measure.infinitePi (stationaryGammaEdgeLaw a b)).map stationaryGammaLogIncrement =
      Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw a b) := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let instEdge (p : StationaryGammaEdge) : IsProbabilityMeasure (stationaryGammaEdgeLaw a b p) := by
    obtain ⟨flag, n⟩ := p
    cases flag
    · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure a 1, gammaMeasure b 1]
  let instμ (i : Fin 2) : IsProbabilityMeasure (μ i) := by
    fin_cases i
    · exact isProbabilityMeasure_gammaMeasure ha zero_lt_one
    · exact isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let idx (p : ℕ × Fin 2) : StationaryGammaEdge := (decide (p.2.val = 1), p.1)
  have hinj : Function.Injective idx := by
    rintro ⟨m, i⟩ ⟨n, j⟩ h
    fin_cases i <;> fin_cases j <;> simp [idx] at h ⊢ <;> exact h
  have hi (p : ℕ × Fin 2) : stationaryGammaEdgeLaw a b (idx p) = μ p.2 := by
    obtain ⟨n, i⟩ := p
    fin_cases i <;> rfl
  let f (x : StationaryGammaEdge → ℝ) (p : ℕ × Fin 2) := x (idx p)
  let g := MeasurableEquiv.curry ℕ (Fin 2) ℝ
  let h (v : Fin 2 → ℝ) := Real.log (v 1) - Real.log (v 0)
  let H (x : ℕ → Fin 2 → ℝ) (i : ℕ) := h (x i)
  have hh : Measurable h := ((measurable_pi_apply 1).log).sub ((measurable_pi_apply 0).log)
  have hH : Measurable H := Measurable.of_eval fun i ↦ hh.comp (measurable_pi_apply i)
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hidx : (Measure.infinitePi (stationaryGammaEdgeLaw a b)).map f =
      Measure.infinitePi (fun p : ℕ × Fin 2 ↦ μ p.2) := by
    rw [show (Measure.infinitePi (stationaryGammaEdgeLaw a b)).map f =
      Measure.infinitePi (fun p ↦ stationaryGammaEdgeLaw a b (idx p)) from
      Measure.map_infinitePi_infinitePi_of_inj hinj]
    simp_rw [hi]
  have hscalar : (Measure.infinitePi μ).map h = stationaryGammaLogIncrementLaw a b := by
    let pair := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
    let difference (z : ℝ × ℝ) := Real.log z.2 - Real.log z.1
    have hdiff : Measurable difference := measurable_snd.log.sub measurable_fst.log
    change (Measure.infinitePi μ).map (difference ∘ pair) = _
    rw [← Measure.map_map hdiff pair.measurable, Measure.infinitePi_eq_pi]
    have hPair : (Measure.pi μ).map pair = (gammaMeasure a 1).prod (gammaMeasure b 1) :=
      (measurePreserving_finTwoArrow_vec _ _).map_eq
    rw [hPair]
    rfl
  change (Measure.infinitePi (stationaryGammaEdgeLaw a b)).map (H ∘ g ∘ f) = _
  rw [← Measure.map_map hH (g.measurable.comp hf), ← Measure.map_map g.measurable hf, hidx,
    Measure.infinitePi_map_curry (fun _ : ℕ ↦ μ), Measure.infinitePi_map_pi _ (fun _ ↦ hh)]
  simp_rw [hscalar]

/-- Endpoint of an incoming edge on the slice of time `2*s` or `2*s+1`.
Only the even vertical family includes the wall site. -/
@[expose] def stationaryGammaEdgeSite (odd : Bool) (s : ℤ) (p : StationaryGammaEdge) : Site :=
  if odd then (s + p.2 + 1, s - p.2)
  else if p.1 then (s + p.2, s - p.2) else (s + p.2 + 1, s - p.2 - 1)

/-- The incoming reciprocal ratio on an actual horizontal or vertical lattice
edge. -/
@[expose] noncomputable def stationaryGammaEdgeReciprocal (z : Site → ℝ)
    (odd : Bool) (s : ℤ) (p : StationaryGammaEdge) : ℝ :=
  let q := stationaryGammaEdgeSite odd s p
  if p.1 then z (q.1, q.2 - 1) / z q else z (q.1 - 1, q.2) / z q

/-- At an even time, the ratio of adjacent spatial heights is the ratio of
two edges sharing a predecessor on the preceding time slice. -/
theorem stationaryGammaLogIncrement_eq_lattice {z : Site → ℝ} (hz : ∀ p, 0 < z p)
    (s : ℤ) (n : ℕ) :
    stationaryGammaLogIncrement (stationaryGammaEdgeReciprocal z false s) n =
      Real.log (z (s + n + 1, s - n - 1)) - Real.log (z (s + n, s - n)) := by
  simp only [stationaryGammaLogIncrement, stationaryGammaEdgeReciprocal, stationaryGammaEdgeSite,
    Bool.false_eq_true, ite_false, ite_true, add_sub_cancel_right]
  rw [Real.log_div (hz _).ne' (hz _).ne', Real.log_div (hz _).ne' (hz _).ne']
  ring

/-- At a bulk site the updated ratios agree with those of a height field
satisfying the ordinary up-right inclusive recursion. -/
theorem stationaryGammaUpdate_eq_lattice {z w : Site → ℝ} (hz : ∀ p, 0 < z p)
    (p : Site) (hw : 0 < w p)
    (hrec : z p = w p * (z (p.1 - 1,p.2) + z (p.1,p.2 - 1))) :
    stationaryGammaUpdate
      ((z (p.1 - 1,p.2 - 1) / z (p.1,p.2 - 1), z (p.1 - 1,p.2 - 1) / z (p.1 - 1,p.2)),
        (w p)⁻¹) =
      (z (p.1 - 1,p.2) / z p, z (p.1,p.2 - 1) / z p) := by
  set a := z (p.1 - 1,p.2 - 1)
  set b := z (p.1,p.2 - 1)
  set c := z (p.1 - 1,p.2)
  have ha : 0 < a := hz _
  have hb : 0 < b := hz _
  have hc : 0 < c := hz _
  rw [hrec, ← inv_div b a, ← inv_div c a,
    stationaryGammaUpdate_eq_reciprocal_ratios (div_pos hb ha) (div_pos hc ha) hw]
  apply Prod.ext
  · change (w p * (1 + (b / a) / (c / a)))⁻¹ = c / (w p * (c + b))
    field_simp [ha.ne', hb.ne', hc.ne', hw.ne', (add_pos hc hb).ne']
  · change (w p * (1 + (c / a) / (b / a)))⁻¹ = b / (w p * (c + b))
    field_simp [ha.ne', hb.ne', hc.ne', hw.ne', (add_pos hc hb).ne']
    ring

/-- On the diagonal the missing west predecessor leaves exactly the fresh
wall inverse-gamma draw as the vertical ratio. -/
theorem stationaryGammaWallRatio_eq_lattice {z w : Site → ℝ} (i : ℤ)
    (hz : 0 < z (i,i-1)) (hrec : z (i,i) = w (i,i) * z (i,i-1)) :
    z (i,i-1) / z (i,i) = (w (i,i))⁻¹ := by
  rw [hrec]
  exact div_mul_cancel_right₀ hz.ne' _


private theorem map_infinitePi_split_sum {ι κ : Type*} (μ : ι ⊕ κ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun x ↦ ((fun i ↦ x (.inl i)), (fun j ↦ x (.inr j)))) =
      (Measure.infinitePi fun i ↦ μ (.inl i)).prod (Measure.infinitePi fun j ↦ μ (.inr j)) := by
  let L := Set.range (Sum.inl : ι → ι ⊕ κ)
  let R := Set.range (Sum.inr : κ → ι ⊕ κ)
  have hLR : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    cases hj
  have hi : iIndepFun (fun (i : ι ⊕ κ) (x : ι ⊕ κ → ℝ) ↦ x i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hIndep := iIndepFun.indepFun_set L R hLR hi (fun i ↦ measurable_pi_apply i)
  let f (x : L → ℝ) (i : ι) := x ⟨.inl i, i, rfl⟩
  let g (x : R → ℝ) (j : κ) := x ⟨.inr j, j, rfl⟩
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hSplit : IndepFun (fun (x : ι ⊕ κ → ℝ) i ↦ x (.inl i))
      (fun x j ↦ x (.inr j)) (Measure.infinitePi μ) := hIndep.comp hf hg
  rw [hSplit.map_prod_eq_prod_map_map (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective]

/-- The concatenation of independent product arrays has the product law over
all indices. -/
theorem map_join_eq_infinitePi_of_indep {Ω ι κ : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (μ : ι ⊕ κ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (x : Ω → ι → ℝ) (y : Ω → κ → ℝ)
    (hx : Measurable x) (hy : Measurable y) (hxy : IndepFun x y ν)
    (hlaw : ν.map x = Measure.infinitePi (fun i ↦ μ (.inl i)))
    (rlaw : ν.map y = Measure.infinitePi (fun j ↦ μ (.inr j))) :
    ν.map (fun ω ↦ Sum.elim (x ω) (y ω)) = Measure.infinitePi μ := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)
  apply e.map_measurableEquiv_injective
  have hjoin : Measurable (fun ω ↦ Sum.elim (x ω) (y ω)) := by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp hx
    | inr i => exact (measurable_pi_apply i).comp hy
  rw [Measure.map_map e.measurable hjoin]
  change ν.map (fun ω ↦ (x ω,y ω)) = _
  rw [hxy.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hlaw, rlaw]
  exact (map_infinitePi_split_sum μ).symm

theorem measurable_stationaryGammaSliceStep (odd : Bool) : Measurable (stationaryGammaSliceStep odd) := by
  apply Measurable.of_eval
  intro p
  let q := stationaryGammaSliceOutputIndex odd p
  let flag := stationaryGammaSliceWall q.1
  exact (measurable_pi_apply q.2).comp ((stationaryGammaOutputEquiv flag).measurable.comp
    ((measurable_stationaryGammaBlockUpdate flag).comp ((stationaryGammaInputEquiv flag).measurable.comp
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _))))

/-- The homogeneous bulk and the fresh diagonal supply the new noise of a
ratio update, independently of the incoming ratios. -/
@[expose] noncomputable def stationaryGammaFreshLaw (a b : ℝ) (p : ℕ ⊕ Unit) : Measure ℝ :=
  stationaryGammaSliceSourceLaw a b (.inr p)

/-- One ratio step preserves the invariant product law whenever the next
noise is independent of the current edge field and has the fresh law. -/
theorem map_stationaryGammaSliceStep_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (odd : Bool)
    (x : Ω → StationaryGammaEdge → ℝ) (fresh : Ω → (ℕ ⊕ Unit) → ℝ)
    (hx : Measurable x) (hf : Measurable fresh) (hIndep : IndepFun x fresh ν)
    (hState : ν.map x = Measure.infinitePi (stationaryGammaEdgeLaw a b))
    (hFresh : ν.map fresh = Measure.infinitePi (stationaryGammaFreshLaw a b)) :
    ν.map (fun ω ↦ stationaryGammaSliceStep odd (Sum.elim (x ω) (fresh ω))) =
      Measure.infinitePi (stationaryGammaEdgeLaw a b) := by
  let inst (p : StationaryGammaSliceSource) : IsProbabilityMeasure (stationaryGammaSliceSourceLaw a b p) :=
    isProbabilityMeasure_stationaryGammaSliceSourceLaw ha hb p
  have h := map_join_eq_infinitePi_of_indep (stationaryGammaSliceSourceLaw a b) x fresh
    hx hf hIndep hState hFresh
  have hjoin : Measurable (fun ω ↦ Sum.elim (x ω) (fresh ω)) := by
    apply Measurable.of_eval
    intro p
    cases p with
    | inl p => exact (measurable_pi_apply p).comp hx
    | inr p => exact (measurable_pi_apply p).comp hf
  change ν.map (stationaryGammaSliceStep odd ∘ fun ω ↦ Sum.elim (x ω) (fresh ω)) = _
  rw [← Measure.map_map (measurable_stationaryGammaSliceStep odd) hjoin, h]
  exact map_stationaryGammaSliceStep ha hb odd

/-- Iterating the ratio step from the product law preserves it at every
discrete time when each new noise field is fresh. -/
theorem map_stationaryGammaSlice_evolution {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : ℕ → Ω → StationaryGammaEdge → ℝ) (fresh : ℕ → Ω → (ℕ ⊕ Unit) → ℝ)
    (hx : ∀ t, Measurable (x t)) (hf : ∀ t, Measurable (fresh t))
    (hIndep : ∀ t, IndepFun (x t) (fresh t) ν)
    (hState : ν.map (x 0) = Measure.infinitePi (stationaryGammaEdgeLaw a b))
    (hFresh : ∀ t, ν.map (fresh t) = Measure.infinitePi (stationaryGammaFreshLaw a b))
    (hStep : ∀ t ω, x (t + 1) ω =
      stationaryGammaSliceStep (decide (Odd t)) (Sum.elim (x t ω) (fresh t ω))) :
    ∀ t, ν.map (x t) = Measure.infinitePi (stationaryGammaEdgeLaw a b) := by
  intro t
  induction t with
  | zero => exact hState
  | succ t iht =>
    rw [show x (t + 1) = _ from funext (hStep t)]
    exact map_stationaryGammaSliceStep_of_indep ha hb _ (x t) (fresh t) (hx t) (hf t)
      (hIndep t) iht (hFresh t)

end HalfSpaceKPZ.Polymer
