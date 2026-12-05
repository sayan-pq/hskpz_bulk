module

public import HalfSpaceKPZ.Polymer.NoncollidingOUPathMarkov

/-! # Reversing a finite homogeneous noncolliding OU path -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Preorder Set Finset
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem ouStationaryWeight_mul_prod_transition_reversed {n m : ℕ}
    (r : Fin m → Ioo (0:ℝ) 1) (x : Fin (m+1) → Fin n → ℝ) :
    noncollidingOUStationaryWeight (x 0) *
        (∏ j : Fin m, noncollidingOUTransitionDensity (r j) (x j.castSucc) (x j.succ)) =
      noncollidingOUStationaryWeight (x (Fin.last m)) *
        (∏ j : Fin m, noncollidingOUTransitionDensity (r j) (x j.succ) (x j.castSucc)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let T (j : Fin (m+1)) := noncollidingOUTransitionDensity (n := n) (r j)
    let W := noncollidingOUStationaryWeight (n := n)
    have h := ih (fun j ↦ r j.castSucc) (fun j : Fin (m+1) ↦ x j.castSucc)
    simp only [Fin.castSucc_zero] at h
    change W (x 0)*(∏ j : Fin (m+1), T j (x j.castSucc) (x j.succ)) =
      W (x (Fin.last (m+1)))*(∏ j : Fin (m+1), T j (x j.succ) (x j.castSucc))
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,Fin.succ_last]
    simp only [← Fin.castSucc_succ]
    change W (x 0)*((∏ j : Fin m, T j.castSucc (x j.castSucc.castSucc) (x j.succ.castSucc))*
      T (Fin.last m) (x (Fin.last m).castSucc) (x (Fin.last (m+1)))) = _
    rw [← mul_assoc,h]
    let a := x (Fin.last m).castSucc
    let b := x (Fin.last (m+1))
    let R := ∏ j : Fin m, T j.castSucc (x j.succ.castSucc) (x j.castSucc.castSucc)
    let t := Fin.last m
    change W a*R*T t a b = W b*(R*T t b a)
    calc
      _ = W a*T t a b*R := by ring
      _ = W b*T t b a*R := by
        unfold T W
        rw [noncollidingOUTransitionDensity_detailedBalance (r t).property.1 (r t).property.2]
      _ = _ := by ring

/-- Reading the configurations and their transition coefficients in
reverse order preserves the finite OU path density. -/
theorem noncollidingOUPathDensity_reverse_of_correlations {n m : ℕ}
    (r s : ℕ → Ioo (0:ℝ) 1) (hrs : ∀ j : Fin m, s j.val = r j.rev.val)
    (x : Fin (m+1) → Fin n → ℝ) :
    noncollidingOUPathDensity s (fun j ↦ x j.rev) = noncollidingOUPathDensity r x := by
  unfold noncollidingOUPathDensity
  rw [← noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq,
    ← noncollidingOUStationaryWeight_div_integral_eq_hermiteDet_sq]
  simp only [Fin.rev_zero,Fin.rev_castSucc,Fin.rev_succ]
  simp_rw [hrs]
  have hRev := Equiv.prod_comp Fin.revPerm (fun j : Fin m ↦
    noncollidingOUTransitionDensity (r j.val) (x j.succ) (x j.castSucc))
  simp only [Fin.revPerm_apply] at hRev
  rw [hRev]
  simp_rw [div_mul_eq_mul_div]
  rw [ouStationaryWeight_mul_prod_transition_reversed (fun j ↦ r j.val) x]

/-- A finite OU chain with arbitrary step sizes reverses in law when
its transition coefficients are also reversed. -/
theorem noncollidingOUChain_map_prefix_reverse_of_correlations (n m : ℕ)
    (r s : ℕ → Ioo (0:ℝ) 1) (hrs : ∀ j : Fin m, s j.val = r j.rev.val) :
    (noncollidingOUChain n r).map (fun x (j : Fin (m+1)) ↦ x j.rev.val) =
      (noncollidingOUChain n s).map (fun x (j : Fin (m+1)) ↦ x j.val) := by
  let X := Fin n → ℝ
  let P (x : ℕ → X) (j : Fin (m+1)) := x j.val
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1) ↦ X) Fin.revPerm
  let ν : Measure X := Measure.pi fun _ ↦ volume
  let D (x : Fin (m+1) → X) := ENNReal.ofReal (noncollidingOUPathDensity s x)
  have me (x : Fin (m+1) → X) (j : Fin (m+1)) : e x j = x j.rev := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (Fin.revPerm : Fin (m+1) ≃ Fin (m+1))
      (β := fun _ : Fin (m+1) ↦ X) x (Fin.rev j)
    simpa only [e,Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev] using h
  have hPres : MeasurePreserving e (Measure.pi fun _ : Fin (m+1) ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ : Fin (m+1) ↦ ν) Fin.revPerm
  have hD : Measurable D := (measurable_noncollidingOUPathDensity s).ennreal_ofReal
  have hR (x : Fin (m+1) → X) : D (e x) = ENNReal.ofReal (noncollidingOUPathDensity r x) := by
    have he : e x = fun j ↦ x j.rev := funext (me x)
    unfold D
    rw [he,noncollidingOUPathDensity_reverse_of_correlations r s hrs]
  apply Measure.ext_of_lintegral
  intro f mf
  have mP : Measurable P := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hRevF : (fun x : ℕ → X ↦ fun j : Fin (m+1) ↦ x j.rev.val) = e ∘ P := by
    funext x j
    exact (me (P x) j).symm
  rw [hRevF,lintegral_map mf (e.measurable.comp mP),lintegral_map mf mP]
  change (∫⁻ x, (f ∘ e) (P x) ∂(noncollidingOUChain n r)) = ∫⁻ x, f (P x) ∂(noncollidingOUChain n s)
  rw [lintegral_noncollidingOUChain_prefix n m r _ (mf.comp e.measurable),
    lintegral_noncollidingOUChain_prefix n m s _ mf]
  let G (x : Fin (m+1) → X) := D x*f x
  have mG : Measurable G := hD.mul mf
  change (∫⁻ x, ENNReal.ofReal (noncollidingOUPathDensity r x)*f (e x) ∂(Measure.pi fun _ ↦ ν)) =
    ∫⁻ x, G x ∂(Measure.pi fun _ ↦ ν)
  have hf (x : Fin (m+1) → X) : ENNReal.ofReal (noncollidingOUPathDensity r x)*f (e x) = G (e x) := by simp [G,hR]
  simp_rw [hf]
  exact hPres.lintegral_comp mG

/-- Detailed balance leaves the homogeneous finite path density unchanged
when the configurations are read in reverse order. -/
theorem noncollidingOUPathDensity_reverse {n m : ℕ} (ρ : Ioo (0:ℝ) 1)
    (x : Fin (m+1) → Fin n → ℝ) :
    noncollidingOUPathDensity (fun _ ↦ ρ) (fun j ↦ x j.rev) =
      noncollidingOUPathDensity (fun _ ↦ ρ) x :=
  noncollidingOUPathDensity_reverse_of_correlations _ _ (fun _ ↦ rfl) x

/-- The finite homogeneous OU prefix is invariant in law under reversal. -/
theorem noncollidingOUChain_map_prefix_reverse (n m : ℕ) (ρ : Ioo (0:ℝ) 1) :
    (noncollidingOUChain n (fun _ ↦ ρ)).map (fun x (j : Fin (m+1)) ↦ x j.rev.val) =
      (noncollidingOUChain n (fun _ ↦ ρ)).map (fun x (j : Fin (m+1)) ↦ x j.val) :=
  noncollidingOUChain_map_prefix_reverse_of_correlations _ _ _ _ (fun _ ↦ rfl)

/-- The final part of an OU path, indexed by distance back from time `m`. -/
@[expose] def noncollidingOUBackwardPrefix (n m j : ℕ) (x : ℕ → Fin n → ℝ)
    (i : ↥(Finset.Iic j)) : Fin n → ℝ := x (m-i.val)

theorem measurable_noncollidingOUBackwardPrefix (n m j : ℕ) :
    Measurable (noncollidingOUBackwardPrefix n m j) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (m-i.val)

/-- A backward-prefix evaluation is measurable for its backward sigma algebra. -/
theorem measurable_eval_noncollidingOUBackwardPast {n m i j : ℕ} (hij : i ≤ j) :
    Measurable[MeasurableSpace.comap (noncollidingOUBackwardPrefix n m j) inferInstance]
      (fun x : ℕ → Fin n → ℝ ↦ x (m-i)) := by
  let P := noncollidingOUBackwardPrefix n m j
  have hP : Measurable[MeasurableSpace.comap P inferInstance] P := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply ⟨i,Finset.mem_Iic.mpr hij⟩).comp hP

/-- A reversed prefix and the next backward configuration have the same
joint law as the forward prefix and its next configuration. -/
theorem noncollidingOUChain_map_backwardPrefix_step_eq_forward {n m j : ℕ}
    (ρ : Ioo (0:ℝ) 1) (hj : j < m) :
    (noncollidingOUChain n (fun _ ↦ ρ)).map
        (fun x ↦ (noncollidingOUBackwardPrefix n m j x,x (m-(j+1)))) =
      (noncollidingOUChain n (fun _ ↦ ρ)).map (fun x ↦ (frestrictLe j x,x (j+1))) := by
  let X := Fin n → ℝ
  let F (z : Fin (m+1) → X) : (↥(Finset.Iic j) → X) × X :=
    (fun i ↦ z ⟨i.val,by have hi := Finset.mem_Iic.mp i.property; omega⟩,
      z ⟨j+1,by omega⟩)
  have mF : Measurable F :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have mA : Measurable (fun x : ℕ → X ↦ fun a : Fin (m+1) ↦ x a.val) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mB : Measurable (fun x : ℕ → X ↦ fun a : Fin (m+1) ↦ x a.rev.val) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hA : F ∘ (fun x : ℕ → X ↦ fun a : Fin (m+1) ↦ x a.val) =
      fun x ↦ (frestrictLe j x,x (j+1)) := rfl
  have hB : F ∘ (fun x : ℕ → X ↦ fun a : Fin (m+1) ↦ x a.rev.val) =
      fun x ↦ (noncollidingOUBackwardPrefix n m j x,x (m-(j+1))) := by
    funext x
    apply Prod.ext
    · funext i
      change x ((⟨i.val, _⟩ : Fin (m+1)).rev.val) = x (m-i.val)
      rw [Fin.val_rev]
      simp only [Nat.add_sub_add_right]
    · change x ((⟨j+1, _⟩ : Fin (m+1)).rev.val) = x (m-(j+1))
      rw [Fin.val_rev]
      simp only [Nat.add_sub_add_right]
  rw [← hB,← hA,← Measure.map_map mF mB,← Measure.map_map mF mA,
    noncollidingOUChain_map_prefix_reverse n m ρ]

/-- The homogeneous OU transition also computes the conditional expectation
of the next configuration when reading a finite path backward. -/
theorem condExp_noncollidingOUChain_backward {n m j : ℕ} (ρ : Ioo (0:ℝ) 1) (hj : j < m)
    {f : (Fin n → ℝ) → ℝ} (mf : Measurable f)
    (hf : Integrable (fun x ↦ f (x (m-(j+1)))) (noncollidingOUChain n (fun _ ↦ ρ))) :
    (noncollidingOUChain n (fun _ ↦ ρ))[fun x ↦ f (x (m-(j+1))) |
        MeasurableSpace.comap (noncollidingOUBackwardPrefix n m j) inferInstance]
        =ᵐ[noncollidingOUChain n (fun _ ↦ ρ)]
      fun x ↦ ∫ y, f y ∂noncollidingOUKernel n ρ (x (m-j)) := by
  let μ := noncollidingOUChain n (fun _ ↦ ρ)
  let X := Fin n → ℝ
  let P := noncollidingOUBackwardPrefix n m j
  let Q := frestrictLe (π := fun _ : ℕ ↦ X) j
  let Y (x : ℕ → X) := x (m-(j+1))
  let Z (x : ℕ → X) := x (j+1)
  let κ := noncollidingOUPrefixKernel n (fun _ ↦ ρ) j
  have mP : Measurable P := measurable_noncollidingOUBackwardPrefix n m j
  have mQ : Measurable Q := measurable_frestrictLe j
  have mY : Measurable Y := measurable_pi_apply (m-(j+1))
  have mZ : Measurable Z := measurable_pi_apply (j+1)
  have hBoth : μ.map (fun x ↦ (P x,Y x)) = μ.map (fun x ↦ (Q x,Z x)) :=
    noncollidingOUChain_map_backwardPrefix_step_eq_forward ρ hj
  have hFirst := congrArg (fun p : Measure ((↥(Finset.Iic j) → X) × X) ↦ p.map Prod.fst) hBoth
  rw [Measure.map_map measurable_fst (mP.prodMk mY),Measure.map_map measurable_fst (mQ.prodMk mZ)] at hFirst
  change μ.map P = μ.map Q at hFirst
  have hLaw : μ.map (fun x ↦ (P x,Y x)) = μ.map P ⊗ₘ κ := by
    rw [hBoth,hFirst]
    exact noncollidingOUChain_map_prefix_step n (fun _ ↦ ρ) j
  have hδ := condDistrib_ae_eq_of_measure_eq_compProd mP.aemeasurable mY.aemeasurable hLaw
  have hδ' : (fun x ↦ condDistrib Y P μ (P x)) =ᵐ[μ] fun x ↦ κ (P x) :=
    hδ.comp_tendsto (Measure.tendsto_ae_map mP.aemeasurable)
  have h := condExp_ae_eq_integral_condDistrib mP mY.aemeasurable mf.stronglyMeasurable hf
  exact h.trans (hδ'.mono fun x hx ↦ congrArg (fun ν : Measure X ↦ ∫ y, f y ∂ν) hx)

end HalfSpaceKPZ.Polymer
