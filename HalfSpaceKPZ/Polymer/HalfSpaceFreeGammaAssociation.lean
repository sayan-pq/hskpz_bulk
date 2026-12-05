module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaBackward
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Positive association of the free pinned log-gamma walk -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Last height of a finite path, using the initial height for an empty prefix. -/
@[expose] def zigzagPrefixLast (a : ℝ) : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0,_ => a
  | m+1,x => x (Fin.last m)

theorem measurable_zigzagPrefixLast (a : ℝ) (m : ℕ) : Measurable (zigzagPrefixLast a m) := by
  cases m
  · exact measurable_const
  · exact measurable_pi_apply _

theorem monotone_zigzagPrefixLast (a : ℝ) (m : ℕ) : Monotone (zigzagPrefixLast a m) := by
  cases m
  · exact monotone_const
  · exact fun x y h ↦ h _

/-- Product of the successive edge densities of the prefix. -/
@[expose] noncomputable def zigzagPrefixWeight (θ a : ℝ) (i : ℕ) : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0,_ => 1
  | m+1,x => zigzagPrefixWeight θ a i m (Fin.init x)*
      zigzagLogGammaTransition θ (i+m) (zigzagPrefixLast a m (Fin.init x)) (x (Fin.last m))

theorem zigzagPrefixWeight_pos {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (i m : ℕ) (x : Fin m → ℝ) :
    0 < zigzagPrefixWeight θ a i m x := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos (ih (Fin.init x)) (zigzagLogGammaTransition_pos hθ _ _ _)

theorem measurable_zigzagPrefixWeight {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (i m : ℕ) :
    Measurable (zigzagPrefixWeight θ a i m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hInit : Measurable (fun x : Fin (m+1) → ℝ ↦ Fin.init x) := Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
    change Measurable (fun x : Fin (m+1) → ℝ ↦ zigzagPrefixWeight θ a i m (Fin.init x)*
      zigzagLogGammaTransition θ (i+m) (zigzagPrefixLast a m (Fin.init x)) (x (Fin.last m)))
    have hPair : Measurable (fun x : Fin (m+1) → ℝ ↦ (zigzagPrefixLast a m (Fin.init x),x (Fin.last m))) :=
      ((measurable_zigzagPrefixLast a m).comp hInit).prodMk (measurable_pi_apply _)
    have hStep : Measurable (fun x : Fin (m+1) → ℝ ↦
        zigzagLogGammaTransition θ (i+m) (zigzagPrefixLast a m (Fin.init x)) (x (Fin.last m))) := by
      simpa only [Function.comp_def] using (measurable_zigzagLogGammaTransition hθ (i+m)).comp hPair
    exact (ih.comp hInit).mul hStep

/-- The exact density of `m` observed free heights when the terminal
height is fixed after another `n+1` edges. -/
@[expose] noncomputable def zigzagPinnedPrefixLaw (θ a b : ℝ) (i m n : ℕ) : Measure (Fin m → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (zigzagPrefixWeight θ a i m x *
    zigzagEndpointMass θ b n (i+m) (zigzagPrefixLast a m x) / zigzagEndpointMass θ b (m+n) i a))

private abbrev zigzagAppendEquiv (m : ℕ) : (Fin (m+1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last m)).trans MeasurableEquiv.prodComm

private theorem zigzagAppendEquiv_apply {m : ℕ} (x : Fin (m+1) → ℝ) :
    zigzagAppendEquiv m x = (Fin.init x,x (Fin.last m)) := by
  simp [zigzagAppendEquiv,MeasurableEquiv.piFinSuccAbove_apply]
  rfl

private theorem zigzagAppendEquiv_symm {m : ℕ} (x : (Fin m → ℝ) × ℝ) :
    (zigzagAppendEquiv m).symm x = Fin.snoc x.1 x.2 := by
  apply (zigzagAppendEquiv m).injective
  rw [(zigzagAppendEquiv m).apply_symm_apply,zigzagAppendEquiv_apply,Fin.init_snoc,Fin.snoc_last]

private theorem monotone_zigzagAppendEquiv_symm (m : ℕ) : Monotone (zigzagAppendEquiv m).symm := by
  intro x y h j
  rw [zigzagAppendEquiv_symm,zigzagAppendEquiv_symm]
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp only [Fin.snoc_last]
    exact h.2
  · simp only [Fin.snoc_castSucc]
    exact h.1 j

private theorem zigzagPinnedPrefixLaw_zero {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i n : ℕ) :
    zigzagPinnedPrefixLaw θ a b i 0 n = volume := by
  unfold zigzagPinnedPrefixLaw
  have hZ := (zigzagEndpointMass_bounds hθ b n i a).1
  simp only [zigzagPrefixWeight,zigzagPrefixLast,Nat.add_zero,Nat.zero_add,one_mul,div_self hZ.ne',ENNReal.ofReal_one]
  exact withDensity_one

set_option maxHeartbeats 600000 in
private theorem zigzagPinnedPrefixLaw_step {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m n : ℕ) :
    (zigzagPinnedPrefixLaw θ a b i (m+1) n).map (zigzagAppendEquiv m) =
      (zigzagPinnedPrefixLaw θ a b i m (n+1)).compProd
        ((zigzagPinnedTransition hθ b n (i+m)).comap (zigzagPrefixLast a m) (measurable_zigzagPrefixLast a m)) := by
  let K := Kernel.const (Fin m → ℝ) (volume : Measure ℝ)
  let w (x : Fin m → ℝ) := ENNReal.ofReal (zigzagPrefixWeight θ a i m x*
    zigzagEndpointMass θ b (n+1) (i+m) (zigzagPrefixLast a m x)/zigzagEndpointMass θ b (m+(n+1)) i a)
  let d (x : Fin m → ℝ) (y : ℝ) := ENNReal.ofReal (zigzagLogGammaTransition θ (i+m) (zigzagPrefixLast a m x) y*
    zigzagEndpointMass θ b n ((i+m)+1) y/zigzagEndpointMass θ b (n+1) (i+m) (zigzagPrefixLast a m x))
  have mw : Measurable w := ((measurable_zigzagPrefixWeight hθ a i m).mul
    ((measurable_zigzagEndpointMass hθ b (n+1) (i+m)).comp (measurable_zigzagPrefixLast a m)) |>.div_const _).ennreal_ofReal
  have md : Measurable (Function.uncurry d) := (((measurable_zigzagLogGammaTransition hθ (i+m)).comp
    (((measurable_zigzagPrefixLast a m).comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_zigzagEndpointMass hθ b n (i+m+1)).comp measurable_snd) |>.div
        ((measurable_zigzagEndpointMass hθ b (n+1) (i+m)).comp ((measurable_zigzagPrefixLast a m).comp measurable_fst))).ennreal_ofReal
  have hK : K.withDensity d = (zigzagPinnedTransition hθ b n (i+m)).comap
      (zigzagPrefixLast a m) (measurable_zigzagPrefixLast a m) := by
    ext x s hs
    rw [Kernel.withDensity_apply K md,Kernel.comap_apply,Kernel.const_apply]
    rfl
  have : IsSFiniteKernel (K.withDensity d) := by rw [hK]; infer_instance
  rw [← hK]
  change (zigzagPinnedPrefixLaw θ a b i (m+1) n).map (zigzagAppendEquiv m) = (volume.withDensity w).compProd (K.withDensity d)
  rw [Measure.withDensity_compProd_withDensity mw md,Measure.compProd_const]
  let e := zigzagAppendEquiv m
  have hV : MeasurePreserving e volume ((volume : Measure (Fin m → ℝ)).prod volume) :=
    Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) (Fin.last m))
  have mWD : Measurable (fun p : (Fin m → ℝ) × ℝ ↦ w p.1*d p.1 p.2) := (mw.comp measurable_fst).mul md
  unfold zigzagPinnedPrefixLaw
  suffices hEq : (fun x : Fin (m+1) → ℝ ↦ ENNReal.ofReal (zigzagPrefixWeight θ a i (m+1) x *
       zigzagEndpointMass θ b n (i+(m+1)) (zigzagPrefixLast a (m+1) x)/zigzagEndpointMass θ b ((m+1)+n) i a)) =
      (fun p : (Fin m → ℝ) × ℝ ↦ w p.1*d p.1 p.2) ∘ e by
    rw [hEq]
    exact map_withDensity_of_comp hV _ mWD
  funext x
  rw [Function.comp_apply,show e x = (Fin.init x,x (Fin.last m)) from zigzagAppendEquiv_apply x]
  let z := zigzagPrefixLast a m (Fin.init x)
  have hZ := (zigzagEndpointMass_bounds hθ b (n+1) (i+m) z).1
  have hZ' := (zigzagEndpointMass_bounds hθ b (m+(n+1)) i a).1
  unfold w d
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (zigzagPrefixWeight_pos hθ a i m _).le hZ.le) hZ'.le)]
  congr 1
  rw [show zigzagPrefixWeight θ a i (m+1) x = zigzagPrefixWeight θ a i m (Fin.init x)*
    zigzagLogGammaTransition θ (i+m) z (x (Fin.last m)) from rfl,
    show zigzagPrefixLast a (m+1) x = x (Fin.last m) from rfl,
    show i+(m+1) = i+m+1 by omega,show m+1+n = m+(n+1) by omega]
  change _ = (zigzagPrefixWeight θ a i m (Fin.init x)*zigzagEndpointMass θ b (n+1) (i+m) z /
    zigzagEndpointMass θ b (m+(n+1)) i a) *
    (zigzagLogGammaTransition θ (i+m) z (x (Fin.last m))*zigzagEndpointMass θ b n (i+m+1) (x (Fin.last m)) /
      zigzagEndpointMass θ b (n+1) (i+m) z)
  field_simp [hZ.ne',hZ'.ne']

/-- The free fixed-endpoint law has positive association on all interior
heights. The conclusion also holds for every shorter observed prefix. -/
theorem zigzagPinnedPrefixLaw_probability_and_association {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (i m n : ℕ) :
    IsProbabilityMeasure (zigzagPinnedPrefixLaw θ a b i m n) ∧
      IsPositivelyAssociated (zigzagPinnedPrefixLaw θ a b i m n) := by
  induction m generalizing n with
  | zero =>
    rw [zigzagPinnedPrefixLaw_zero hθ]
    let : ∀ j : Fin 0, IsProbabilityMeasure ((fun _ : Fin 0 ↦ (volume : Measure ℝ)) j) := fun j ↦ Fin.elim0 j
    rw [volume_pi]
    exact ⟨inferInstance,@isPositivelyAssociated_pi_fin ℝ _ _ 0 (fun _ ↦ volume) (fun j ↦ Fin.elim0 j)⟩
  | succ m ih =>
    obtain ⟨hP,hAssoc⟩ := ih (n+1)
    let L := zigzagPinnedPrefixLaw θ a b i m (n+1)
    let Q := zigzagPinnedPrefixLaw θ a b i (m+1) n
    let κ := (zigzagPinnedTransition hθ b n (i+m)).comap (zigzagPrefixLast a m) (measurable_zigzagPrefixLast a m)
    let e := zigzagAppendEquiv m
    have hEq : Q.map e = L.compProd κ := zigzagPinnedPrefixLaw_step hθ a b i m n
    have hM := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable (μ := Q)).mp (by rw [hEq]; infer_instance)
    have hCross : IsPositivelyAssociated (L.compProd κ) := hAssoc.compProd_of_monotone κ fun f mf hf hF ↦ by
      intro x y hxy
      simp only [κ,Kernel.comap_apply]
      exact monotone_integral_zigzagPinnedTransition hθ b n (i+m) f mf hf hF ((monotone_zigzagPrefixLast a m) hxy)
    have hFin := hCross.map e.symm.measurable (monotone_zigzagAppendEquiv_symm m)
    rw [← hEq,Measure.map_map e.symm.measurable e.measurable,e.symm_comp_self,Measure.map_id] at hFin
    exact ⟨hM,hFin⟩

end HalfSpaceKPZ.Polymer
