module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTriangleRestartPath
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceTriangleKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTransportProduct
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTriangleRecursiveKernel

/-! # The exact recursive restart law under a sampled Whittaker triangle -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw

private noncomputable abbrev noiseLaw (n : ℕ) : Measure (Fin (n+1) → Driver) :=
  Measure.pi (fun _ ↦ P)

private def restartLowerInputs (n : ℕ) (p : OYEntranceTriangle (n+1) × (Fin (n+2) → Driver)) :=
  (oyGiventalRestartTrianglePath n (oyEntranceTriangleLast p.1) (oyEntranceTrianglePrefix p.1) (Fin.tail p.2),
    p.2 0)

private theorem measurable_restartLowerInputs (n : ℕ) :
    Measurable (restartLowerInputs n) := by
  let A := OYEntranceTriangle (n+1) × (Fin (n+2) → Driver)
  have mQ : Measurable (fun p : A ↦ (oyEntranceTriangleLast p.1,
      oyEntranceTrianglePrefix p.1,Fin.tail p.2)) :=
    ((continuous_oyEntranceTriangleLast n).measurable.comp measurable_fst).prodMk
      (((continuous_oyEntranceTrianglePrefix n).measurable.comp measurable_fst).prodMk
        (Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd))
  exact ((measurable_oyGiventalRestartTrianglePath n).comp mQ).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)

private theorem map_restartFixedLowerInputs_of_lower (n : ℕ) (y : Fin (n+1) → ℝ)
    (h : ((oyGiventalTriangleKernel n y).prod (noiseLaw n)).map
        (fun p ↦ oyGiventalRestartTrianglePath n y p.1 p.2) = oyGiventalTriangleRestartKernel n y) :
    ((oyGiventalTriangleKernel n y).prod (noiseLaw (n+1))).map
        (fun p ↦ (oyGiventalRestartTrianglePath n y p.1 (Fin.tail p.2),p.2 0)) =
      (oyGiventalTriangleRestartKernel n y).prod P := by
  let R (q : OYEntranceTriangle n × (Fin (n+1) → Driver)) := oyGiventalRestartTrianglePath n y q.1 q.2
  let A (q : OYEntranceTriangle n × (Fin (n+2) → Driver)) := (R (q.1,Fin.tail q.2),q.2 0)
  have mR : Measurable R :=
    (measurable_oyGiventalRestartTrianglePath n).comp (measurable_prodMk_left (x := y))
  have mA : Measurable A := (mR.comp (measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd))).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)
  apply Measure.ext_of_lintegral
  intro f mf
  let F (q : OYEntranceTriangle n × (Fin (n+2) → Driver)) := f (A q)
  let H (w : Fin (n+1) → Path) := ∫⁻ a : Driver, f (w,a) ∂P
  have mF : Measurable F := mf.comp mA
  have mH : Measurable H := mf.lintegral_prod_right'
  rw [lintegral_map mf mA,lintegral_prod _ mF.aemeasurable,lintegral_prod _ mf.aemeasurable]
  change (∫⁻ q, (∫⁻ p, F (q,p) ∂noiseLaw (n+1)) ∂oyGiventalTriangleKernel n y) =
    ∫⁻ w, H w ∂oyGiventalTriangleRestartKernel n y
  rw [←h,lintegral_map mH mR]
  have mHR : Measurable (fun q : OYEntranceTriangle n × (Fin (n+1) → Driver) ↦ H (R q)) := mH.comp mR
  rw [lintegral_prod _ mHR.aemeasurable]
  apply lintegral_congr
  intro q
  have mFq : Measurable (fun p : Fin (n+2) → Driver ↦ F (q,p)) := mF.comp measurable_prodMk_left
  have hCons (p₀ : Driver) (p : Fin (n+1) → Driver) : F (q,Fin.cons p₀ p) = f (R (q,p),p₀) := by
    simp only [F,A,Fin.tail_cons,Fin.cons_zero]
  have mJ : Measurable (fun p : Driver × (Fin (n+1) → Driver) ↦ f (R (q,p.2),p.1)) :=
    mf.comp ((mR.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
  change (∫⁻ p, F (q,p) ∂Measure.pi (fun _ : Fin (n+2) ↦ P)) =
    ∫⁻ p, (∫⁻ a, f (R (q,p),a) ∂P) ∂noiseLaw n
  rw [lintegral_finCons P (n+1) _ mFq]
  simp_rw [hCons]
  exact lintegral_lintegral_swap mJ.aemeasurable

private theorem map_restartLowerInputs_of_lower (n : ℕ)
    (h : ∀ y : Fin (n+1) → ℝ,
      ((oyGiventalTriangleKernel n y).prod (noiseLaw n)).map
        (fun p ↦ oyGiventalRestartTrianglePath n y p.1 p.2) = oyGiventalTriangleRestartKernel n y)
    (x : Fin (n+2) → ℝ) :
    ((oyGiventalTriangleKernel (n+1) x).prod (noiseLaw (n+1))).map (restartLowerInputs n) =
      (((oyGiventalRankHiddenKernel n x).compProd (oyGiventalTriangleRestartKernel n)).snd.prod P) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  let V := oyGiventalRankHiddenKernel n x
  let L := oyGiventalTriangleKernel n
  let K := oyGiventalTriangleRestartKernel n
  let M := oyGiventalTriangleKernel (n+1) x
  let D := oyEntranceTriangleSplit n
  apply Measure.ext_of_lintegral
  intro f mf
  let F (q : OYEntranceTriangle (n+1) × (Fin (n+2) → Driver)) := f (restartLowerInputs n q)
  have mF : Measurable F := mf.comp (measurable_restartLowerInputs n)
  rw [lintegral_map mf (measurable_restartLowerInputs n),lintegral_prod _ mF.aemeasurable,
    lintegral_prod _ mf.aemeasurable]
  let I (q : (Fin (n+1) → ℝ) × OYEntranceTriangle n) (p : Fin (n+2) → Driver) :=
    f (oyGiventalRestartTrianglePath n q.1 q.2 (Fin.tail p),p 0)
  have mI : Measurable (Function.uncurry I) := mf.comp
    (((measurable_oyGiventalRestartTrianglePath n).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
        (Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd)))).prodMk
        ((measurable_pi_apply 0).comp measurable_snd))
  let G (q : (Fin (n+1) → ℝ) × OYEntranceTriangle n) := ∫⁻ p, I q p ∂noiseLaw (n+1)
  let H (w : Fin (n+1) → Path) := ∫⁻ a : Driver, f (w,a) ∂P
  have mG : Measurable G := mI.lintegral_prod_right'
  have mH : Measurable H := mf.lintegral_prod_right'
  have hG (q : OYEntranceTriangle (n+1)) :
      (∫⁻ p, F (q,p) ∂noiseLaw (n+1)) = G (D q) := by
    rw [show D q = (oyEntranceTriangleLast q,oyEntranceTrianglePrefix q) from
      rfl]
    rfl
  simp_rw [hG]
  change (∫⁻ q, G (D q) ∂M) = ∫⁻ w, H w ∂(V.compProd K).snd
  rw [←lintegral_map mG D.measurable,map_oyGiventalTriangleKernel_split n x,
    Measure.snd,lintegral_map mH measurable_snd,Measure.lintegral_compProd mG]
  have mHs : Measurable (fun q : (Fin (n+1) → ℝ) × (Fin (n+1) → Path) ↦ H q.2) :=
    mH.comp measurable_snd
  rw [Measure.lintegral_compProd mHs]
  apply lintegral_congr
  intro y
  let A (q : OYEntranceTriangle n × (Fin (n+2) → Driver)) :=
    (oyGiventalRestartTrianglePath n y q.1 (Fin.tail q.2),q.2 0)
  have mA : Measurable A :=
    ((measurable_oyGiventalRestartTrianglePath n).comp (measurable_const.prodMk
      (measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd)))).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
  have h' := lintegral_map (μ := (L y).prod (noiseLaw (n+1))) mf mA
  have m' : Measurable (fun q : OYEntranceTriangle n × (Fin (n+2) → Driver) ↦ f (A q)) := mf.comp mA
  rw [map_restartFixedLowerInputs_of_lower n y (h y),lintegral_prod _ mf.aemeasurable,
    lintegral_prod _ m'.aemeasurable] at h'
  exact h'.symm

/-- Sampling a complete Whittaker triangle and then restarting it with
independent Brownian paths gives the recursive finite path kernel. -/
theorem map_oyGiventalTriangleKernel_restart (n : ℕ) (x : Fin (n+1) → ℝ) :
    ((oyGiventalTriangleKernel n x).prod (Measure.pi (fun _ : Fin (n+1) ↦ brownianPathLaw))).map
      (fun p ↦ oyGiventalRestartTrianglePath n x p.1 p.2) =
      oyGiventalTriangleRestartKernel n x := by
  induction n with
  | zero =>
    let u : OYEntranceTriangle 0 := fun j ↦ j.elim0
    have hV : oyGiventalTriangleKernel 0 x = Measure.dirac u := by
      rw [oyGiventalTriangleKernel_apply]
      simp only [oyGiventalTriangleEnergy,oyTodaWhittakerGroundState_rankOne,neg_zero,exp_zero,div_one,
        ENNReal.ofReal_one]
      rw [show (fun _ : OYEntranceTriangle 0 ↦ (1:ℝ≥0∞)) = 1 from rfl,withDensity_one,volume_pi,
        Measure.pi_of_empty]
      congr 1
    have mR : Measurable (fun p : OYEntranceTriangle 0 × (Fin 1 → Driver) ↦ oyGiventalRestartTrianglePath 0 x p.1 p.2) :=
      (measurable_oyGiventalRestartTrianglePath 0).comp measurable_prodMk_left
    change _ = oyRankOneFiniteKernel x
    rw [hV,Measure.dirac_prod,Measure.map_map mR measurable_prodMk_left,oyRankOneFiniteKernel_apply]
    let E := MeasurableEquiv.funUnique (Fin 1) Driver
    have hE : MeasurePreserving E (Measure.pi (fun _ : Fin 1 ↦ P)) P :=
      measurePreserving_funUnique P (Fin 1)
    have mD : Measurable (oyRankOneFiniteDriver (x 0)) :=
      measurable_oyRankOneFiniteDriver.comp measurable_prodMk_left
    change _ = P.map (oyRankOneFiniteDriver (x 0))
    rw [←hE.map_eq,Measure.map_map mD E.measurable]
    rfl
  | succ n ih =>
    have h := map_restartLowerInputs_of_lower n ih x
    have mA : Measurable (oyGiventalFiniteInsertionPath n x) :=
      (measurable_oyGiventalFiniteInsertionPath n).comp (measurable_prodMk_left (x := x))
    have mC := measurable_oyGiventalClampFuture (n+1)
    change _ = (oyGiventalFiniteUpperKernel n (oyGiventalTriangleRestartKernel n)).map oyGiventalClampFuture x
    rw [Kernel.map_apply _ mC,oyGiventalFiniteUpperKernel_apply,Measure.map_map mC mA,←h,
      Measure.map_map (mC.comp mA) (measurable_restartLowerInputs n)]
    rfl

/-- The shared-noise two-row readout has the exact mixed one-step law. -/
theorem map_oyGiventalTriangleKernel_restartRows (T : ℝ≥0) (n : ℕ) (x : Fin (n+2) → ℝ) :
    ((oyGiventalTriangleKernel (n+1) x).prod (Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw))).map
      (fun p ↦ oyGiventalRestartTriangleRows T n x p.1 p.2) =
      oyGiventalMixedStep n (oyGiventalTriangleRestartKernel n) T x := by
  have h := map_restartLowerInputs_of_lower n (map_oyGiventalTriangleKernel_restart n) x
  have mA := measurable_oyGiventalInsertionEndpoint n T x
  rw [oyGiventalMixedStep_apply_eq_map,←h,Measure.map_map mA (measurable_restartLowerInputs n)]
  congr 1
  funext p
  apply Prod.ext
  · funext i
    exact oyGiventalClampFuture_of_nonneg _ i T.coe_nonneg
  · rfl

/-- Conditional on a fixed initial middle row, the two-row readout
uses its canonical finite-start kernel and a fresh upper Brownian driver. -/
theorem map_oyGiventalTriangleKernel_restartRows_fixedLower (T : ℝ≥0) (n : ℕ)
    (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    ((oyGiventalTriangleKernel n y).prod (Measure.pi (fun _ : Fin (n+2) ↦ brownianPathLaw))).map
      (fun p ↦ oyGiventalRestartTriangleRows T n x ((oyEntranceTriangleSplit n).symm (y,p.1)) p.2) =
      oyGiventalEndpointStep n (oyGiventalTriangleRestartKernel n) T (x,y) := by
  have h := map_restartFixedLowerInputs_of_lower n y (map_oyGiventalTriangleKernel_restart n y)
  let A (q : OYEntranceTriangle n × (Fin (n+2) → Driver)) :=
    (oyGiventalRestartTrianglePath n y q.1 (Fin.tail q.2),q.2 0)
  have mA : Measurable A :=
    ((measurable_oyGiventalRestartTrianglePath n).comp (measurable_const.prodMk
      (measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd)))).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
  have mE := measurable_oyGiventalInsertionEndpoint n T x
  rw [oyGiventalEndpointStep_apply,←h,Measure.map_map mE mA]
  congr 1
  funext q
  let a := (oyEntranceTriangleSplit n).symm (y,q.1)
  have ha : oyEntranceTriangleSplit n a = (y,q.1) := (oyEntranceTriangleSplit n).apply_symm_apply _
  change (oyEntranceTriangleLast a,oyEntranceTrianglePrefix a) = (y,q.1) at ha
  have hL : oyEntranceTriangleLast a = y := congrArg Prod.fst ha
  have hP : oyEntranceTrianglePrefix a = q.1 := congrArg Prod.snd ha
  change oyGiventalRestartTriangleRows T n x a q.2 =
    oyGiventalFiniteInsertionEndpoint n T x (A q)
  apply Prod.ext
  · funext i
    change oyGiventalClampFuture (oyGiventalFiniteInsertionPath n x
      (oyGiventalRestartTrianglePath n (oyEntranceTriangleLast a) (oyEntranceTrianglePrefix a)
        (Fin.tail q.2),q.2 0)) i T = _
    rw [oyGiventalClampFuture_of_nonneg _ _ T.coe_nonneg,hL,hP]
    rfl
  · funext i
    change oyGiventalRestartTrianglePath n (oyEntranceTriangleLast a) (oyEntranceTrianglePrefix a)
      (Fin.tail q.2) i T = _
    rw [hL,hP]
    rfl

end HalfSpaceKPZ.Polymer
