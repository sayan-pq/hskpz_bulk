module

public import HalfSpaceKPZ.Polymer.BrownianBridgeHermiteMidpoint
public import HalfSpaceKPZ.Probability.BrownianHardBridgeAffineScaling

/-! # Diffusive scaling of the ordered bridge midpoint -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A family of strictly ordered bridges with no lower or upper wall. -/
@[expose] def brownianOrderOnlyBridgeFamilyLaw {n : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeEndpointPair n) : Measure (BrownianBridgeFamily n) :=
  brownianAvoidingBridgeFamilyKernel σ hT (p.1,p.2,Fin.elim0,Fin.elim0)

private theorem strictAnti_rev_iff {n : ℕ} (z : Fin n → ℝ) :
    StrictAnti (fun i : Fin n ↦ z i.rev) ↔ StrictMono z := by
  constructor
  · intro h i j hij
    simpa using h (Fin.rev_lt_rev.mpr hij)
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)

/-- After common positive scaling and reversing labels, the no-wall
reference ordered family retains the same scalar midpoint law. -/
theorem brownianOrderOnlyBridgeFamilyLaw_midpoint_ge_of_scaled {m : ℕ} {T c : ℝ≥0}
    (hT : 0 < T) (hc : 0 < c) (hClock : c^2*T = 4) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) (d b : ℝ) :
    let p (i : Fin (m+1)) := σ*(x i.rev/(c:ℝ)+d)
    brownianOrderOnlyBridgeFamilyLaw σ hT (p,p) {f | σ*(b/(c:ℝ)+d) ≤ f 0 (T/2)} =
      brownianOrderedBridgeMidpointLaw x x {z | b ≤ configurationMaximum z} := by
  intro p
  let Ω := BrownianBridgeFamily (m+1)
  let μ := Measure.pi fun _ : Fin (m+1) ↦ brownianPathLaw
  let S (w : Ω) (i : Fin (m+1)) := scaledBrownianPath c (w i.rev)
  let X (w : Ω) (i : Fin (m+1)) := brownianBridgePath 4 (x i) (x i) (w i)
  let F (w : Ω) (i : Fin (m+1)) := σ • brownianBridgePath T (p i/σ) (p i/σ) (w i)
  let A := brownianBridgeChamberSurvival 4 x x
  let B : Set Ω := brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0)
  let V : Set Ω := {f | σ*(b/(c:ℝ)+d) ≤ f 0 (T/2)}
  let W : Set (Fin (m+1) → ℝ) := {z | b ≤ configurationMaximum z}
  have mB : MeasurableSet B := measurableSet_brownianBridgeBandEvent T _ _
  have mV : MeasurableSet V := measurableSet_le measurable_const ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))
  have mW : MeasurableSet W := measurableSet_le measurable_const (measurable_configurationMaximum m)
  have mX : Measurable (fun w (i : Fin (m+1)) ↦ X w i 2) := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval 2).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply i))
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
  have mS : Measurable S := Measurable.of_eval fun i ↦
    (measurable_scaledBrownianPath c).comp (measurable_pi_apply i.rev)
  have hS : μ.map S = μ := by
    let P (w : Ω) (i : Fin (m+1)) := w i.rev
    let G (w : Ω) (i : Fin (m+1)) := scaledBrownianPath c (w i)
    have hP : MeasurePreserving P μ μ := by
      have hp := measurePreserving_piCongrLeft (fun _ : Fin (m+1) ↦ brownianPathLaw) Fin.revPerm
      have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+1) ↦ C(ℝ≥0,ℝ)) Fin.revPerm : Ω → Ω) = P := by
        funext w i
        simpa only [P,Fin.revPerm_apply,Fin.rev_rev] using
          (MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin (m+1) ↦ C(ℝ≥0,ℝ)) w i.rev)
      exact he ▸ hp
    have mG : Measurable G := Measurable.of_eval fun i ↦
      (measurable_scaledBrownianPath c).comp (measurable_pi_apply i)
    change μ.map (G ∘ P) = μ
    rw [← Measure.map_map mG hP.measurable,hP.map_eq]
    unfold G μ
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_scaledBrownianPath c).aemeasurable),
      (hasLaw_scaledBrownianPath hc).map_eq]
  have hc' : 0 < (c:ℝ) := hc
  have hF (w : Ω) (i : Fin (m+1)) (u : ℝ≥0) :
      F (S w) i u = σ*(X w i.rev (c^2*u)/(c:ℝ)+d) := by
    have hs := scaledAffineBridgePath_brownianBridgePath hc hT (x i.rev) (x i.rev) d 0 (w i.rev)
    rw [hClock,zero_mul,add_zero] at hs
    have hp : p i/σ = x i.rev/(c:ℝ)+d := mul_div_cancel_left₀ _ hσ.ne'
    change σ*(brownianBridgePath T (p i/σ) (p i/σ) (scaledBrownianPath c (w i.rev))) u = _
    rw [hp,← hs]
    simp [scaledAffineBridgePath,X,div_eq_mul_inv,mul_comm]
  have hClockHalf : c^2*(T/2) = 2 := by
    rw [← mul_div_assoc,hClock]
    exact (div_eq_iff (by norm_num : (2:ℝ≥0) ≠ 0)).mpr (by norm_num)
  have hB : (F ∘ S) ⁻¹' B = A := by
    ext w
    change (F (S w) ∈ B) ↔ _
    have hOrder (u : ℝ≥0) : StrictAnti (fun i ↦ F (S w) i u) ↔
        StrictMono (fun i ↦ X w i (c^2*u)) := by
      simp_rw [hF]
      rw [← strictAnti_rev_iff]
      exact ⟨fun h i j hij ↦ (div_lt_div_iff_of_pos_right hc').mp
          (lt_of_add_lt_add_right ((mul_lt_mul_iff_of_pos_left hσ).mp (h hij))),
        fun h i j hij ↦ mul_lt_mul_of_pos_left
          (add_lt_add_left ((div_lt_div_iff_of_pos_right hc').mpr (h hij)) _) hσ⟩
    have hb : F (S w) ∈ B ↔ ∀ u ≤ T, StrictAnti (fun i ↦ F (S w) i u) := by
      simp [B,brownianBridgeBandEvent,StrictAnti]
      exact ⟨fun h u hu i j hij ↦ h i j hij u hu, fun h i j hij u hu ↦ h u hu hij⟩
    rw [hb]
    change (∀ u ≤ T, StrictAnti (fun i ↦ F (S w) i u)) ↔ ∀ s ≤ 4, StrictMono (fun i ↦ X w i s)
    constructor
    · intro h s hs
      have hu : s/c^2 ≤ T := (div_le_iff₀ (pow_pos hc 2)).mpr (by rwa [mul_comm, hClock])
      have hArg : c^2*(s/c^2) = s := by rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
      simpa only [hArg] using (hOrder (s/c^2)).mp (h (s/c^2) hu)
    · intro h u hu
      exact (hOrder u).mpr (h _ (hClock ▸ mul_le_mul_of_nonneg_left hu (pow_nonneg hc.le 2)))
  have hPos : 0 < μ A := by
    have h := brownianBridgeChamberSurvivalProbability_pos (by norm_num : (0:ℝ≥0) < 4) x x hx hx
    change 0 < (μ A).toReal at h
    exact ENNReal.toReal_pos_iff.mp h |>.1
  have hV (w : Ω) (hw : w ∈ A) : F (S w) ∈ V ↔ (fun i ↦ X w i 2) ∈ W := by
    have ho : StrictMono (fun i ↦ X w i 2) := hw 2 (by norm_num)
    have hm : configurationMaximum (fun i ↦ X w i 2) = X w (Fin.last m) 2 :=
      configurationMaximum_eq_of_ge _ _ fun i ↦ ho.monotone (Fin.le_last i)
    change σ*(b/(c:ℝ)+d) ≤ F (S w) 0 (T/2) ↔ b ≤ configurationMaximum (fun i ↦ X w i 2)
    rw [hF,hClockHalf,Fin.rev_zero,hm,mul_le_mul_iff_of_pos_left hσ,add_le_add_iff_right,
      div_le_div_iff_of_pos_right hc']
  have hμ (D : Set Ω) (mD : MeasurableSet D) : (μ.map F) D = μ ((F ∘ S) ⁻¹' D) := by
    rw [← hS,Measure.map_map mF mS,hS,← Measure.map_map mF mS,Measure.map_apply mF mD,
      Measure.map_apply mS (mF mD)]
    rfl
  have hMB : (μ.map F) B = μ A := by rw [hμ B mB,hB]
  unfold brownianOrderOnlyBridgeFamilyLaw
  change brownianAvoidingBridgeFamilyLaw σ hT (p,p,Fin.elim0,Fin.elim0) V = _
  unfold brownianAvoidingBridgeFamilyLaw
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change (if (μ.map F) B = 0 then μ.map F else ((μ.map F) B)⁻¹ • (μ.map F).restrict B) V = _
  rw [ite_eq_right (hMB.trans_ne hPos.ne')]
  rw [smul_apply,Measure.restrict_apply mV,hMB,hμ _ (mV.inter mB)]
  unfold brownianOrderedBridgeMidpointLaw
  rw [Measure.map_apply mX mW,ProbabilityTheory.cond_apply (measurableSet_brownianBridgeChamberSurvival (by norm_num) _ _)]
  have he : (F ∘ S) ⁻¹' (V ∩ B) = A ∩ (fun w i ↦ X w i 2) ⁻¹' W := by
    rw [preimage_inter,hB,Set.inter_comm A]
    ext w
    exact and_congr_left fun hw ↦ hV w hw
  rw [he]
  rfl

end HalfSpaceKPZ.Polymer
