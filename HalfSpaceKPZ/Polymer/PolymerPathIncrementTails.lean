module

public import HalfSpaceKPZ.Polymer.PolymerPathIncrementTilt
public import HalfSpaceKPZ.Polymer.QuenchedBridgeClosed
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Transfer of endpoint free-energy tails to path increments -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- An exponential moment that is the ratio of an endpoint mass at
reindexed noise to its original value gives a two-threshold annealed bound. -/
theorem annealed_increment_le_of_exponential_ratio {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel Ω X) [IsMarkovKernel P] (f : X → ℝ) (mf : Measurable f)
    (Q : Ω → ℝ≥0∞) (mQ : Measurable Q) {η : Ω → Ω} (hη : MeasurePreserving η μ μ)
    {γ R E : ℝ} (hγ : 0 ≤ γ) (L U : ℝ≥0∞)
    (hExp : ∀ᵐ ω ∂μ, (∫⁻ z, ENNReal.ofReal (Real.exp (γ*f z)) ∂P ω) =
      ENNReal.ofReal (Real.exp E) * Q (η ω) / Q ω) :
    (μ.bind P) {z | R < f z} ≤ μ {ω | Q ω < L} + μ {ω | U < Q ω} +
      ENNReal.ofReal (Real.exp (E-γ*R)) * U / L := by
  let A : Set X := {z | R < f z}
  let D : Set Ω := {ω | Q ω < L}
  let H : Set Ω := {ω | U < Q (η ω)}
  let C := ENNReal.ofReal (Real.exp (E-γ*R)) * U / L
  have mA : MeasurableSet A := measurableSet_lt measurable_const mf
  have mD : MeasurableSet D := measurableSet_lt mQ measurable_const
  have mH : MeasurableSet H := measurableSet_lt measurable_const (mQ.comp hη.measurable)
  have hH : μ H = μ {ω | U < Q ω} :=
    hη.measure_preimage (measurableSet_lt measurable_const mQ).nullMeasurableSet
  change (μ.bind P) A ≤ μ D + μ {ω | U < Q ω} + C
  rw [← hH,Measure.bind_apply mA P.aemeasurable]
  calc
    _ ≤ ∫⁻ ω, D.indicator (fun _ ↦ (1:ℝ≥0∞)) ω + H.indicator (fun _ ↦ 1) ω + C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hExp] with ω hω
      by_cases hD : ω ∈ D
      · rw [indicator_of_mem hD]
        exact (show P ω A ≤ 1 from prob_le_one).trans
          ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
      by_cases hH' : ω ∈ H
      · rw [indicator_of_mem hH']
        exact (show P ω A ≤ 1 from prob_le_one).trans
          ((le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le))
      rw [indicator_of_notMem hD,indicator_of_notMem hH',add_zero,zero_add]
      have hL : L ≤ Q ω := le_of_not_gt hD
      have hU : Q (η ω) ≤ U := le_of_not_gt hH'
      let g (z : X) := ENNReal.ofReal (Real.exp (γ*f z))
      have mg : Measurable g := (mf.const_mul γ).exp.ennreal_ofReal
      have hR : ENNReal.ofReal (Real.exp (γ*R)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      calc
        P ω A ≤ P ω {z | ENNReal.ofReal (Real.exp (γ*R)) ≤ g z} := by
          apply measure_mono
          intro z hz
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_of_lt hz) hγ))
        _ ≤ (∫⁻ z, g z ∂P ω) / ENNReal.ofReal (Real.exp (γ*R)) :=
          meas_ge_le_lintegral_div mg.aemeasurable hR ENNReal.ofReal_ne_top
        _ ≤ C := by
          change ((∫⁻ z, ENNReal.ofReal (Real.exp (γ*f z)) ∂P ω) /
            ENNReal.ofReal (Real.exp (γ*R))) ≤ C
          rw [hω]
          have he : ENNReal.ofReal (Real.exp E) / ENNReal.ofReal (Real.exp (γ*R)) =
              ENNReal.ofReal (Real.exp (E-γ*R)) := by
            rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),← Real.exp_sub]
          calc
            _ = (ENNReal.ofReal (Real.exp E) / ENNReal.ofReal (Real.exp (γ*R))) * Q (η ω) / Q ω := by
              simp only [div_eq_mul_inv]
              ac_rfl
            _ ≤ C := by
              rw [he]
              exact ENNReal.div_le_div (by gcongr) hL
    _ = _ := by
      have hAdd : Measurable (fun ω ↦ D.indicator (fun _ ↦ (1:ℝ≥0∞)) ω +
          H.indicator (fun _ ↦ (1:ℝ≥0∞)) ω) :=
        (measurable_const.indicator mD).add (measurable_const.indicator mH)
      rw [lintegral_add_left hAdd,lintegral_add_left (f := D.indicator (fun _ ↦ (1:ℝ≥0∞)))
        (measurable_const.indicator mD),lintegral_indicator_const mD,
        lintegral_indicator_const mH,lintegral_const]
      simp


private theorem ae_quenchedBridgeScore_exp_of_mass
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {a b : SpaceTime} {n : ℕ}
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ)) (τ : Fin n → Ioo a.2 b.2)
    (hP : ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    (g : (Fin n → ℝ) → ℝ≥0∞) (mg : Measurable g) (η : (NoiseTests → ℝ) → NoiseTests → ℝ)
    (C : ℝ≥0∞)
    (hMass : ∀ᵐ ω ∂whiteNoiseLaw, (∫⁻ z, g z *
      bridgeChain (quenchedSpaceTimeKernel F ω) n a b (fun i ↦ (z i,(τ i).val))) =
        C * quenchedSpaceTimeKernel F (η ω) a b) :
    ∀ᵐ ω ∂whiteNoiseLaw, (∫⁻ f, g (fun i ↦ f (bridgeInteriorTime (τ i))) ∂P ω) =
      C * quenchedSpaceTimeKernel F (η ω) a b / quenchedSpaceTimeKernel F ω a b := by
  let eval (f : C(Icc a.2 b.2,ℝ)) (i : Fin n) := f (bridgeInteriorTime (τ i))
  have mE : Measurable eval := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  filter_upwards [hP,hMass] with ω hPω hMassω
  let K := quenchedSpaceTimeKernel F ω
  let D (z : Fin n → ℝ) :=
    bridgeChain K n a b (fun i ↦ (z i,(τ i).val))
  have mD : Measurable D :=
    (measurable_bridgeChain (measurable_quenchedSpaceTimeKernel F mF) n).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk measurable_const))))
  change (∫⁻ f, g (eval f) ∂P ω) = _
  rw [← lintegral_map mg mE]
  change (∫⁻ z, g z ∂(P ω).map eval) = _
  rw [hPω,quenchedBridgeSkeletonLaw,inhomogeneousBridgeSkeletonLaw]
  change (∫⁻ z, g z ∂volume.withDensity (fun z ↦ D z / K a b)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (mD.div_const _) mg]
  calc
    _ = ∫⁻ z, (g z * D z) * (K a b)⁻¹ := by
      apply lintegral_congr
      intro z
      change D z / K a b * g z = _
      rw [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      have hmGD : Measurable (fun z ↦ g z * D z) := mg.mul mD
      rw [lintegral_mul_const _ hmGD]
      change (∫⁻ z, g z * bridgeChain K n a b (fun i ↦ (z i,(τ i).val))) * (K a b)⁻¹ = _
      exact congrArg (· * (K a b)⁻¹) hMassω

/-- The annealed upper tail of either sign of an interior increment is
bounded by the two endpoint mass tails and the Gaussian cost of a shear. -/
theorem annealed_quenchedBridge_interior_increment_le
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) {s t : ℝ}
    (P : Kernel (NoiseTests → ℝ) C(Icc s t,ℝ)) [IsMarkovKernel P]
    (u v : Ioo s t) (huv : u < v)
    (hP : ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime ((![u,v] : Fin 2 → Ioo s t) i))) =
        quenchedBridgeSkeletonLaw F ω (x,s) (x,t) ![u.val,v.val])
    {ε γ R : ℝ} (hε : ε^2 = 1) (hγ : 0 ≤ γ) (L U : ℝ≥0∞) :
    let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x,s) (x,t)
    (whiteNoiseLaw.bind P) {f | R < ε*(f (bridgeInteriorTime v)-f (bridgeInteriorTime u))} ≤
      whiteNoiseLaw {ω | Q ω < L} + whiteNoiseLaw {ω | U < Q ω} +
        ENNReal.ofReal (Real.exp (γ^2*(v.val-u.val)/2-γ*R)) * U / L := by
  intro Q
  let τ : Fin 2 → Ioo s t := ![u,v]
  let eval (f : C(Icc s t,ℝ)) (i : Fin 2) := f (bridgeInteriorTime (τ i))
  let score (f : C(Icc s t,ℝ)) := ε*(eval f 1-eval f 0)
  let g (z : Fin 2 → ℝ) := ENNReal.ofReal (Real.exp (γ*ε*(z 1-z 0)))
  let E := bridgeIncrementTiltEnergy s u.val v.val t (γ*ε)
  let hm := (continuous_bridgeIncrementShear s u.val v.val t (γ*ε)).measurable
  let η := reindexWhiteNoise (measurePreserving_spaceShear hm)
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise (measurePreserving_spaceShear hm)
  have mQ : Measurable Q := (measurable_quenchedSpaceTimeKernel F mF).comp
    (measurable_id.prodMk (measurable_const (a := ((x,s),(x,t)))))
  have mScore : Measurable score := ((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).const_mul ε
  have mG : Measurable g := by unfold g; fun_prop
  have hτ : (Subtype.val ∘ τ) = (![u.val,v.val] : Fin 2 → ℝ) :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have hP' : ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map eval = quenchedBridgeSkeletonLaw F ω (x,s) (x,t) (Subtype.val ∘ τ) := by
    rw [hτ]
    exact hP
  have hMass : ∀ᵐ ω ∂whiteNoiseLaw, (∫⁻ z, g z *
      bridgeChain (quenchedSpaceTimeKernel F ω) 2 (x,s) (x,t) (fun i ↦ (z i,(τ i).val))) =
        ENNReal.ofReal (Real.exp E) * Q (η ω) := by
    change ∀ᵐ ω ∂whiteNoiseLaw, (∫⁻ z, g z *
      bridgeChain (quenchedSpaceTimeKernel F ω) 2 (x,s) (x,t)
        (fun i ↦ (z i,(Subtype.val ∘ τ) i))) = _
    rw [hτ]
    exact ae_bridgeTwoCut_exponential_mass F mF x u.property.1 huv v.property.2 (γ*ε)
  have hExp := ae_quenchedBridgeScore_exp_of_mass F mF (a := (x,s)) (b := (x,t))
    P τ hP' g mG η (ENNReal.ofReal (Real.exp E)) hMass
  have hExp' : ∀ᵐ ω ∂whiteNoiseLaw, (∫⁻ f, ENNReal.ofReal (Real.exp (γ*score f)) ∂P ω) =
        ENNReal.ofReal (Real.exp E) * Q (η ω) / Q ω := by
    simpa only [g,score,mul_assoc] using hExp
  have he : E ≤ γ^2*(v.val-u.val)/2 := by
    refine (bridgeIncrementTiltEnergy_le (u.property.1.trans u.property.2) (le_of_lt huv) (γ*ε)).trans_eq ?_
    rw [mul_pow,hε,mul_one]
  exact (annealed_increment_le_of_exponential_ratio whiteNoiseLaw P score mScore Q mQ hη hγ L U hExp').trans
    (by gcongr)


private theorem measure_lt_le_of_pointwise_seq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} {fN : ℕ → X → ℝ}
    (hf : ∀ x, Tendsto (fun n ↦ fN n x) atTop (𝓝 (f x))) (R : ℝ) (C : ℝ≥0∞)
    (hC : ∀ n, μ {x | R < fN n x} ≤ C) : μ {x | R < f x} ≤ C := by
  let A (n : ℕ) : Set X := {x | R < fN n x}
  let B (n : ℕ) := ⋂ (m : ℕ) (_ : n ≤ m), A m
  have hB : Monotone B := by
    intro n m hnm x hx
    simp only [B,mem_iInter] at hx ⊢
    exact fun k hmk ↦ hx k (hnm.trans hmk)
  have hs : {x | R < f x} ⊆ ⋃ n, B n := by
    intro x hx
    have he : ∀ᶠ n in atTop, R < fN n x := (hf x).eventually_const_lt hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp he
    exact mem_iUnion.mpr ⟨n,by simpa only [B,A,mem_iInter,mem_ofPred_eq] using hn⟩
  refine (measure_mono hs).trans ?_
  rw [hB.measure_iUnion]
  apply iSup_le
  intro n
  exact (measure_mono (iInter_subset_of_subset n (iInter_subset _ le_rfl))).trans (hC n)

/-- The two-sided interval endpoints are allowed in the annealed
increment estimate. Continuity passes the bound from shorter, interior intervals. -/
theorem annealed_quenchedBridge_increment_le
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) {s t : ℝ}
    (P : Kernel (NoiseTests → ℝ) C(Icc s t,ℝ)) [IsMarkovKernel P]
    (u v : Icc s t) (huv : u < v)
    (hP : ∀ a b : Ioo s t, a < b → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime ((![a,b] : Fin 2 → Ioo s t) i))) =
        quenchedBridgeSkeletonLaw F ω (x,s) (x,t) ![a.val,b.val])
    {ε γ R : ℝ} (hε : ε^2 = 1) (hγ : 0 ≤ γ) (L U : ℝ≥0∞) :
    let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x,s) (x,t)
    (whiteNoiseLaw.bind P) {f | R < ε*(f v-f u)} ≤
      whiteNoiseLaw {ω | Q ω < L} + whiteNoiseLaw {ω | U < Q ω} +
        ENNReal.ofReal (Real.exp (γ^2*(v.val-u.val)/2-γ*R)) * U / L := by
  intro Q
  let d := v.val-u.val
  have hd : 0 < d := sub_pos.mpr huv
  let a (n : ℕ) := d / (3*((n:ℝ)+1))
  have ha₀ (n : ℕ) : 0 < a n := div_pos hd (by positivity)
  have ha₁ (n : ℕ) : a n ≤ d/3 := by
    unfold a
    apply div_le_div_of_nonneg_left hd.le (by norm_num)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  let p (n : ℕ) : Ioo s t :=
    ⟨u.val+a n,lt_of_le_of_lt u.property.1 (lt_add_of_pos_right _ (ha₀ n)),
      lt_of_lt_of_le (by change u.val+a n < v.val; unfold d at ha₁; linarith [ha₁ n]) v.property.2⟩
  let q (n : ℕ) : Ioo s t :=
    ⟨v.val-a n,lt_of_le_of_lt u.property.1
      (by change u.val < v.val-a n; unfold d at ha₁; linarith [ha₁ n]),
      lt_of_lt_of_le (sub_lt_self _ (ha₀ n)) v.property.2⟩
  have hpq (n : ℕ) : p n < q n := by
    change u.val+a n < v.val-a n
    unfold d at ha₁ hd
    linarith [ha₁ n]
  have ht : Tendsto (fun n : ℕ ↦ a n) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ ↦ 3*((n:ℝ)+1)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    simpa only [a,Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hN).const_mul d
  have hp : Tendsto (fun n ↦ bridgeInteriorTime (p n)) atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    simpa only [bridgeInteriorTime,p,add_zero] using ht.const_add u.val
  have hq : Tendsto (fun n ↦ bridgeInteriorTime (q n)) atTop (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    simpa only [bridgeInteriorTime,q,sub_zero] using ht.const_sub v.val
  refine measure_lt_le_of_pointwise_seq (whiteNoiseLaw.bind P)
    (fN := fun n f ↦ ε*(f (bridgeInteriorTime (q n))-f (bridgeInteriorTime (p n))))
    (fun f ↦ ((f.continuous.continuousAt.tendsto.comp hq).sub
      (f.continuous.continuousAt.tendsto.comp hp)).const_mul ε) R _ ?_
  intro n
  refine (annealed_quenchedBridge_interior_increment_le F mF x P (p n) (q n)
    (hpq n) (hP _ _ (hpq n)) hε hγ L U).trans ?_
  have hd' : (q n).val-(p n).val ≤ v.val-u.val := by
    change v.val-a n-(u.val+a n) ≤ _
    linarith [ha₀ n]
  gcongr

end HalfSpaceKPZ.Polymer
