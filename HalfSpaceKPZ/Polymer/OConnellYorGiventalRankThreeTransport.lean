module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeWindow

/-! # Two successive one-sided Brownian transformations -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Paths := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw
private abbrev ObservedPair := (Fin 2 → Paths) × ℝ

private def rawStopped (T : ℝ≥0) (a : ℝ) (p : Driver) : Paths :=
  oyPathWindowStop T (oyBrownianStartedPath a p)

private theorem measurable_rawStopped (T : ℝ≥0) (a : ℝ) : Measurable (rawStopped T a) :=
  (measurable_oyPathWindowStop T).comp (measurable_oyBrownianStartedPath a)

private def rawPair (T : ℝ≥0) (a b : ℝ) (p : Driver × Driver) : Fin 2 → Paths :=
  ![rawStopped T a p.1,rawStopped T b p.2]

private theorem measurable_rawPair (T : ℝ≥0) (a b : ℝ) : Measurable (rawPair T a b) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_rawStopped T a).comp measurable_fst
  · exact (measurable_rawStopped T b).comp measurable_snd

private def startPair (T : ℝ≥0) (a b : ℝ) (z : ℝ) (p : Driver × Driver) : ObservedPair :=
  oyGiventalPairWindow T a b (oyBrownianStartedPath a p.1) (oyBrownianStartedPath z p.2)

private theorem measurable_startPair (T : ℝ≥0) (a b : ℝ) :
    Measurable (fun q : ℝ × (Driver × Driver) ↦ startPair T a b q.1 q.2) :=
  (measurable_oyGiventalPairWindow T a b).comp
    (((measurable_oyBrownianStartedPath a).comp measurable_snd.fst).prodMk
      (measurable_oyBrownianStartedPath_joint.comp (measurable_fst.prodMk measurable_snd.snd)))

private theorem lintegral_startPair_right {T : ℝ≥0} (hT : 0 < T) (a b : ℝ)
    (f : ObservedPair → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z : ℝ, oyGiventalRightLink a z * ∫⁻ p, f (startPair T a b z p) ∂P.prod P) =
      ∫⁻ p, (∫⁻ y : ℝ, oyGiventalRightLink (rawStopped T a p.1 T) y *
        f (rawPair T a b p,y)) ∂P.prod P := by
  have hPair (p : Driver × Driver) : (fun i ↦ oyPathWindowStop T (oyRankTwoFreeRows ![a,b] p i)) =
      rawPair T a b p := by
    funext i
    fin_cases i <;> rfl
  have h := lintegral_oyGiventalPairWindow_right hT a b f mf
  have hEnd (p : Driver) : rawStopped T a p T = oyBrownianStartedPath a p T :=
    oyPathWindowStop_apply_of_mem T _ ⟨T.coe_nonneg,le_rfl⟩
  simp_rw [hEnd]
  simpa only [hPair,startPair,P] using h

private theorem lintegral_permute_pair_windows
    (G : (ℝ × Driver) × ((Driver × Driver) × ℝ) → ℝ≥0∞) (mG : Measurable G) :
    (∫⁻ b : ℝ, ∫⁻ p₂, ∫⁻ p₀₁, ∫⁻ y₀ : ℝ, G ((b,p₂),(p₀₁,y₀)) ∂volume ∂P.prod P ∂P) =
      ∫⁻ p₀, ∫⁻ y₀ : ℝ, ∫⁻ b : ℝ, ∫⁻ p₁₂, G ((b,p₁₂.2),((p₀,p₁₂.1),y₀))
        ∂P.prod P ∂volume ∂volume ∂P := by
  let A := ℝ × Driver
  let B := Driver × Driver
  let V : Measure ℝ := volume
  have hA : Measurable (fun p : A ↦ ∫⁻ q : B, (∫⁻ y : ℝ, G (p,(q,y))) ∂P.prod P) :=
    (show Measurable (fun q : (A × B) × ℝ ↦ G (q.1.1,(q.1.2,q.2))) from
      mG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'.lintegral_prod_right'
  have hB (p : A) : Measurable (fun q : B × ℝ ↦ G (p,q)) := mG.comp measurable_prodMk_left
  have hC (q : B × ℝ) : Measurable (fun p : A ↦ G (p,q)) := mG.comp measurable_prodMk_right
  have hD : Measurable (fun q : B × ℝ ↦ ∫⁻ p : A, G (p,q) ∂V.prod P) :=
    (mG.comp measurable_swap).lintegral_prod_right'
  have eA :
      (∫⁻ b : ℝ, ∫⁻ p₂ : Driver, ∫⁻ p₀₁ : B, (∫⁻ y₀ : ℝ, G ((b,p₂),(p₀₁,y₀)))
        ∂P.prod P ∂P ∂V) =
        ∫⁻ p : A, (∫⁻ q : B, (∫⁻ y : ℝ, G (p,(q,y))) ∂P.prod P) ∂V.prod P :=
    lintegral_lintegral hA.aemeasurable
  have eB (p : A) :
      (∫⁻ q : B, (∫⁻ y : ℝ, G (p,(q,y))) ∂P.prod P) =
        ∫⁻ q : B × ℝ, G (p,q) ∂(P.prod P).prod V :=
    lintegral_lintegral (hB p).aemeasurable
  have eC :
      (∫⁻ p : A, ∫⁻ q : B × ℝ, G (p,q) ∂(P.prod P).prod V ∂V.prod P) =
        ∫⁻ q : B × ℝ, (∫⁻ p : A, G (p,q) ∂V.prod P) ∂(P.prod P).prod V :=
    lintegral_lintegral_swap mG.aemeasurable
  have eD :
      (∫⁻ q : B × ℝ, (∫⁻ p : A, G (p,q) ∂V.prod P) ∂(P.prod P).prod V) =
        ∫⁻ q : B, (∫⁻ y : ℝ, ∫⁻ p : A, G (p,(q,y)) ∂V.prod P) ∂P.prod P :=
    lintegral_prod _ hD.aemeasurable
  change (∫⁻ b : ℝ, ∫⁻ p₂ : Driver, ∫⁻ p₀₁ : B, (∫⁻ y₀ : ℝ, G ((b,p₂),(p₀₁,y₀)))
    ∂P.prod P ∂P ∂V) = _
  rw [eA]
  simp_rw [eB]
  rw [eC,eD]
  have hExpand (q : B) : (∫⁻ y : ℝ, ∫⁻ p : A, G (p,(q,y)) ∂V.prod P) =
      ∫⁻ y : ℝ, ∫⁻ b : ℝ, ∫⁻ p₂, G ((b,p₂),(q,y)) ∂P := by
    exact lintegral_congr fun y ↦ lintegral_prod _ (hC (q,y)).aemeasurable
  simp_rw [hExpand]
  have m' : Measurable (fun q : B ↦ ∫⁻ y : ℝ, ∫⁻ b : ℝ, ∫⁻ p₂, G ((b,p₂),(q,y)) ∂P) :=
    (show Measurable (fun q : ((B × ℝ) × ℝ) × Driver ↦
      G ((q.1.2,q.2),q.1.1)) from mG.comp
      ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)).lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
  rw [lintegral_prod _ m'.aemeasurable]
  apply lintegral_congr
  intro p₀
  have mY : Measurable (fun q : (Driver × ℝ) × (ℝ × Driver) ↦
      G (q.2,((p₀,q.1.1),q.1.2))) := mG.comp (measurable_snd.prodMk
        ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_fst.snd))
  have mYi : Measurable (fun q : Driver × ℝ ↦
      ∫⁻ r : A, G (r,((p₀,q.1),q.2)) ∂V.prod P) := mY.lintegral_prod_right'
  have hY :
      (∫⁻ p₁ : Driver, ∫⁻ y : ℝ, ∫⁻ r : A, G (r,((p₀,p₁),y)) ∂V.prod P ∂V ∂P) =
        ∫⁻ y : ℝ, ∫⁻ p₁ : Driver, ∫⁻ r : A, G (r,((p₀,p₁),y)) ∂V.prod P ∂P ∂V :=
    lintegral_lintegral_swap mYi.aemeasurable
  have hInt (p₁ : Driver) (y : ℝ) :
      (∫⁻ b : ℝ, ∫⁻ p₂, G ((b,p₂),((p₀,p₁),y)) ∂P) =
      ∫⁻ p : ℝ × Driver, G (p,((p₀,p₁),y)) ∂V.prod P :=
    lintegral_lintegral (hC _).aemeasurable
  simp_rw [hInt]
  rw [hY]
  apply lintegral_congr
  intro y
  have eInt :
      (∫⁻ p₁ : Driver, ∫⁻ p : A, G (p,((p₀,p₁),y)) ∂V.prod P ∂P) =
      ∫⁻ p₁ : Driver, ∫⁻ b : ℝ, ∫⁻ p₂, G ((b,p₂),((p₀,p₁),y)) ∂P ∂V ∂P :=
    lintegral_congr fun p₁ ↦ (hInt p₁ y).symm
  rw [eInt]
  have mB' : Measurable (fun q : (Driver × ℝ) × Driver ↦
      G ((q.1.2,q.2),((p₀,q.1.1),y))) :=
    mG.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk
      ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_const))
  have mBI : Measurable (fun q : Driver × ℝ ↦ ∫⁻ p₂,
      G ((q.2,p₂),((p₀,q.1),y)) ∂P) := mB'.lintegral_prod_right'
  have hB' :
      (∫⁻ p₁ : Driver, ∫⁻ b : ℝ, ∫⁻ p₂, G ((b,p₂),((p₀,p₁),y)) ∂P ∂V ∂P) =
        ∫⁻ b : ℝ, ∫⁻ p₁ : Driver, ∫⁻ p₂, G ((b,p₂),((p₀,p₁),y)) ∂P ∂P ∂V :=
    lintegral_lintegral_swap mBI.aemeasurable
  rw [hB']
  apply lintegral_congr
  intro b
  have mBB : Measurable (fun q : Driver × Driver ↦ G ((b,q.2),((p₀,q.1),y))) :=
    mG.comp ((measurable_const.prodMk measurable_snd).prodMk
      ((measurable_const.prodMk measurable_fst).prodMk measurable_const))
  exact lintegral_lintegral mBB.aemeasurable

/-- The two ordered adjacent changes of variables leave three independent
Brownian paths and the two terminal right links. -/
theorem lintegral_oyGiventalThreeWindow_right {T : ℝ≥0} (hT : 0 < T) (x : Fin 3 → ℝ)
    (f : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ b : ℝ, oyGiventalRightLink (x 1) b *
      (∫⁻ p₂ : C(ℝ≥0,ℝ), ∫⁻ a : ℝ, oyGiventalRightLink (x 0) a *
        ∫⁻ p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ), f (oyGiventalThreeWindow T x
          (oyBrownianStartedPath (x 0) p.1) ![oyBrownianStartedPath a p.2,oyBrownianStartedPath b p₂])
          ∂brownianPathLaw.prod brownianPathLaw ∂volume ∂brownianPathLaw)) =
      ∫⁻ p₀ : C(ℝ≥0,ℝ), ∫⁻ y₀ : ℝ, oyGiventalRightLink (oyPathWindowStop T
        (oyBrownianStartedPath (x 0) p₀) T) y₀ *
        (∫⁻ p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ), (∫⁻ y₁ : ℝ, oyGiventalRightLink
          (oyPathWindowStop T (oyBrownianStartedPath (x 1) p.1) T) y₁ *
          f (![oyPathWindowStop T (oyBrownianStartedPath (x 0) p₀),
            oyPathWindowStop T (oyBrownianStartedPath (x 1) p.1),
            oyPathWindowStop T (oyBrownianStartedPath (x 2) p.2)],![y₀,y₁]))
            ∂brownianPathLaw.prod brownianPathLaw) ∂volume ∂brownianPathLaw := by
  let F (b : ℝ) (p₂ : Driver) (A : ObservedPair) :=
    f (oyGiventalJoinPair (A.1 0) A.2 (oyGiventalPairWindow T (x 1) (x 2)
      (A.1 1) (oyBrownianStartedPath b p₂)))
  have mF : Measurable (fun q : (ℝ × Driver) × ObservedPair ↦ F q.1.1 q.1.2 q.2) := by
    have mArgs : Measurable (fun q : (ℝ × Driver) × ObservedPair ↦
        (q.2.1 1, oyBrownianStartedPath q.1.1 q.1.2)) :=
      ((measurable_pi_apply 1).comp measurable_snd.fst).prodMk
        (measurable_oyBrownianStartedPath_joint.comp measurable_fst)
    have mP : Measurable (fun q : (ℝ × Driver) × ObservedPair ↦
        oyGiventalPairWindow T (x 1) (x 2) (q.2.1 1) (oyBrownianStartedPath q.1.1 q.1.2)) :=
      (measurable_oyGiventalPairWindow T (x 1) (x 2)).comp mArgs
    exact mf.comp (measurable_oyGiventalJoinPair.comp
      (((measurable_pi_apply 0).comp measurable_snd.fst).prodMk (measurable_snd.snd.prodMk mP)))
  let R₀ := rawStopped T (x 0)
  let R₁ := rawStopped T (x 1)
  let K (q : (ℝ × Driver) × ((Driver × Driver) × ℝ)) :=
    oyGiventalRightLink (x 1) q.1.1 *
      (oyGiventalRightLink (R₀ q.2.1.1 T) q.2.2 *
        F q.1.1 q.1.2 (rawPair T (x 0) (x 1) q.2.1,q.2.2))
  have mK : Measurable K :=
    (measurable_oyGiventalRightLink.comp (measurable_const.prodMk measurable_fst.fst)).mul
      ((measurable_oyGiventalRightLink.comp
        (((ContinuousMap.measurable_eval _).comp ((measurable_rawStopped T (x 0)).comp
          measurable_snd.fst.fst)).prodMk measurable_snd.snd)).mul
        (mF.comp (measurable_fst.prodMk (((measurable_rawPair T (x 0) (x 1)).comp
          measurable_snd.fst).prodMk measurable_snd.snd))))
  have hL (b : ℝ) (p₂ : Driver) :
      (∫⁻ a : ℝ, oyGiventalRightLink (x 0) a *
        ∫⁻ p, F b p₂ (startPair T (x 0) (x 1) a p) ∂P.prod P) =
        ∫⁻ p, (∫⁻ y₀ : ℝ, oyGiventalRightLink (R₀ p.1 T) y₀ *
          F b p₂ (rawPair T (x 0) (x 1) p,y₀)) ∂P.prod P :=
    lintegral_startPair_right hT (x 0) (x 1) (F b p₂)
      (mF.comp (measurable_prodMk_left (x := (b,p₂))))
  change (∫⁻ b : ℝ, oyGiventalRightLink (x 1) b * (∫⁻ p₂, ∫⁻ a : ℝ,
    oyGiventalRightLink (x 0) a * ∫⁻ p, F b p₂ (startPair T (x 0) (x 1) a p) ∂P.prod P
    ∂volume ∂P)) = _
  simp_rw [hL]
  calc
    _ = (∫⁻ b : ℝ, ∫⁻ p₂, ∫⁻ p, ∫⁻ y₀ : ℝ, K ((b,p₂),(p,y₀)) ∂volume ∂P.prod P ∂P) := by
      apply lintegral_congr
      intro b
      let G (q : Driver × ((Driver × Driver) × ℝ)) :=
        oyGiventalRightLink (R₀ q.2.1.1 T) q.2.2 * F b q.1 (rawPair T (x 0) (x 1) q.2.1,q.2.2)
      have mG : Measurable G :=
        (measurable_oyGiventalRightLink.comp
          (((ContinuousMap.measurable_eval _).comp ((measurable_rawStopped T (x 0)).comp
            measurable_snd.fst.fst)).prodMk measurable_snd.snd)).mul
          (mF.comp ((measurable_const.prodMk measurable_fst).prodMk
            (((measurable_rawPair T (x 0) (x 1)).comp measurable_snd.fst).prodMk measurable_snd.snd)))
      change oyGiventalRightLink (x 1) b *
        (∫⁻ p₂, ∫⁻ p, ∫⁻ y : ℝ, G (p₂,(p,y)) ∂volume ∂P.prod P ∂P) =
        ∫⁻ p₂, ∫⁻ p, ∫⁻ y : ℝ, oyGiventalRightLink (x 1) b * G (p₂,(p,y))
          ∂volume ∂P.prod P ∂P
      have mG' : Measurable (fun q : (Driver × (Driver × Driver)) × ℝ ↦
          G (q.1.1,(q.1.2,q.2))) := mG.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
      have h₀ : Measurable (fun p₂ : Driver ↦ ∫⁻ p, ∫⁻ y : ℝ, G (p₂,(p,y))
          ∂volume ∂P.prod P) := mG'.lintegral_prod_right'.lintegral_prod_right'
      rw [←lintegral_const_mul _ h₀]
      apply lintegral_congr
      intro p₂
      have m : Measurable (fun q : (Driver × Driver) × ℝ ↦ G (p₂,q)) :=
        mG.comp measurable_prodMk_left
      have h₁ : Measurable (fun p : Driver × Driver ↦ ∫⁻ y : ℝ, G (p₂,(p,y))) :=
        m.lintegral_prod_right'
      rw [←lintegral_const_mul _ h₁]
      apply lintegral_congr
      intro p
      have h₂ : Measurable (fun y : ℝ ↦ G (p₂,(p,y))) := m.comp measurable_prodMk_left
      exact (lintegral_const_mul _ h₂).symm
    _ = (∫⁻ p₀, ∫⁻ y₀ : ℝ, ∫⁻ b : ℝ, ∫⁻ p, K ((b,p.2),((p₀,p.1),y₀))
      ∂P.prod P ∂volume ∂volume ∂P) := lintegral_permute_pair_windows K mK
    _ = _ := by
      apply lintegral_congr
      intro p₀
      apply lintegral_congr
      intro y₀
      let f' (B : ObservedPair) := f (oyGiventalJoinPair (R₀ p₀) y₀ B)
      have mf' : Measurable f' := mf.comp
        (measurable_oyGiventalJoinPair.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
      let G (q : ℝ × (Driver × Driver)) := f' (startPair T (x 1) (x 2) q.1 q.2)
      have mG : Measurable G := mf'.comp (measurable_startPair T (x 1) (x 2))
      have hK (b : ℝ) (p : Driver × Driver) :
          K ((b,p.2),((p₀,p.1),y₀)) =
            oyGiventalRightLink (R₀ p₀ T) y₀ * (oyGiventalRightLink (x 1) b * G (b,p)) := by
        have h : oyGiventalPairWindow T (x 1) (x 2) (R₁ p.1) (oyBrownianStartedPath b p.2) =
            startPair T (x 1) (x 2) b p := oyGiventalPairWindow_stop_fresh T _ _ _ _
        change oyGiventalRightLink (x 1) b * (oyGiventalRightLink (R₀ p₀ T) y₀ *
          f (oyGiventalJoinPair (R₀ p₀) y₀
            (oyGiventalPairWindow T (x 1) (x 2) (R₁ p.1) (oyBrownianStartedPath b p.2)))) = _
        rw [h,mul_left_comm]
      simp_rw [hK]
      have m' (b : ℝ) : Measurable (fun p : Driver × Driver ↦
          oyGiventalRightLink (x 1) b * G (b,p)) :=
        measurable_const.mul (mG.comp measurable_prodMk_left)
      simp_rw [lintegral_const_mul _ (m' _)]
      have m'' : Measurable (fun b : ℝ ↦ ∫⁻ p, oyGiventalRightLink (x 1) b * G (b,p)
          ∂P.prod P) :=
        ((measurable_oyGiventalRightLink.comp (measurable_const.prodMk measurable_fst)).mul
          mG).lintegral_prod_right'
      rw [lintegral_const_mul _ m'']
      congr 1
      have hW (b : ℝ) :
          (∫⁻ p, oyGiventalRightLink (x 1) b * G (b,p) ∂P.prod P) =
            oyGiventalRightLink (x 1) b * ∫⁻ p, G (b,p) ∂P.prod P :=
        lintegral_const_mul _ (mG.comp measurable_prodMk_left)
      simp_rw [hW]
      exact lintegral_startPair_right hT (x 1) (x 2) f' mf'

end HalfSpaceKPZ.Polymer
