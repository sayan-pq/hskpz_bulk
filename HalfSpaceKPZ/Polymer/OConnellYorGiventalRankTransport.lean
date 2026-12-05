module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTransportProduct

/-! # Finite-start Brownian right-link transport at every width -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Each initial lower coordinate is paired with its Brownian driver. -/
@[expose] def oyGiventalLowerBrownian {n : ℕ} (q : Fin n → ℝ × C(ℝ≥0,ℝ)) (i : Fin n) : C(ℝ,ℝ) :=
  oyBrownianStartedPath (q i).1 (q i).2

theorem measurable_oyGiventalLowerBrownian (n : ℕ) : Measurable (oyGiventalLowerBrownian (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_oyBrownianStartedPath_joint.comp (measurable_pi_apply i)

@[expose] def oyGiventalInitialRightLinks {n : ℕ} (x : Fin (n+1) → ℝ)
    (q : Fin n → ℝ × C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  ∏ i : Fin n, oyGiventalRightLink (x i.castSucc) (q i).1

theorem measurable_oyGiventalInitialRightLinks {n : ℕ} (x : Fin (n+1) → ℝ) :
    Measurable (oyGiventalInitialRightLinks x) :=
  Finset.measurable_prod _ fun i _ ↦ measurable_oyGiventalRightLink.comp
    (measurable_const.prodMk (measurable_fst.comp (measurable_pi_apply i)))

@[expose] def oyGiventalTerminalRightLinks {n : ℕ} (T : ℝ≥0) (x : Fin (n+1) → ℝ)
    (q : Fin n → C(ℝ≥0,ℝ) × ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, oyGiventalRightLink (oyBrownianStartedPath (x i.castSucc) (q i).1 T) (q i).2

theorem measurable_oyGiventalTerminalRightLinks {n : ℕ} (T : ℝ≥0) (x : Fin (n+1) → ℝ) :
    Measurable (oyGiventalTerminalRightLinks T x) :=
  Finset.measurable_prod _ fun i _ ↦ measurable_oyGiventalRightLink.comp
    ((((ContinuousMap.measurable_eval (T:ℝ)).comp (measurable_oyBrownianStartedPath _)).comp
      (measurable_fst.comp (measurable_pi_apply i))).prodMk (measurable_snd.comp (measurable_pi_apply i)))

/-- In the output pairing, each of the first upper drivers is paired
with the corresponding terminal lower location. The last driver is
independent and has no corresponding lower location. -/
@[expose] def oyGiventalRawObservation {n : ℕ} (T : ℝ≥0) (x : Fin (n+1) → ℝ)
    (q : Fin n → C(ℝ≥0,ℝ) × ℝ) (p : C(ℝ≥0,ℝ)) :
    (Fin (n+1) → C(ℝ,ℝ)) × (Fin n → ℝ) :=
  (fun i ↦ oyPathWindowStop T (oyBrownianStartedPath (x i) (Fin.snoc (α := fun _ : Fin (n+1) ↦ C(ℝ≥0,ℝ)) (fun j ↦ (q j).1) p i)),
    fun i ↦ (q i).2)

theorem measurable_oyGiventalRawObservation {n : ℕ} (T : ℝ≥0) (x : Fin (n+1) → ℝ) :
    Measurable (fun q : (Fin n → C(ℝ≥0,ℝ) × ℝ) × C(ℝ≥0,ℝ) ↦ oyGiventalRawObservation T x q.1 q.2) := by
  have m (i : Fin (n+1)) : Measurable (fun q : (Fin n → C(ℝ≥0,ℝ) × ℝ) × C(ℝ≥0,ℝ) ↦
      Fin.snoc (α := fun _ : Fin (n+1) ↦ C(ℝ≥0,ℝ)) (fun j ↦ (q.1 j).1) q.2 i) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using (measurable_snd : Measurable
        (Prod.snd : (Fin n → C(ℝ≥0,ℝ) × ℝ) × C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)))
    · have m' : Measurable (fun q : (Fin n → C(ℝ≥0,ℝ) × ℝ) × C(ℝ≥0,ℝ) ↦ (q.1 j).1) :=
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
      simpa only [Fin.snoc_castSucc] using m'
  exact (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
    ((measurable_oyBrownianStartedPath (x i)).comp (m i))).prodMk (Measurable.of_eval fun i ↦
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))

theorem oyGiventalInitialRightLinks_cons {n : ℕ} (x : Fin (n+2) → ℝ) (a : ℝ × C(ℝ≥0,ℝ))
    (q : Fin n → ℝ × C(ℝ≥0,ℝ)) :
    oyGiventalInitialRightLinks x (Fin.cons a q) =
      oyGiventalRightLink (x 0) a.1 * oyGiventalInitialRightLinks (Fin.tail x) q := by
  unfold oyGiventalInitialRightLinks
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_succ,Fin.tail]

theorem oyGiventalTerminalRightLinks_cons {n : ℕ} (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (a : C(ℝ≥0,ℝ) × ℝ) (q : Fin n → C(ℝ≥0,ℝ) × ℝ) :
    oyGiventalTerminalRightLinks T x (Fin.cons a q) =
      oyGiventalRightLink (oyBrownianStartedPath (x 0) a.1 T) a.2 *
        oyGiventalTerminalRightLinks T (Fin.tail x) q := by
  unfold oyGiventalTerminalRightLinks
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_succ,Fin.tail]

theorem oyGiventalRawObservation_cons {n : ℕ} (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (a : C(ℝ≥0,ℝ) × ℝ) (q : Fin n → C(ℝ≥0,ℝ) × ℝ) (p : C(ℝ≥0,ℝ)) :
    oyGiventalRawObservation T x (Fin.cons a q) p =
      oyGiventalJoinWindow n (oyPathWindowStop T (oyBrownianStartedPath (x 0) a.1)) a.2
        (oyGiventalRawObservation T (Fin.tail x) q p) := by
  have h (j : Fin (n+1)) : ((Fin.cons a q : Fin (n+1) → C(ℝ≥0,ℝ) × ℝ) j).1 =
      (Fin.cons a.1 (fun i ↦ (q i).1) : Fin (n+1) → C(ℝ≥0,ℝ)) j :=
    Fin.cases rfl (fun _ ↦ rfl) j
  unfold oyGiventalRawObservation oyGiventalJoinWindow
  simp_rw [h,←Fin.cons_snoc_eq_snoc_cons]
  apply Prod.ext
  · funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  · funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

private abbrev Driver := C(ℝ≥0,ℝ)
private abbrev Path := C(ℝ,ℝ)
private noncomputable abbrev P : Measure Driver := brownianPathLaw
private noncomputable abbrev Source (n : ℕ) :=
  Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).prod P)
private noncomputable abbrev Target (n : ℕ) :=
  Measure.pi (fun _ : Fin n ↦ P.prod (volume : Measure ℝ))

private def insertRead (T : ℝ≥0) (n : ℕ) (x : Fin (n+1) → ℝ)
    (p : Driver) (q : Fin n → ℝ × Driver) :=
  oyGiventalStoppedInsertion T n x (oyBrownianStartedPath (x 0) p) (oyGiventalLowerBrownian q)

private theorem measurable_insertRead (T : ℝ≥0) (n : ℕ) (x : Fin (n+1) → ℝ) :
    Measurable (fun q : Driver × (Fin n → ℝ × Driver) ↦ insertRead T n x q.1 q.2) :=
  (measurable_oyGiventalStoppedInsertion T n x).comp
    (((measurable_oyBrownianStartedPath _).comp measurable_fst).prodMk
      ((measurable_oyGiventalLowerBrownian n).comp measurable_snd))

/-- The product of initial right links transports into the product
of terminal right links under the actual finite-start insertion. -/
theorem lintegral_oyGiventalStoppedInsertion_right {T : ℝ≥0} (hT : 0 < T)
    (n : ℕ) (x : Fin (n+1) → ℝ)
    (f : (Fin (n+1) → C(ℝ,ℝ)) × (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ p : C(ℝ≥0,ℝ), (∫⁻ q : Fin n → ℝ × C(ℝ≥0,ℝ), oyGiventalInitialRightLinks x q *
      f (oyGiventalStoppedInsertion T n x (oyBrownianStartedPath (x 0) p) (oyGiventalLowerBrownian q))
      ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).prod brownianPathLaw)) ∂brownianPathLaw) =
      ∫⁻ q : Fin n → C(ℝ≥0,ℝ) × ℝ, (∫⁻ p : C(ℝ≥0,ℝ), oyGiventalTerminalRightLinks T x q *
        f (oyGiventalRawObservation T x q p) ∂brownianPathLaw)
        ∂Measure.pi (fun _ : Fin n ↦ brownianPathLaw.prod (volume : Measure ℝ)) := by
  change (∫⁻ p, (∫⁻ q, oyGiventalInitialRightLinks x q * f (insertRead T n x p q) ∂Source n) ∂P) =
    ∫⁻ q, (∫⁻ p, oyGiventalTerminalRightLinks T x q * f (oyGiventalRawObservation T x q p) ∂P) ∂Target n
  induction n with
  | zero =>
    let u : Fin 0 → ℝ × Driver := Fin.elim0
    let v : Fin 0 → Driver × ℝ := Fin.elim0
    have hU : Source 0 = Measure.dirac u := Measure.pi_of_empty _
    have hV : Target 0 = Measure.dirac v := Measure.pi_of_empty _
    rw [hU,hV]
    have mIn (p : Driver) : Measurable (fun q : Fin 0 → ℝ × Driver ↦
        oyGiventalInitialRightLinks x q * f (insertRead T 0 x p q)) :=
      (measurable_oyGiventalInitialRightLinks x).mul
        ((mf.comp (measurable_insertRead T 0 x)).comp (measurable_prodMk_left (x := p)))
    have mOut : Measurable (fun q : Fin 0 → Driver × ℝ ↦ ∫⁻ p,
        oyGiventalTerminalRightLinks T x q * f (oyGiventalRawObservation T x q p) ∂P) :=
      ((measurable_oyGiventalTerminalRightLinks T x).comp measurable_fst).mul
        (mf.comp (measurable_oyGiventalRawObservation T x)) |>.lintegral_prod_right'
    simp_rw [lintegral_dirac' _ (mIn _), lintegral_dirac' _ mOut]
    have hW (p : Driver) (hp : p 0 = 0) : insertRead T 0 x p u = oyGiventalRawObservation T x v p := by
      apply Prod.ext
      · funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        change (oyGiventalStoppedInsertion T 0 x (oyBrownianStartedPath (x 0) p)
          (oyGiventalLowerBrownian u)).1 0 = _
        rw [oyGiventalStoppedInsertion_zero]
        simp only [oyGiventalRawObservation,show (0 : Fin (0+1)) = Fin.last 0 from rfl,Fin.snoc_last]
        change oyPathWindowStop T (finiteInsertionDriver (x 0) (oyBrownianStartedPath (x 0) p)) =
          oyPathWindowStop T (oyBrownianStartedPath (x 0) p)
        apply oyPathWindowStop_eq
        intro s _
        rw [finiteInsertionDriver_apply]
        change x 0+(x 0+p s.toNNReal)-(x 0+p ((0:ℝ).toNNReal)) = x 0+p s.toNNReal
        rw [Real.toNNReal_zero,hp,add_zero,add_sub_cancel_left]
      · funext i
        exact Fin.elim0 i
    have hu : oyGiventalInitialRightLinks x u = 1 := by
      simp only [oyGiventalInitialRightLinks,Finset.univ_eq_empty,Finset.prod_empty]
    have hv : oyGiventalTerminalRightLinks T x v = 1 := by
      simp only [oyGiventalTerminalRightLinks,Finset.univ_eq_empty,Finset.prod_empty]
    simp_rw [hu,hv,one_mul]
    apply lintegral_congr_ae
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    rw [hW p hp]
  | succ n ih =>
    let Tail := Fin n → ℝ × Driver
    let Pair := (Fin 2 → Path) × ℝ
    let R := Fin.tail x
    let g (q : Tail × Pair) := oyGiventalInitialRightLinks R q.1 *
      f (oyGiventalJoinWindow n (q.2.1 0) q.2.2 (oyGiventalStoppedInsertion T n R (q.2.1 1)
        (oyGiventalLowerBrownian q.1)))
    have mArgs : Measurable (fun q : Tail × Pair ↦ (q.2.1 1,oyGiventalLowerBrownian q.1)) :=
      ((measurable_pi_apply 1).comp measurable_snd.fst).prodMk
        ((measurable_oyGiventalLowerBrownian n).comp measurable_fst)
    have mi : Measurable (fun q : Tail × Pair ↦ oyGiventalStoppedInsertion T n R (q.2.1 1)
        (oyGiventalLowerBrownian q.1)) :=
      (measurable_oyGiventalStoppedInsertion T n R).comp mArgs
    have mg : Measurable g :=
      ((measurable_oyGiventalInitialRightLinks R).comp measurable_fst).mul
        (mf.comp ((measurable_oyGiventalJoinWindow n).comp
          (((measurable_pi_apply 0).comp measurable_snd.fst).prodMk
            (measurable_snd.snd.prodMk mi))))
    have hIn (p : Driver) : (∫⁻ q, oyGiventalInitialRightLinks x q * f (insertRead T (n+1) x p q)
        ∂Source (n+1)) =
        ∫⁻ a : ℝ × Driver, (∫⁻ q : Tail, oyGiventalRightLink (x 0) a.1 *
          g (q,oyGiventalPairWindow T (x 0) (x 1) (oyBrownianStartedPath (x 0) p)
            (oyBrownianStartedPath a.1 a.2)) ∂Source n) ∂(volume : Measure ℝ).prod P := by
      have m : Measurable (fun q : Fin (n+1) → ℝ × Driver ↦
          oyGiventalInitialRightLinks x q * f (insertRead T (n+1) x p q)) :=
        (measurable_oyGiventalInitialRightLinks x).mul
          (mf.comp ((measurable_insertRead T (n+1) x).comp (measurable_prodMk_left (x := p))))
      rw [lintegral_finCons _ _ _ m]
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro q
      rw [oyGiventalInitialRightLinks_cons]
      have h (s : Fin n) : oyGiventalLowerBrownian (Fin.cons a q) s.succ =
          oyGiventalLowerBrownian q s := rfl
      unfold insertRead
      rw [oyGiventalStoppedInsertion_succ]
      change _ = _
      have hTail : Fin.tail (oyGiventalLowerBrownian (Fin.cons a q)) = oyGiventalLowerBrownian q :=
        funext h
      rw [hTail,mul_assoc]
      rfl
    simp_rw [hIn]
    rw [lintegral_oyGiventalFirstWindow_right (Source n) hT (x 0) (x 1) g mg]
    have mOut : Measurable (fun q : Fin (n+1) → Driver × ℝ ↦ ∫⁻ p,
        oyGiventalTerminalRightLinks T x q * f (oyGiventalRawObservation T x q p) ∂P) :=
      (((measurable_oyGiventalTerminalRightLinks T x).comp measurable_fst).mul
        (mf.comp (measurable_oyGiventalRawObservation T x))).lintegral_prod_right'
    rw [lintegral_finCons _ _ _ mOut]
    apply lintegral_congr
    intro a
    let u := oyPathWindowStop T (oyBrownianStartedPath (x 0) a.1)
    let f' (q : (Fin (n+1) → Path) × (Fin n → ℝ)) := f (oyGiventalJoinWindow n u a.2 q)
    have mf' : Measurable f' := mf.comp ((measurable_oyGiventalJoinWindow n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have hFirst (p : Driver) (q : Tail) :
        g (q,(![u,oyPathWindowStop T (oyBrownianStartedPath (x 1) p)],a.2)) =
          oyGiventalInitialRightLinks R q * f' (insertRead T n R p q) := by
      change oyGiventalInitialRightLinks R q * f' (oyGiventalStoppedInsertion T n R
        (oyPathWindowStop T (oyBrownianStartedPath (x 1) p)) (oyGiventalLowerBrownian q)) = _
      rw [oyGiventalStoppedInsertion_stop]
      rfl
    change oyGiventalRightLink (oyBrownianStartedPath (x 0) a.1 T) a.2 *
      (∫⁻ p, (∫⁻ q : Tail, g (q,(![u,oyPathWindowStop T (oyBrownianStartedPath (x 1) p)],a.2))
        ∂Source n) ∂P) = _
    simp_rw [hFirst]
    have h := ih R f' mf'
    rw [h]
    let c := oyGiventalRightLink (oyBrownianStartedPath (x 0) a.1 T) a.2
    let K (q : (Fin n → Driver × ℝ) × Driver) :=
      oyGiventalTerminalRightLinks T R q.1 * f' (oyGiventalRawObservation T R q.1 q.2)
    have mK : Measurable K :=
      ((measurable_oyGiventalTerminalRightLinks T R).comp measurable_fst).mul
        (mf'.comp (measurable_oyGiventalRawObservation T R))
    change c*(∫⁻ q, (∫⁻ p, K (q,p) ∂P) ∂Target n) =
      ∫⁻ q, (∫⁻ p, oyGiventalTerminalRightLinks T x (Fin.cons a q) *
        f (oyGiventalRawObservation T x (Fin.cons a q) p) ∂P) ∂Target n
    rw [←lintegral_const_mul _ mK.lintegral_prod_right']
    apply lintegral_congr
    intro q
    have m : Measurable (fun p : Driver ↦ K (q,p)) :=
      mK.comp (measurable_prodMk_left (x := q))
    rw [←lintegral_const_mul _ m]
    apply lintegral_congr
    intro p
    rw [oyGiventalTerminalRightLinks_cons,oyGiventalRawObservation_cons]
    exact (mul_assoc c _ _).symm

end HalfSpaceKPZ.Polymer
