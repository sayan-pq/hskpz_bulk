module

public import HalfSpaceKPZ.Polymer.TropicalPoissonMarkedPhysicalGrid
public import HalfSpaceKPZ.Polymer.TropicalMelonSuffixSchedule

/-! # Terminal marks of the native chronological and Brownian paths -/

noncomputable section
public section

open Filter MeasureTheory Set HalfSpaceKPZ
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

open IntegralTropicalTriangle

/-- Read every shorter suffix row of the native melon at the same time. -/
@[expose] def tropicalNativeHiddenRows (a t : ℝ) :
    (n : ℕ) → (ℕ → C(ℝ,ℝ)) → TropicalHiddenIndex n → ℝ
  | 0, _ => fun i ↦ nomatch i
  | n+1, f => Sum.elim (tropicalNativeHiddenRows a t n (fun i ↦ f (i+1)))
      (fun i : Fin n ↦ tropicalPackedMelon (fun j ↦ f (j+1)) a n i.val t)

theorem continuous_tropicalNativeHiddenRows (a : ℝ) (n : ℕ) :
    Continuous (fun z : (ℕ → C(ℝ,ℝ)) × ℝ ↦ tropicalNativeHiddenRows a z.2 n z.1) := by
  induction n with
  | zero => exact continuous_pi fun i ↦ nomatch i
  | succ n ih =>
    apply continuous_pi
    intro i
    cases i with
    | inl i =>
      let L (z : (ℕ → C(ℝ,ℝ)) × ℝ) := (fun j : ℕ ↦ z.1 (j+1),z.2)
      have hL : Continuous L :=
        (continuous_pi fun j ↦ (continuous_apply (j+1)).comp continuous_fst).prodMk continuous_snd
      exact (continuous_apply i).comp (ih.comp hL)
    | inr i =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        let F (f : ℕ → C(ℝ,ℝ)) := lineEnsembleTropicalMelon (fun j ↦ f (j+1)) 0 n a
        have hF : Continuous F := (continuous_lineEnsembleTropicalMelon a 0 n).comp
          (continuous_pi fun j ↦ continuous_apply (j+1))
        change Continuous (fun z : (ℕ → C(ℝ,ℝ)) × ℝ ↦
          tropicalPackedMelon (fun j ↦ z.1 (j+1)) a (n+1) i.val z.2)
        simp only [tropicalPackedMelon_eq_lineEnsembleTropicalMelon]
        exact continuous_eval.comp (((continuous_apply i.val).comp (hF.comp continuous_fst)).prodMk
          continuous_snd)

theorem tropicalNativeHiddenRows_congr_active {n : ℕ} {f g : ℕ → C(ℝ,ℝ)}
    (a t : ℝ) (h : ∀ i < n, f i = g i) :
    tropicalNativeHiddenRows a t n f = tropicalNativeHiddenRows a t n g := by
  induction n generalizing f g with
  | zero => funext i; exact nomatch i
  | succ n ih =>
    have hs (i : ℕ) (hi : i < n) : f (i+1) = g (i+1) := h (i+1) (by omega)
    funext i
    cases i with
    | inl i => exact congrFun (ih hs) i
    | inr i =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        change tropicalPackedMelon (fun j ↦ f (j+1)) a (n+1) i.val t =
          tropicalPackedMelon (fun j ↦ g (j+1)) a (n+1) i.val t
        rw [tropicalPackedMelon_eq_lineEnsembleTropicalMelon,
          tropicalPackedMelon_eq_lineEnsembleTropicalMelon,lineEnsembleTropicalMelon_congr_active n a hs i]

theorem tropicalNativeHiddenRows_comp (f : ℕ → C(ℝ,ℝ)) (a t : ℝ) (n : ℕ)
    (φ : C(ℝ,ℝ)) (hφ : Monotone φ) :
    tropicalNativeHiddenRows a t n (fun i ↦ (f i).comp φ) =
    tropicalNativeHiddenRows (φ a) (φ t) n f := by
  induction n generalizing f with
  | zero => funext i; exact nomatch i
  | succ n ih =>
    funext i
    cases i with
    | inl i => exact congrFun (ih (fun j ↦ f (j+1))) i
    | inr i =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        change tropicalPackedMelon (fun j ↦ (f (j+1)).comp φ) a (n+1) i.val t =
          tropicalPackedMelon (fun j ↦ f (j+1)) (φ a) (n+1) i.val (φ t)
        rw [tropicalPackedMelon_eq_lineEnsembleTropicalMelon,
          tropicalPackedMelon_eq_lineEnsembleTropicalMelon,lineEnsembleTropicalMelon_comp _ _ _ _ _ hφ]
        rfl

theorem tropicalNativeHiddenRows_affine (f : ℕ → C(ℝ,ℝ)) (a t : ℝ) (n : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (D : C(ℝ,ℝ)) (i : TropicalHiddenIndex n) :
    tropicalNativeHiddenRows a t n (fun j ↦ c • f j+D) i =
      c*tropicalNativeHiddenRows a t n f i+D t := by
  induction n generalizing f with
  | zero => exact nomatch i
  | succ n ih =>
    cases i with
    | inl i => exact ih (fun j ↦ f (j+1)) i
    | inr i =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        change tropicalPackedMelon (fun j ↦ c • f (j+1)+D) a (n+1) i.val t =
          c*tropicalPackedMelon (fun j ↦ f (j+1)) a (n+1) i.val t+D t
        rw [tropicalPackedMelon_eq_lineEnsembleTropicalMelon,
          tropicalPackedMelon_eq_lineEnsembleTropicalMelon,lineEnsembleTropicalMelon_affine _ _ _ _ hc D]
        rfl

theorem IntegralTropicalTriangle.Represents.hiddenRows {n : ℕ}
    {q : IntegralTropicalTriangle n} {f : ℕ → C(ℝ,ℝ)} {a t : ℝ}
    (h : q.Represents f a t) (i : TropicalHiddenIndex n) :
    tropicalNativeHiddenRows a t n f i = (q.hiddenCoordinates i:ℝ) := by
  induction q generalizing f with
  | empty => exact nomatch i
  | @addRow n l row ih =>
    cases i with
    | inl i => exact ih h.1 i
    | inr i =>
      cases l with
      | empty => exact Fin.elim0 i
      | addRow l row => exact h.1.2 i.val i.isLt

/-- The uncentered chronological hidden-coordinate readout agrees with the
whole hidden integral triangle at each time bin edge. -/
theorem tropicalNativeHiddenRows_chronological_edge {d N m : ℕ} (hN : 0<N)
    (ω : ℕ → TropicalWord d) (k : Fin (m+1)) (i : TropicalHiddenIndex (d+1)) :
    tropicalNativeHiddenRows 0 (tropicalMicroEdge N k.val) (d+1)
      (tropicalChronologicalDriver N m ω) i =
    (((zero (d+1)).insertWord (tropicalChronologicalLetters ω k.val)).hiddenCoordinates i:ℝ) := by
  let w := tropicalChronologicalWord ω m
  let φ := tropicalChronologicalClock N m ω
  have hφ := monotone_tropicalChronologicalClock hN m ω
  have h₀ : φ 0=0 := by
    simpa [φ,tropicalMicroEdge,tropicalChronologicalLetters] using
      tropicalChronologicalClock_edge hN ω (0:Fin (m+1))
  let L := (tropicalChronologicalLetters ω k.val).length
  obtain ⟨hLen,hWord⟩ := tropicalChronologicalWord_prefix ω (show k.val≤m by omega)
  have hWord' : List.ofFn (fun j : Fin L ↦ tropicalWordLetter w j.val) =
      tropicalChronologicalLetters ω k.val := by
    rw [← hWord]
    congr 1
    funext j
    exact dite_eq_left (j.isLt.trans_le hLen)
  have hStep (l j : ℕ) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      tropicalWordDriver w j (0+l+u) = tropicalWordDriver w j (0+l)+
        (if j=(tropicalWordLetter w l).val then u else 0) := by
    simp only [zero_add]
    linarith only [tropicalWordDriver_unitStep w l j hu]
  change tropicalNativeHiddenRows 0 (tropicalMicroEdge N k.val) (d+1)
    (fun j ↦ (tropicalWordDriver w j).comp φ) i = _
  rw [tropicalNativeHiddenRows_comp _ _ _ _ _ hφ,h₀,
    show φ (tropicalMicroEdge N k.val)=(L:ℝ) from tropicalChronologicalClock_edge hN ω k]
  have hRep := (represents_readWord (zero (d+1)) (tropicalWordLetter w)
    (interlaces_zero (d+1)) (tropicalWordDriver w) 0
    (represents_zero _ _ (tropicalWordDriver_zero w) _) hStep L).2.hiddenRows i
  rw [zero_add,← insertWord_ofFn_eq_readWord,hWord'] at hRep
  exact hRep

/-- Hidden floor-readout in the same unshifted shape chart as the fiber
average. The common correction removes the floor time from the center. -/
@[expose] def tropicalNativeHiddenFloorReadout {d : ℕ} (N : ℕ) (t : ℝ≥0)
    (f : C(Fin (d+1) × ℝ,ℝ)) (i : TropicalHiddenIndex (d+1)) : ℝ :=
  tropicalNativeHiddenRows 0 (tropicalMicroEdge N (poissonDriverVertex N t)) (d+1)
      (tropicalDriverLineSequence f) i +
    ((poissonDriverVertex N t:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N

theorem tropicalNativeHiddenFloorReadout_chronological {d N m : ℕ} (hN : 0<N)
    (t : ℝ≥0) (hm : poissonDriverVertex N t ≤ m) (ω : ℕ → TropicalWord d) :
    tropicalNativeHiddenFloorReadout N t (tropicalCenteredChronologicalDriver N m ω) =
      affineLatticePoint (rankThreeMesh N) (-((N:ℝ)*(t:ℝ))*rankThreeMesh N)
        (tropicalChronologicalTerminalTriangle N t ω).hiddenCoordinates := by
  let c : ℝ := (Real.sqrt (N:ℝ))⁻¹
  let D : C(ℝ,ℝ) := ⟨fun s ↦ -(N:ℝ)*max 0 s/Real.sqrt N,by fun_prop⟩
  let f := tropicalChronologicalDriver N m ω
  let k : Fin (m+1) := ⟨poissonDriverVertex N t,Nat.lt_succ_of_le hm⟩
  have hAct (j : ℕ) (hj : j<d+1) :
      tropicalDriverLineSequence (tropicalCenteredChronologicalDriver N m ω) j = c • f j+D := by
    ext u
    simp only [tropicalDriverLineSequence,dite_eq_left hj,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      tropicalCenteredChronologicalDriver,add_apply,smul_apply,smul_eq_mul,c,D,f]
    ring
  have hSame := tropicalNativeHiddenRows_congr_active 0 (tropicalMicroEdge N k.val) hAct
  funext i
  change tropicalNativeHiddenRows 0 (tropicalMicroEdge N k.val) (d+1)
    (tropicalDriverLineSequence (tropicalCenteredChronologicalDriver N m ω)) i +
      ((k.val:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N = _
  rw [hSame,tropicalNativeHiddenRows_affine _ _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) D,
    tropicalNativeHiddenRows_chronological_edge hN]
  simp only [D,ContinuousMap.coe_mk,affineLatticePoint,rankThreeMesh,
    max_eq_left (Nat.succ_le_of_lt hN),tropicalChronologicalTerminalTriangle,k]
  have hEdge : 0 ≤ tropicalMicroEdge N (poissonDriverVertex N t) := by
    unfold tropicalMicroEdge
    positivity
  rw [max_eq_right hEdge]
  unfold tropicalMicroEdge
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show -(N:ℝ)*((poissonDriverVertex N t:ℝ)/N)=-(poissonDriverVertex N t:ℝ) by field_simp]
  ring

end HalfSpaceKPZ.Polymer
