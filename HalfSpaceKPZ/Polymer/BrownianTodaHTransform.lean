module

public import HalfSpaceKPZ.Polymer.BrownianTodaFeynmanKacGrid
public import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # Endpoint cancellation for the Toda Doob transform -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Any positive ground state multiplies the Toda transition by its
ratio at the arrival and departure states. -/
@[expose] def brownianTodaHTransition {n : ℕ} (H : C(ℝ,ℝ)) (h : (Fin (n+1) → ℝ) → ℝ)
    (t : ℝ≥0) (x y : Fin (n+1) → ℝ) : ℝ :=
  (h y/h x)*brownianTodaTransitionDensity t H x y

private theorem consecutiveRatioProduct {m : ℕ} (v : Fin (m+1) → ℝ) (hv : ∀ j, v j ≠ 0) :
    (∏ j : Fin m, v j.succ / v j.castSucc) = v (Fin.last m)/v 0 := by
  induction m with
  | zero => simp [hv]
  | succ m ih =>
    have h := ih (fun i : Fin (m+1) ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
    rw [Fin.prod_univ_castSucc, Fin.succ_last]
    simp only [← Fin.castSucc_succ]
    rw [h]
    simp only [Fin.castSucc_zero]
    field_simp [hv]

/-- A product of consecutive ground-state factors depends only on the
two retained endpoint states. -/
theorem brownianTodaHTransition_gridProduct {n m : ℕ} (H : C(ℝ,ℝ)) (h : (Fin (n+1) → ℝ) → ℝ)
    (hh : ∀ x, 0 < h x) (t : Fin (m+1) → ℝ≥0) (x : Fin (m+1) → Fin (n+1) → ℝ) :
    (∏ j : Fin m, brownianTodaHTransition H h (t j.succ-t j.castSucc) (x j.castSucc) (x j.succ)) =
      (h (x (Fin.last m))/h (x 0)) *
        (∏ j : Fin m, brownianTodaTransitionDensity (t j.succ-t j.castSucc) H (x j.castSucc) (x j.succ)) := by
  unfold brownianTodaHTransition
  rw [Finset.prod_mul_distrib,consecutiveRatioProduct (fun i ↦ h (x i)) (fun i ↦ (hh _).ne')]

/-- The pinning ratio of a Toda Doob transform is the same as the
pinning ratio of its original Feynman–Kac transition densities. -/
theorem brownianTodaHTransition_bridgeGridDensity {n k : ℕ} (T : ℝ≥0)
    (H : C(ℝ,ℝ)) (h : (Fin (n+1) → ℝ) → ℝ) (hh : ∀ x, 0 < h x)
    (τ : Fin k → ℝ≥0) (x y : Fin (n+1) → ℝ) (z : Fin k → Fin (n+1) → ℝ) :
    let t := augmentBridgeGrid 0 T τ
    let q := augmentBridgeGrid x y z
    ((∏ j : Fin (k+1), brownianTodaHTransition H h (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ)) /
      brownianTodaHTransition H h T x y) = brownianTodaBridgeGridDensity T H τ x y z := by
  dsimp only
  rw [brownianTodaHTransition_gridProduct H h hh,augmentBridgeGrid_last,augmentBridgeGrid_zero,
    brownianTodaHTransition,brownianTodaBridgeGridDensity]
  exact mul_div_mul_left _ _ (div_ne_zero (hh _).ne' (hh _).ne')

/-- Multi-time density transported by the ground-state ratios. The
initial density is supplied by the first observation's marginal. -/
@[expose] def brownianTodaHGridDensity {n k : ℕ} (H : C(ℝ,ℝ)) (h α : (Fin (n+1) → ℝ) → ℝ)
    (t : Fin (k+1) → ℝ) (z : Fin (k+1) → Fin (n+1) → ℝ) : ℝ :=
  α (z 0)*∏ j : Fin k, brownianTodaHTransition H h (t j.succ-t j.castSucc).toNNReal
    (z j.castSucc) (z j.succ)

private theorem measurable_brownianTodaHTransition {n : ℕ} (H : C(ℝ,ℝ))
    {h : (Fin (n+1) → ℝ) → ℝ} (mh : Measurable h) {d : ℝ≥0} (hd : 0 < d) :
    Measurable (fun p : BrownianBridgeEndpointPair (n+1) ↦ brownianTodaHTransition H h d p.1 p.2) := by
  unfold brownianTodaHTransition
  exact ((mh.comp measurable_snd).div (mh.comp measurable_fst)).mul
    (measurable_brownianTodaTransitionDensity hd H)

set_option maxHeartbeats 600000 in
theorem measurable_brownianTodaHGridDensity {n k : ℕ} (H : C(ℝ,ℝ))
    {h α : (Fin (n+1) → ℝ) → ℝ} (mh : Measurable h) (mα : Measurable α)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    Measurable (brownianTodaHGridDensity H h α t) := by
  let d (j : Fin k) := (t j.succ-t j.castSucc).toNNReal
  let G (j : Fin k) (p : Fin (k+1) → Fin (n+1) → ℝ) :=
    brownianTodaHTransition H h (d j) (p j.castSucc) (p j.succ)
  have mG (j : Fin k) : Measurable (G j) := by
    have md : 0 < d j := Real.toNNReal_pos.mpr (sub_pos.mpr (ht Fin.castSucc_lt_succ))
    have mP : Measurable (fun p : Fin (k+1) → Fin (n+1) → ℝ ↦ (p j.castSucc,p j.succ)) :=
      (measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply j.succ)
    exact (measurable_brownianTodaHTransition H mh md).comp mP
  have mProd : Measurable (fun p : Fin (k+1) → Fin (n+1) → ℝ ↦ ∏ j, G j p) :=
    Finset.measurable_prod _ fun j _ ↦ mG j
  have mInitial : Measurable (fun p : Fin (k+1) → Fin (n+1) → ℝ ↦ α (p 0)) :=
    mα.comp (measurable_pi_apply 0)
  change Measurable (fun p ↦ α (p 0) * ∏ j, G j p)
  exact mInitial.mul mProd

theorem brownianTodaHGridDensity_nonneg {n k : ℕ} (H : C(ℝ,ℝ)) (hH : ∀ u, 0 ≤ H u)
    {h α : (Fin (n+1) → ℝ) → ℝ} (hh : ∀ x, 0 < h x) (hα : ∀ x, 0 ≤ α x)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (z : Fin (k+1) → Fin (n+1) → ℝ) :
    0 ≤ brownianTodaHGridDensity H h α t z := by
  refine mul_nonneg (hα _) (Finset.prod_nonneg fun j _ ↦ ?_)
  have md : 0 < (t j.succ-t j.castSucc).toNNReal := Real.toNNReal_pos.mpr
    (sub_pos.mpr (ht Fin.castSucc_lt_succ))
  exact (mul_pos (div_pos (hh _) (hh _)) (brownianTodaTransitionDensity_pos md H hH _ _)).le

private theorem zip_todaAppend {A B : Type*} {l r : ℕ}
    (a : Fin l → A) (b : Fin r → A) (x : Fin l → B) (y : Fin r → B) :
    (fun i ↦ (Fin.append a b i,Fin.append x y i)) =
      Fin.append (fun i ↦ (a i,x i)) (fun i ↦ (b i,y i)) := by
  funext i
  refine Fin.addCases (m := l) (n := r) (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private def todaHStep {n : ℕ} (H : C(ℝ,ℝ)) (h : (Fin (n+1) → ℝ) → ℝ)
    (p q : ℝ × (Fin (n+1) → ℝ)) :=
  brownianTodaHTransition H h (q.1-p.1).toNNReal p.2 q.2

private theorem todaHStep_augmented_product {n k : ℕ} {T : ℝ≥0} (H : C(ℝ,ℝ))
    (h : (Fin (n+1) → ℝ) → ℝ) (a : ℝ) (τ : Fin k → ℝ≥0)
    (x y : Fin (n+1) → ℝ) (z : Fin k → Fin (n+1) → ℝ)
    (hT : 0 < T) (hτ : StrictMono τ) (hBetween : ∀ j, τ j ∈ Ioo 0 T) :
    consecutiveGridProduct (todaHStep H h)
      (augmentBridgeGrid (a,x) (a+(T:ℝ),y) (fun j ↦ (a+(τ j:ℝ),z j))) =
      ∏ j : Fin (k+1), brownianTodaHTransition H h
        (augmentBridgeGrid 0 T τ j.succ-augmentBridgeGrid 0 T τ j.castSucc)
        (augmentBridgeGrid x y z j.castSucc) (augmentBridgeGrid x y z j.succ) := by
  let t := augmentBridgeGrid 0 T τ
  let q := augmentBridgeGrid x y z
  let P := augmentBridgeGrid (a,x) (a+(T:ℝ),y) (fun j ↦ (a+(τ j:ℝ),z j))
  have ht := strictMono_augmentBridgeGrid hT τ hτ hBetween
  have hp (j : Fin (k+2)) : P j = (a+(t j:ℝ),q j) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [P,t,q,augmentBridgeGrid]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp [P,t,q,augmentBridgeGrid]
  unfold consecutiveGridProduct
  apply Finset.prod_congr rfl
  intro j _
  change todaHStep H h (P j.castSucc) (P j.succ) =
    brownianTodaHTransition H h (t j.succ-t j.castSucc) (q j.castSucc) (q j.succ)
  rw [hp,hp,todaHStep]
  congr 1
  rw [show a+(t j.succ:ℝ)-(a+(t j.castSucc:ℝ)) = ((t j.succ-t j.castSucc : ℝ≥0):ℝ) by
    rw [NNReal.coe_sub (ht Fin.castSucc_lt_succ).le]
    ring,Real.toNNReal_coe]

/-- Splitting at both retained endpoints cancels all the ground-state
factors from the conditional density of the open time window. -/
theorem brownianTodaHGridDensity_insert {n a b k : ℕ} (H : C(ℝ,ℝ)) (hH : ∀ u, 0 ≤ H u)
    (h α : (Fin (n+1) → ℝ) → ℝ) (hh : ∀ x, 0 < h x)
    (s : Fin (a+1) → ℝ) (t : Fin (b+1) → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hEnd : t 0 = s (Fin.last a)+(T:ℝ)) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ j, τ j ∈ Ioo 0 T)
    (x : Fin (a+1) → Fin (n+1) → ℝ) (y : Fin (b+1) → Fin (n+1) → ℝ) (z : Fin k → Fin (n+1) → ℝ) :
    brownianTodaHGridDensity (k := (a+1)+(k+b)) H h α
      (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append (fun j ↦ s (Fin.last a)+(τ j:ℝ)) t))
      (Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y)) =
        brownianTodaHGridDensity (k := (a+1)+b) H h α
          (Fin.append (m := a+1) (n := b+1) s t) (Fin.append (m := a+1) (n := b+1) x y) *
          brownianTodaBridgeGridDensity T H τ (x (Fin.last a)) (y 0) z := by
  let u (i : Fin k) := s (Fin.last a)+(τ i:ℝ)
  let S (i : Fin (a+1)) := (s i,x i)
  let R (i : Fin (b+1)) := (t i,y i)
  let Z (i : Fin k) := (u i,z i)
  let P := consecutiveGridProduct (todaHStep H h) S
  let Q := consecutiveGridProduct (todaHStep H h) R
  let D := brownianTodaBridgeGridDensity T H τ (x (Fin.last a)) (y 0) z
  let q := brownianTodaHTransition H h T (x (Fin.last a)) (y 0)
  let M := consecutiveGridProduct (todaHStep H h)
    (augmentBridgeGrid (S (Fin.last a)) (R 0) Z)
  have hq : q ≠ 0 := (mul_pos (div_pos (hh _) (hh _)) (brownianTodaTransitionDensity_pos hT H hH _ _)).ne'
  have hRatio : M/q = D := by
    have hM : M = consecutiveGridProduct (todaHStep H h)
        (augmentBridgeGrid (s (Fin.last a),x (Fin.last a)) (s (Fin.last a)+(T:ℝ),y 0)
          (fun i ↦ (s (Fin.last a)+(τ i:ℝ),z i))) := by
      unfold M S R Z u
      rw [hEnd]
    rw [hM,todaHStep_augmented_product H h _ τ _ _ _ hT hτ hBetween]
    exact brownianTodaHTransition_bridgeGridDensity T H h hh τ _ _ z
  have hGap : todaHStep H h (S (Fin.last a)) (R 0) = q := by
    unfold todaHStep S R q
    rw [hEnd,show s (Fin.last a)+(T:ℝ)-s (Fin.last a) = (T:ℝ) by ring,Real.toNNReal_coe]
  have hL : (Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y)) 0 = x 0 :=
    Fin.append_left _ _ 0
  have hR : (Fin.append (m := a+1) (n := b+1) x y) 0 = x 0 := Fin.append_left _ _ 0
  have hZipFull : (fun i : Fin ((a+1)+(k+b)+1) ↦
      (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append u t) i,
        Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y) i)) =
      Fin.append S (Fin.append Z R) :=
    (zip_todaAppend s (Fin.append u t) x (Fin.append z y)).trans
      (congrArg (Fin.append S) (zip_todaAppend u t z y))
  have hZipExterior : (fun i : Fin ((a+1)+b+1) ↦
      (Fin.append (m := a+1) (n := b+1) s t i,
        Fin.append (m := a+1) (n := b+1) x y i)) = Fin.append S R := zip_todaAppend s t x y
  change α ((Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y)) 0) *
    consecutiveGridProduct (n := (a+1)+(k+b)) (todaHStep H h)
      (fun i ↦ (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append u t) i,
        Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y) i)) =
      α ((Fin.append (m := a+1) (n := b+1) x y) 0) *
        consecutiveGridProduct (n := (a+1)+b) (todaHStep H h)
          (fun i ↦ (Fin.append (m := a+1) (n := b+1) s t i,
            Fin.append (m := a+1) (n := b+1) x y i)) * D
  rw [hL,hR,hZipFull,hZipExterior,consecutiveGridProduct_insert,consecutiveGridProduct_append,hGap]
  change α (x 0)*(P*M*Q) = α (x 0)*(P*q*Q)*D
  rw [← hRatio]
  field_simp


/-- Read the Feynman–Kac bridge skeleton between two coordinate
indices of the retained exterior grid. -/
@[expose] def brownianTodaBridgeGridKernel {Z : Type*} {n k : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (τ : Fin k → ℝ≥0) (l r : Z) :
    Kernel (Z → Fin (n+1) → ℝ) (Fin k → Fin (n+1) → ℝ) :=
  ((brownianSoftBridgeWindowKernel n 1 hT H).comap (fun z ↦ (z l,z r))
    ((measurable_pi_apply l).prodMk (measurable_pi_apply r))).map
      (fun (w : BrownianBridgeFamily (n+1)) j i ↦ w i (τ j))

theorem isMarkovKernel_brownianTodaBridgeGridKernel {Z : Type*} {n k : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ u, 0 ≤ H u) (τ : Fin k → ℝ≥0) (l r : Z) :
    IsMarkovKernel (brownianTodaBridgeGridKernel (n := n) hT H τ l r) := by
  unfold brownianTodaBridgeGridKernel
  let _ := isMarkovKernel_brownianSoftBridgeWindowKernel n 1 hT H hH
  exact Kernel.IsMarkovKernel.map _ (Measurable.of_eval fun _ ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))

theorem brownianTodaBridgeGridKernel_apply {Z : Type*} {n k : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (τ : Fin k → ℝ≥0) (l r : Z) (z : Z → Fin (n+1) → ℝ) :
    brownianTodaBridgeGridKernel hT H τ l r z =
      (brownianSoftBridgeWindowLaw T H 1 (z l) (z r)).map (fun w j i ↦ w i (τ j)) := by
  have mV : Measurable (fun (w : BrownianBridgeFamily (n+1)) (j : Fin k) (i : Fin (n+1)) ↦ w i (τ j)) :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  rw [brownianTodaBridgeGridKernel,Kernel.map_apply _ mV,Kernel.comap_apply,brownianSoftBridgeWindowKernel_apply]

set_option maxHeartbeats 600000 in
private theorem measurable_brownianTodaBridgeGridDensity {n k : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ j, τ j ∈ Ioo 0 T) :
    Measurable (fun p : BrownianBridgeEndpointPair (n+1) × (Fin k → Fin (n+1) → ℝ) ↦
      brownianTodaBridgeGridDensity T H τ p.1.1 p.1.2 p.2) := by
  let X := BrownianBridgeEndpointPair (n+1) × (Fin k → Fin (n+1) → ℝ)
  let t := augmentBridgeGrid 0 T τ
  let q (p : X) := augmentBridgeGrid p.1.1 p.1.2 p.2
  let G (j : Fin (k+1)) (p : X) :=
    brownianTodaTransitionDensity (t j.succ-t j.castSucc) H (q p j.castSucc) (q p j.succ)
  have ht : StrictMono t := strictMono_augmentBridgeGrid hT τ hτ hBetween
  have mQ (i : Fin (k+2)) : Measurable (fun p : X ↦ q p i) := by
    dsimp only [q]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_fst.fst
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last]
        exact measurable_fst.snd
      · simp only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_snd
  have mG (j : Fin (k+1)) : Measurable (G j) := by
    let d : ℝ≥0 := t j.succ-t j.castSucc
    have hd : 0 < d := tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
    let P (p : X) : BrownianBridgeEndpointPair (n+1) := (q p j.castSucc,q p j.succ)
    let D (xy : BrownianBridgeEndpointPair (n+1)) : ℝ :=
      brownianTodaTransitionDensity d H xy.1 xy.2
    have mP : Measurable P :=
      (mQ j.castSucc).prodMk (mQ j.succ)
    have mD : Measurable D := measurable_brownianTodaTransitionDensity (n := n) hd H
    change Measurable (D ∘ P)
    exact mD.comp mP
  have mProd : Measurable (fun p : X ↦ ∏ j, G j p) :=
    Finset.measurable_prod _ fun j _ ↦ mG j
  have mD : Measurable (fun p : X ↦ brownianTodaTransitionDensity T H p.1.1 p.1.2) :=
    (measurable_brownianTodaTransitionDensity (n := n) hT H).comp measurable_fst
  change Measurable (fun p : X ↦ (∏ j, G j p) / brownianTodaTransitionDensity T H p.1.1 p.1.2)
  exact mProd.div mD

set_option maxHeartbeats 900000 in
/-- Splitting the actual h-transformed grid density yields the
exterior h-transformed density and the Feynman–Kac pinned kernel. -/
theorem map_brownianTodaHGridDensity_split {n a b k : ℕ} (H : C(ℝ,ℝ)) (hH : ∀ u, 0 ≤ H u)
    (h α : (Fin (n+1) → ℝ) → ℝ) (hh : ∀ x, 0 < h x) (mh : Measurable h)
    (hα : ∀ x, 0 ≤ α x) (mα : Measurable α)
    (s : Fin (a+1) → ℝ) (t : Fin (b+1) → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hEnd : t 0 = s (Fin.last a)+(T:ℝ)) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ j, τ j ∈ Ioo 0 T)
    (hExt : StrictMono (Fin.append (m := a+1) (n := b+1) s t))
    (hFull : StrictMono (Fin.append (m := a+1) (n := k+(b+1)) s
      (Fin.append (fun j ↦ s (Fin.last a)+(τ j:ℝ)) t))) :
    let u := Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append (fun j ↦ s (Fin.last a)+(τ j:ℝ)) t)
    let v := Fin.append (m := a+1) (n := b+1) s t
    (volume.withDensity (fun z ↦ ENNReal.ofReal (brownianTodaHGridDensity (k := (a+1)+(k+b)) H h α u z))).map
      (consecutiveGridSplitEquiv (a+1) k (b+1)) =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (brownianTodaHGridDensity (k := (a+1)+b) H h α v z))).compProd
        (brownianTodaBridgeGridKernel hT H τ (Fin.castAdd (b+1) (Fin.last a)) (Fin.natAdd (a+1) (0 : Fin (b+1)))) := by
  let X := Fin ((a+1)+(b+1)) → Fin (n+1) → ℝ
  let Y := Fin k → Fin (n+1) → ℝ
  let Z := Fin ((a+1)+(k+(b+1))) → Fin (n+1) → ℝ
  let E : Z ≃ᵐ X × Y := consecutiveGridSplitEquiv (a+1) k (b+1)
  let u := Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append (fun j ↦ s (Fin.last a)+(τ j:ℝ)) t)
  let v := Fin.append (m := a+1) (n := b+1) s t
  let L := Fin.castAdd (b+1) (Fin.last a)
  let R := Fin.natAdd (a+1) (0 : Fin (b+1))
  let F (z : Z) := ENNReal.ofReal (brownianTodaHGridDensity (k := (a+1)+(k+b)) H h α u z)
  let f (x : X) := ENNReal.ofReal (brownianTodaHGridDensity (k := (a+1)+b) H h α v x)
  let g (p : X × Y) := ENNReal.ofReal (brownianTodaBridgeGridDensity T H τ (p.1 L) (p.1 R) p.2)
  let K := brownianTodaBridgeGridKernel (n := n) hT H τ L R
  let _ : IsMarkovKernel K := isMarkovKernel_brownianTodaBridgeGridKernel hT H hH τ L R
  have mF : Measurable F := (measurable_brownianTodaHGridDensity H mh mα u hFull).ennreal_ofReal
  have mf : Measurable f := (measurable_brownianTodaHGridDensity H mh mα v hExt).ennreal_ofReal
  have mL : Measurable (fun p : X × Y ↦ p.1 L) := (measurable_pi_apply L).comp measurable_fst
  have mR : Measurable (fun p : X × Y ↦ p.1 R) := (measurable_pi_apply R).comp measurable_fst
  have mFeed : Measurable (fun p : X × Y ↦ ((p.1 L,p.1 R),p.2)) :=
    (mL.prodMk mR).prodMk measurable_snd
  have mg : Measurable g :=
    ((measurable_brownianTodaBridgeGridDensity hT H τ hτ hBetween).comp mFeed).ennreal_ofReal
  have hMP : MeasurePreserving E volume ((volume : Measure X).prod (volume : Measure Y)) := by
    simpa only [X,Y,Z,volume_pi] using
      (measurePreserving_consecutiveGridSplitEquiv (a+1) k (b+1) (volume : Measure (Fin (n+1) → ℝ)))
  have hD : F ∘ E.symm = fun p ↦ f p.1 * g p := by
    funext p
    have hD := brownianTodaHGridDensity_insert H hH h α hh s t hT hEnd τ hτ hBetween
      (fun j ↦ p.1 (Fin.castAdd (b+1) j)) (fun j ↦ p.1 (Fin.natAdd (a+1) j)) p.2
    rw [Fin.append_castAdd_natAdd] at hD
    change F (E.symm p) = f p.1*g p
    unfold F E f g u v
    rw [consecutiveGridSplitEquiv_symm_apply,hD,ENNReal.ofReal_mul
      (brownianTodaHGridDensity_nonneg H hH hh hα v hExt p.1)]
  have hK (x : X) : K x = volume.withDensity (fun y ↦ g (x,y)) := by
    change brownianTodaBridgeGridKernel hT H τ L R x = _
    rw [brownianTodaBridgeGridKernel_apply]
    exact map_brownianSoftBridgeWindowLaw_grid_eq_toda hT H hH τ hτ hBetween _ _
  change (volume.withDensity F).map E = (volume.withDensity f).compProd K
  rw [map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP F mF,hD]
  exact withDensity_prod_eq_compProd_of_ae_sections volume volume f g mf mg K (ae_of_all _ hK)

end HalfSpaceKPZ.Polymer
