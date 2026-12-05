module

public import HalfSpaceKPZ.Polymer.WalkEndpointIncrement
public import HalfSpaceKPZ.Polymer.KernelChainBounds
import HalfSpaceKPZ.Polymer.BoundaryRenewalBounds

/-! # Reindexing chain estimates with one modified walk leg -/

public section

open Real
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem markFactor_left {α : Type*} {n : ℕ} (e : Fin (n+1))
    (W : Fin n → α → ℝ) (i : Fin n) (h : e.succAbove i < e) (x y : α) :
    directedMarkFactor e W (e.succAbove i) x y = W i y := by
  have hi : i.castSucc < e := by
    by_contra! hle
    have hs : e < i.succ := Fin.le_castSucc_iff.mp hle
    rw [Fin.succAbove_of_lt_succ _ _ hs] at h
    exact hs.not_gt h
  rw [Fin.succAbove_of_castSucc_lt _ _ hi]
  simp only [directedMarkFactor,dite_eq_left hi]
  rfl

private theorem markFactor_right {α : Type*} {n : ℕ} (e : Fin (n+1))
    (W : Fin n → α → ℝ) (i : Fin n) (h : e < e.succAbove i) (x y : α) :
    directedMarkFactor e W (e.succAbove i) x y = W i x := by
  have hi : e < i.succ := by
    by_contra! hle
    have hs : i.castSucc < e := Fin.castSucc_lt_iff_succ_le.mpr hle
    rw [Fin.succAbove_of_castSucc_lt _ _ hs] at h
    exact hs.not_gt h
  rw [Fin.succAbove_of_lt_succ _ _ hi]
  simp only [directedMarkFactor,dite_eq_right (not_lt_of_ge hi.le),dite_eq_left hi,Fin.pred_succ]

/-- Reindex mark tuples by leg durations and mark positions. The leg kernels
can depend on the leg index, so one of them can be an endpoint difference. -/
theorem sum_walkMarkChains_le {k : ℕ} (kind : WalkKind) {p q : Site} (hpq : time p ≤ time q)
    (V : Finset (Fin k → Site)) (hV : V ⊆ walkKernelTuples kind p q k)
    (D : Finset (Fin (k+1) → Fin (stepCount p q+1)))
    (hD : ∀ v ∈ V, ∀ d : Fin (k+1) → Fin (stepCount p q+1),
      (∀ e, (d e:ℕ) = markGap (time p) (time q) v e) → d ∈ D)
    (R : Fin (k+1) → ℕ → ℤ → ℤ → ℝ) (W : Fin k → ℤ → ℝ)
    (hR : ∀ e d i j, 0 ≤ R e d i j) (hW : ∀ e i, 0 ≤ W e i) :
    let S := (robinDepartureUniverse p q).image position
    (∑ v ∈ V, markedKernelChain (fun e ↦ R e (markGap (time p) (time q) v e)) W
      (position p) (position q) (fun i ↦ position (v i))) ≤
      ∑ d ∈ D, ∑ z : Fin k → ↥S,
        markedKernelChain (fun e ↦ R e (d e)) W (position p) (position q) (fun i ↦ (z i).val) := by
  classical
  intro S
  let F (t : (Fin (k+1) → Fin (stepCount p q+1)) × (Fin k → ↥S)) :=
    markedKernelChain (fun e ↦ R e (t.1 e)) W (position p) (position q) (fun i ↦ (t.2 i).val)
  have hwindow (v : ↥V) (i : Fin k) : time p ≤ time (v.val i) ∧ time (v.val i) < time q :=
    let h := (mem_walkKernelTuples.1 (hV v.property)).2.2 i
    ⟨h.1,h.2.1⟩
  have horder (v : ↥V) : StrictMono (fun i ↦ time (v.val i)) :=
    (mem_walkKernelTuples.1 (hV v.property)).2.1
  have hsum (v : ↥V) : (∑ e, markGap (time p) (time q) v.val e) = stepCount p q :=
    sum_markGap hpq (horder v) (hwindow v)
  let d (v : ↥V) (e : Fin (k+1)) : Fin (stepCount p q+1) :=
    ⟨markGap (time p) (time q) v.val e, Nat.lt_succ_of_le ((Finset.single_le_sum
      (f := markGap (time p) (time q) v.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)).trans_eq (hsum v))⟩
  let z (v : ↥V) (i : Fin k) : ↥S :=
    ⟨position (v.val i), Finset.mem_image_of_mem _ ((mem_walkKernelTuples.1 (hV v.property)).1 i)⟩
  let enc (v : ↥V) := (d v,z v)
  have hinj : Function.Injective enc := by
    intro v w h
    apply Subtype.ext
    funext e
    have ht := markTimes_eq_of_markGap_eq
      (markTimes_mono_adjacent hpq (horder v) (hwindow v))
      (markTimes_mono_adjacent hpq (horder w) (hwindow w))
      (fun i ↦ congrArg (fun t ↦ (t.1 i:ℕ)) h)
    have htime : time (v.val e) = time (w.val e) := by
      simpa only [markTimes,Fin.cons_succ,Fin.snoc_castSucc] using congrFun ht e.castSucc.succ
    have hpos : position (v.val e) = position (w.val e) := congrArg (fun t ↦ (t.2 e:ℤ)) h
    rw [← time_position_coordinates (v.val e),htime,hpos,time_position_coordinates]
  have henc (v : ↥V) : enc v ∈ D ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨hD v.val v.property (d v) (fun _ ↦ rfl),Finset.mem_univ _⟩
  have hF (t) : 0 ≤ F t :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hR _ _ _ _) (Finset.prod_nonneg fun _ _ ↦ hW _ _)
  calc
    _ = ∑ v : ↥V, F (enc v) := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ t ∈ D ×ˢ Finset.univ, F t := by
      apply Finset.sum_le_sum_of_injOn enc hinj.injOn _ (fun v _ ↦ le_rfl) (fun t _ _ ↦ hF t)
      intro t ht
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
      exact henc v
    _ = _ := Finset.sum_product ..

/-- With one bound per choice of longest gap, a modified leg can contribute
its improved point bound when it is longest, and its improved marginal bound
when it is retained. -/
theorem sum_markedKernelChains_fixedLength_le_of_legwise_caps {α : Type*} (S : Finset α)
    {k M ℓ : ℕ} (D : Finset (Fin (k+1) → Fin (M+1)))
    (R : Fin (k+1) → Fin (M+1) → α → α → ℝ) (W : Fin k → α → ℝ)
    (w : Fin (k+1) → Fin k → Fin (M+1) → ℝ) (C : Fin (k+1) → ℝ) (a : ℝ)
    (hC : ∀ e, 0 ≤ C e) (hD : ∀ d ∈ D, ∑ e, (d e:ℕ) = ℓ)
    (hR : ∀ e v x y, 0 ≤ R e v x y) (hW : ∀ i x, 0 ≤ W i x)
    (hw : ∀ e i v, 0 ≤ w e i v)
    (hrow : ∀ d ∈ D, ∀ e : Fin (k+1), (∀ j, d j ≤ d e) → ∀ i, e.succAbove i < e → ∀ x,
      (∑ y : ↥S, Real.exp (-(a*(d (e.succAbove i):ℕ))) * R (e.succAbove i) (d (e.succAbove i)) x y * W i y) ≤
        w e i (d (e.succAbove i)))
    (hcol : ∀ d ∈ D, ∀ e : Fin (k+1), (∀ j, d j ≤ d e) → ∀ i, e < e.succAbove i → ∀ y,
      (∑ x : ↥S, Real.exp (-(a*(d (e.succAbove i):ℕ))) * R (e.succAbove i) (d (e.succAbove i)) x y * W i x) ≤
        w e i (d (e.succAbove i)))
    (hgap : ∀ d ∈ D, ∀ e : Fin (k+1), (∀ j, d j ≤ d e) → ∀ x y,
      Real.exp (-(a*(d e:ℕ))) * R e (d e) x y ≤ C e) (x y : α) :
    (∑ d ∈ D, ∑ z : Fin k → ↥S,
      markedKernelChain (fun e ↦ R e (d e)) W x y (fun i ↦ z i)) ≤
      Real.exp (a*ℓ) * (∑ e : Fin (k+1), C e * ∏ i : Fin k, ∑ v, w e i v) := by
  classical
  let K (d : Fin (k+1) → Fin (M+1)) (j : Fin (k+1)) (u v : α) :=
    Real.exp (-(a*(d j:ℕ)))*R j (d j) u v
  let mass (d : Fin (k+1) → Fin (M+1)) :=
    ∑ z : Fin k → ↥S, markedKernelChain (K d) W x y (fun i ↦ z i)
  have hmass (d) : 0 ≤ mass d := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hR _ _ _ _))
      (Finset.prod_nonneg fun _ _ ↦ hW _ _)
  let isLongest (d : Fin (k+1) → Fin (M+1)) (e : Fin (k+1)) := ∀ i, d i ≤ d e
  have hsingle (d) : mass d ≤ ∑ e : Fin (k+1), if isLongest d e then mass d else 0 := by
    obtain ⟨e,he,_⟩ := exists_longest_gap (fun i ↦ (d i:ℕ))
    have he' : isLongest d e := fun i ↦ he i
    simpa only [ite_eq_left he'] using
      (Finset.single_le_sum (f := fun e ↦ if isLongest d e then mass d else 0)
        (fun _ _ ↦ by split_ifs <;> simp [hmass]) (Finset.mem_univ e))
  have hbound (d) (hd : d ∈ D) (e : Fin (k+1)) (he : isLongest d e) :
      mass d ≤ C e * ∏ i : Fin k, w e i (d (e.succAbove i)) := by
    let F (j : Fin (k+1)) (u v : α) := K d j u v * directedMarkFactor e W j u v
    let caps : Fin (k+1) → ℝ := e.insertNth (C e) (fun i ↦ w e i (d (e.succAbove i)))
    have hF (j u v) : 0 ≤ F j u v := by
      apply mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hR _ _ _ _))
      unfold directedMarkFactor
      split_ifs <;> first | exact hW _ _ | exact zero_le_one
    have hcaps (j : Fin (k+1)) : 0 ≤ caps j := by
      by_cases hj : j = e
      · subst j
        simpa [caps] using hC e
      · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [caps] using hw e i (d (e.succAbove i))
    have hrow' (j : Fin (k+1)) (hje : j < e) (u : α) :
        (∑ v : ↥S, F j u v) ≤ caps j := by
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hje.ne
      simpa [caps,F,K,markFactor_left e W i hje] using hrow d hd e he i hje u
    have hcol' (j : Fin (k+1)) (hej : e < j) (v : α) :
        (∑ u : ↥S, F j u v) ≤ caps j := by
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hej.ne'
      simpa [caps,F,K,markFactor_right e W i hej] using hcol d hd e he i hej v
    have hgap' (u v : α) : F e u v ≤ caps e := by
      simpa [F,K,caps,directedMarkFactor_gap] using hgap d hd e he u v
    have hchain := sum_chain_le_of_gap_cap S F caps e hF hcaps hrow' hcol' hgap' x y
    rw [Fin.prod_univ_succAbove _ e] at hchain
    refine le_trans ?_ (by simpa [caps] using hchain)
    apply le_of_eq
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    exact (prod_kernel_mul_directedMarkFactor e (K d) W x y (fun i ↦ (z i:α))).symm
  have hcap : (∑ d ∈ D, mass d) ≤ ∑ e : Fin (k+1), C e * ∏ i : Fin k, ∑ v, w e i v := by
    calc
      _ ≤ ∑ d ∈ D, ∑ e : Fin (k+1), if isLongest d e then mass d else 0 :=
        Finset.sum_le_sum fun d _ ↦ hsingle d
      _ = ∑ e : Fin (k+1), ∑ d ∈ D.filter (fun d ↦ isLongest d e), mass d := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        calc
          _ ≤ ∑ d ∈ D.filter (fun d ↦ isLongest d e), C e * ∏ i : Fin k, w e i (d (e.succAbove i)) :=
            Finset.sum_le_sum fun d hd ↦ hbound d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp hd).2
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (sum_gapConfigurations_le e _ (w e) (fun d hd ↦ hD d (Finset.mem_filter.mp hd).1) (hw e)) (hC e)
  calc
    _ = Real.exp (a*ℓ) * ∑ d ∈ D, mass d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hsum : (∑ e, ((d e:ℕ):ℝ)) = ℓ := by exact_mod_cast hD d hd
      have hexp : (∏ e, Real.exp (-(a*(d e:ℕ)))) = (Real.exp (a*ℓ))⁻¹ := by
        rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum,hsum,Real.exp_neg]
      simp only [markedKernelChain,K,Finset.prod_mul_distrib,hexp]
      field_simp [Real.exp_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap (Real.exp_nonneg _)

private theorem walkLegProduct_eq_prod {k : ℕ} (K : ℕ → ℤ → ℤ → ℝ) (d : Fin (k+1) → ℕ)
    (i j : ℤ) (z : Fin k → ℤ) :
    walkLegProduct K (d (Fin.last k)) j i (List.ofFn (fun e ↦ (d e.castSucc,z e))) =
      (let v : Fin (k+2) → ℤ := Fin.cons i (Fin.snoc (α := fun _ ↦ ℤ) z j)
        ∏ e : Fin (k+1), K (d e) (v e.castSucc) (v e.succ)) := by
  induction k generalizing i with
  | zero =>
    have hlast : (0 : Fin 1) = Fin.last 0 := Fin.last_zero.symm
    have hsnoc : Fin.snoc (α := fun _ ↦ ℤ) z j (0 : Fin 1) = j := by
      rw [hlast,Fin.snoc_last]
    simp [walkLegProduct,Fin.last,Fin.cons_succ,hsnoc]
  | succ k ih =>
    rw [List.ofFn_succ,walkLegProduct]
    dsimp only
    rw [Fin.prod_univ_succ]
    have hvec : Fin.snoc (α := fun _ ↦ ℤ) z j =
        Fin.cons (z 0) (Fin.snoc (α := fun _ ↦ ℤ) (fun e ↦ z e.succ) j) := by
      rw [Fin.cons_snoc_eq_snoc_cons]
      congr 1
      exact (Fin.cons_self_tail z).symm
    rw [hvec]
    simpa only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ,Fin.succ_last] using
      congrArg (fun r ↦ K (d 0) i (z 0)*r) (ih (fun e ↦ d e.succ) (z 0) (fun e ↦ z e.succ))

/-- For each ordered tuple, the marked prefix coefficient factors into the
untouched departure legs and one terminal-normalized leg. -/
theorem scaled_walkTupleKernel_eq_departures_mul_terminal {k N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) (v : Fin k → Site) :
    let d := markGap (time p) (time q) v
    let x : Fin (k+1) → ℤ := Fin.cons (position p) (fun e ↦ position (v e))
    (noiseCellCoefficient N)^k * walkTupleKernel N kind m p q v =
      (sqrt N/2) * (bulkWalkNoiseCoefficient N)^k *
        (∏ e : Fin k, walkModelTransition kind m (d e.castSucc) (x e.castSucc) (x e.succ)) *
        walkEndpointTransition kind m (d (Fin.last k)) (x (Fin.last k)) (position q) := by
  intro d x
  unfold walkTupleKernel
  have h := scaled_normalizedWalkLegProduct_eq_noise_coefficients hN (walkModelEndpointFactor N kind q)
    (walkModelTransition kind m) (time q-(List.ofFn v).foldl (fun _ u ↦ time u) (time p)).toNat
    (position p) (position q) (relativeMarks (time p) (List.ofFn v))
  have hlen : (relativeMarks (time p) (List.ofFn v)).length = k := by
    rw [relativeMarks_ofFn (time p) (time q),List.length_ofFn]
  rw [hlen] at h
  rw [h,← last_markGap,relativeMarks_ofFn (time p) (time q),walkLegProduct_eq_prod]
  dsimp only
  rw [Fin.prod_univ_castSucc]
  have hx : ∀ e : Fin (k+1),
      Fin.cons (α := fun _ ↦ ℤ) (position p) (Fin.snoc (fun e ↦ position (v e)) (position q)) e.castSucc = x e := by
    intro e
    refine Fin.cases ?_ (fun e ↦ ?_) e
    · rfl
    · simp [x,Fin.castSucc_succ]
  simp only [hx,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last]
  change walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N)^k *
      ((∏ e : Fin k, walkModelTransition kind m (d e.castSucc) (x e.castSucc) (x e.succ)) *
      walkModelTransition kind m (d (Fin.last k)) (x (Fin.last k)) (position q)) = _
  have hTerm := walkModelEndpointFactor_mul_walkModelTransition N kind m (d (Fin.last k))
    (x (Fin.last k)) q
  linear_combination ((bulkWalkNoiseCoefficient N)^k *
    (∏ e : Fin k, walkModelTransition kind m (d e.castSucc) (x e.castSucc) (x e.succ))) * hTerm

private theorem markGap_departure_eq {k : ℕ} (s t t' : ℤ) (v : Fin k → Site) (e : Fin k) :
    markGap s t v e.castSucc = markGap s t' v e.castSucc := by
  simp only [markGap,markTimes,Fin.cons_succ,Fin.snoc_castSucc]
  have h (u : ℤ) : (Fin.cons (α := fun _ ↦ ℤ) s (Fin.snoc (fun j ↦ time (v j)) u))
      e.castSucc.castSucc = Fin.cons (α := fun _ ↦ ℤ) s (fun j ↦ time (v j)) e.castSucc := by
    have hr (f : Fin (k+1)) : (Fin.cons (α := fun _ ↦ ℤ) s (Fin.snoc (fun j ↦ time (v j)) u))
        f.castSucc = Fin.cons (α := fun _ ↦ ℤ) s (fun j ↦ time (v j)) f := by
      refine Fin.cases rfl (fun j ↦ ?_) f
      simp [Fin.castSucc_succ]
    exact hr e.castSucc
  rw [h t,h t']

/-- For marks admitted by both endpoints, changing the terminal endpoint
changes only the terminal leg of the scaled chaos coefficient. -/
theorem scaled_walkTupleKernel_sub_terminal {k N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q q' : Site) (v : Fin k → Site) :
    let d := markGap (time p) (time q) v
    let d' := markGap (time p) (time q') v
    let x : Fin (k+1) → ℤ := Fin.cons (position p) (fun e ↦ position (v e))
    let K := walkEndpointTransition kind m
    (noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v) =
      (sqrt N/2) * (bulkWalkNoiseCoefficient N)^k *
        (∏ e : Fin k, walkModelTransition kind m (d e.castSucc) (x e.castSucc) (x e.succ)) *
        (K (d' (Fin.last k)) (x (Fin.last k)) (position q')-
          K (d (Fin.last k)) (x (Fin.last k)) (position q)) := by
  intro d d' x K
  rw [mul_sub,scaled_walkTupleKernel_eq_departures_mul_terminal hN,
    scaled_walkTupleKernel_eq_departures_mul_terminal hN]
  dsimp only [d,d',x,K]
  simp_rw [markGap_departure_eq (time p) (time q') (time q) v]
  ring

private theorem markGap_after_start_eq {k : ℕ} (s s' t : ℤ) (v : Fin k → Site) (e : Fin k) :
    markGap s t v e.succ = markGap s' t v e.succ := by
  simp only [markGap,markTimes,Fin.castSucc_succ,Fin.cons_succ]

/-- With at least one mark present, changing the initial endpoint changes
only the first leg of the scaled chaos coefficient. -/
theorem scaled_walkTupleKernel_sub_start {k N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p p' q : Site) (v : Fin (k+1) → Site) :
    let d := markGap (time p) (time q) v
    let d' := markGap (time p') (time q) v
    let K := walkModelTransition kind m
    let x (e : Fin (k+1)) := position (v e)
    (noiseCellCoefficient N)^(k+1) * (walkTupleKernel N kind m p' q v-walkTupleKernel N kind m p q v) =
      (sqrt N/2) * (bulkWalkNoiseCoefficient N)^(k+1) *
        (K (d' 0) (position p') (x 0)-K (d 0) (position p) (x 0)) *
        (∏ e : Fin k, K (d e.castSucc.succ) (x e.castSucc) (x e.succ)) *
        walkEndpointTransition kind m (d (Fin.last (k+1))) (x (Fin.last k)) (position q) := by
  intro d d' K x
  rw [mul_sub,scaled_walkTupleKernel_eq_departures_mul_terminal hN,
    scaled_walkTupleKernel_eq_departures_mul_terminal hN]
  dsimp only [d,d',x,K]
  simp only [Fin.prod_univ_succ,Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ,
    ← Fin.succ_last]
  simp_rw [markGap_after_start_eq (time p') (time p) (time q) v]
  ring

end HalfSpaceKPZ.Polymer
