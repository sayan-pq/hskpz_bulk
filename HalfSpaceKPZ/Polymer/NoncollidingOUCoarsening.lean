module

public import HalfSpaceKPZ.Polymer.NoncollidingOURefinement
public import HalfSpaceKPZ.Polymer.HermiteAiryApproximation

/-! # Exact finite subgrid restrictions for the OU chain -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Preorder Set Finset
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem measurable_ou_snoc {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (fun z : (Fin (k+1) → X) × X ↦ Fin.snoc (α := fun _ ↦ X) z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : (Fin (k+1) → X) × X → X))
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Restricting an OU chain to an increasing finite subgrid gives the
shorter chain with correlations multiplied over the retained gaps. -/
theorem noncollidingOUChain_map_increasingSubgrid (n : ℕ) (r q : ℕ → Ioo (0:ℝ) 1) {k : ℕ}
    (s : Fin (k+1) → ℕ) (hs : StrictMono s)
    (hq : ∀ i : Fin k, (q i.val : ℝ) =
      noncollidingOUIntervalCorrelation r (s i.castSucc) (s i.succ-s i.castSucc)) :
    (noncollidingOUChain n r).map (fun x j ↦ x (s j)) =
      (noncollidingOUChain n q).map (fun x (j : Fin (k+1)) ↦ x j.val) := by
  let X := Fin n → ℝ
  induction k with
  | zero =>
    let E (x : X) (_ : Fin 1) := x
    have mE : Measurable E := Measurable.of_eval fun _ ↦ measurable_id
    have h1 : (fun (x : ℕ → X) (j : Fin 1) ↦ x (s j)) = E ∘ (fun x ↦ x (s 0)) := by
      funext x j
      rw [Subsingleton.elim j (0 : Fin 1)]
      rfl
    have h2 : (fun (x : ℕ → X) (j : Fin 1) ↦ x j.val) = E ∘ (fun x ↦ x 0) := by
      funext x j
      rw [Subsingleton.elim j (0 : Fin 1)]
      rfl
    rw [h1,h2,← Measure.map_map mE (measurable_pi_apply (s 0)),
      ← Measure.map_map mE (measurable_pi_apply 0),noncollidingOUChain_map_eval,
      noncollidingOUChain_map_eval]
  | succ k ih =>
    let s' (i : Fin (k+1)) := s i.castSucc
    have hs' : StrictMono s' := hs.comp Fin.strictMono_castSucc
    have hq' (i : Fin k) : (q i.val : ℝ) =
        noncollidingOUIntervalCorrelation r (s' i.castSucc) (s' i.succ-s' i.castSucc) := by
      simpa only [s',Fin.val_castSucc,Fin.castSucc_succ] using hq i.castSucc
    let a := s' (Fin.last k)
    let b := s (Fin.last (k+1))
    have hab : a < b := hs (Fin.castSucc_lt_last _)
    let m := b-a-1
    have hem : m+1 = b-a := by dsimp [m]; omega
    have heb : a+m+1 = b := by omega
    have hm : (q k : ℝ) = noncollidingOUIntervalCorrelation r a (m+1) := by
      rw [hem]
      simpa only [Fin.val_last,Fin.succ_last,a,b,s'] using hq (Fin.last k)
    let K := noncollidingOUKernel n (q k)
    have : IsMarkovKernel K := isMarkovKernel_noncollidingOUKernel n (q k).property.1 (q k).property.2
    let U (x : ℕ → X) (i : Fin (k+1)) := x (s' i)
    let V (x : ℕ → X) (i : Fin (k+1)) := x i.val
    have mU : Measurable U := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have mV : Measurable V := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hSmall : (noncollidingOUChain n r).map U = (noncollidingOUChain n q).map V :=
      ih s' hs' hq'
    apply Measure.ext_of_lintegral
    intro f mf
    let R (x : ℕ → X) (i : Fin (k+2)) := x (s i)
    let Q (x : ℕ → X) (i : Fin (k+2)) := x i.val
    have mR : Measurable R := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have mQ : Measurable Q := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    change (∫⁻ z, f z ∂(noncollidingOUChain n r).map R) =
      ∫⁻ z, f z ∂(noncollidingOUChain n q).map Q
    rw [lintegral_map mf mR,lintegral_map mf mQ]
    let g (z : Fin (k+1) → X) := ∫⁻ y, f (Fin.snoc (α := fun _ ↦ X) z y) ∂K (z (Fin.last k))
    have mg : Measurable g := by
      let κ := K.comap (fun z : Fin (k+1) → X ↦ z (Fin.last k)) (measurable_pi_apply _)
      have mF := mf.comp (measurable_ou_snoc (X := X) k)
      exact mF.lintegral_kernel_prod_right' (κ := κ)
    have hRU : (∫⁻ x, f (R x) ∂noncollidingOUChain n r) =
        ∫⁻ x, g (U x) ∂noncollidingOUChain n r := by
      let E (z : ↥(Finset.Iic a) → X) (i : Fin (k+1)) :=
        z ⟨s' i,Finset.mem_Iic.mpr (hs'.monotone (Fin.le_last i))⟩
      have mE : Measurable E := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      let F (p : (↥(Finset.Iic a) → X) × X) := f (Fin.snoc (α := fun _ ↦ X) (E p.1) p.2)
      have mF : Measurable F := (mf.comp (measurable_ou_snoc k)).comp
        ((mE.comp measurable_fst).prodMk measurable_snd)
      have h := lintegral_noncollidingOUChain_interval r a m mF
      rw [heb,← hm] at h
      have hSnoc (x : ℕ → X) : Fin.snoc (α := fun _ ↦ X) (U x) (x b) = R x := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
      have hF (x : ℕ → X) : F (frestrictLe a x,x b) = f (R x) := congrArg f (hSnoc x)
      have hG (x : ℕ → X) : (∫⁻ y, F (frestrictLe a x,y) ∂K (x a)) = g (U x) := rfl
      change (∫⁻ x, F (frestrictLe a x,x b) ∂noncollidingOUChain n r) =
        ∫⁻ x, ∫⁻ y, F (frestrictLe a x,y) ∂K (x a) ∂noncollidingOUChain n r at h
      exact (lintegral_congr hF).symm.trans (h.trans (lintegral_congr hG))
    have hQV : (∫⁻ x, f (Q x) ∂noncollidingOUChain n q) =
        ∫⁻ x, g (V x) ∂noncollidingOUChain n q := by
      let E (z : ↥(Finset.Iic k) → X) (i : Fin (k+1)) :=
        z ⟨i.val,Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
      have mE : Measurable E := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      let F (p : (↥(Finset.Iic k) → X) × X) := f (Fin.snoc (α := fun _ ↦ X) (E p.1) p.2)
      have mF : Measurable F := (mf.comp (measurable_ou_snoc k)).comp
        ((mE.comp measurable_fst).prodMk measurable_snd)
      have h := lintegral_noncollidingOUChain_prefix_step q k mF
      have hSnoc (x : ℕ → X) : Fin.snoc (α := fun _ ↦ X) (V x) (x (k+1)) = Q x := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]
          rfl
        · rw [Fin.snoc_castSucc]
          rfl
      have hF (x : ℕ → X) : F (frestrictLe k x,x (k+1)) = f (Q x) := congrArg f (hSnoc x)
      have hG (x : ℕ → X) : (∫⁻ y, F (frestrictLe k x,y) ∂K (x k)) = g (V x) := rfl
      simpa only [hF,hG,K] using h
    rw [hRU,hQV,← lintegral_map mg mU,← lintegral_map mg mV,hSmall]

/-- Over several observed times, the product of consecutive Hermite
correlations is the OU correlation of the full elapsed time. -/
theorem hermiteSoftEdgeCorrelations_interval (n : ℕ) {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) {a b : Fin (k+1)} (hab : a < b) :
    noncollidingOUIntervalCorrelation (hermiteSoftEdgeCorrelations n t ht) a.val (b.val-a.val) =
      Real.exp (-(hermiteSoftEdgeTimeMesh (n+1)*(t b-t a))) := by
  let τ (j : ℕ) : ℝ := if h : j < k+1 then t ⟨j,h⟩ else 0
  let d := hermiteSoftEdgeTimeMesh (n+1)
  have hτa : τ a.val = t a := by dsimp only [τ]; rw [dite_eq_left a.isLt]
  have hτb : τ b.val = t b := by dsimp only [τ]; rw [dite_eq_left b.isLt]
  have hstep (j : ℕ) (hj : j ∈ range (b.val-a.val)) :
      (hermiteSoftEdgeCorrelations n t ht (a.val+j) : ℝ) =
        Real.exp (-(d*(τ (a.val+j+1)-τ (a.val+j)))) := by
    have hj' : j < b.val-a.val := Finset.mem_range.mp hj
    have hA : a.val+j+1 < k+1 := by have := b.isLt; omega
    have hB : a.val+j < k+1 := by omega
    simp only [hermiteSoftEdgeCorrelations,dite_eq_left hA,dite_eq_left hB,τ,d]
  have hsum : (∑ j ∈ range (b.val-a.val), (τ (a.val+j+1)-τ (a.val+j))) = t b-t a := by
    have hl : a.val+(b.val-a.val) = b.val := by exact Nat.add_sub_of_le hab.le
    simpa only [Nat.add_assoc,Nat.add_zero,hl,hτa,hτb] using
      Finset.sum_range_sub (fun j : ℕ ↦ τ (a.val+j)) (b.val-a.val)
  unfold noncollidingOUIntervalCorrelation
  rw [Finset.prod_congr rfl hstep,← Real.exp_sum]
  congr 1
  simp only [← neg_mul,← Finset.mul_sum,hsum,d]

/-- The physical OU configurations underlying a larger Hermite observation
grid have exactly the smaller grid's law at the retained labels. -/
theorem hermiteSoftEdgeOUChain_map_subgrid (N n : ℕ) {j k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (e : Fin (j+1) ↪o Fin (k+1)) :
    (noncollidingOUChain N (hermiteSoftEdgeCorrelations n t ht)).map
        (fun x (i : Fin (j+1)) ↦ x (e i).val) =
      (noncollidingOUChain N
        (hermiteSoftEdgeCorrelations n (t ∘ e) (ht.comp e.strictMono))).map
        (fun x (i : Fin (j+1)) ↦ x i.val) := by
  apply noncollidingOUChain_map_increasingSubgrid
  · intro i j hij
    exact e.strictMono hij
  · intro i
    rw [hermiteSoftEdgeCorrelations_interval n t ht (e.strictMono (Fin.castSucc_lt_succ (i := i)))]
    have hi : i.val+1 < j+1 := i.succ.isLt
    simp only [hermiteSoftEdgeCorrelations,dite_eq_left hi,Function.comp_apply]
    rfl

end HalfSpaceKPZ.Polymer
