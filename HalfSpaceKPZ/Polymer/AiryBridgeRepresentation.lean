module

public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling
public import HalfSpaceKPZ.Probability.ConditionedTotalVariation

/-! # The close-gap graph and the bridge representation of DV Section 7 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Positions at all grid times for the first `n+1` lines, in descending rank order. -/
abbrev AiryBridgePins (n m : ℕ) := Fin (m+1) → Fin (n+1) → ℝ

/-- Bridge segments indexed by their time slab and rank. Time within each
segment is measured from the left grid point. -/
abbrev AiryBridgeSlabs (n m : ℕ) := Fin m → BrownianBridgeFamily (n+1)

/-- Edges in DV Definition 5.8 connect adjacent ranks with a close gap at
either endpoint of a time slab. -/
@[expose] def airyBridgeCloseEdge {n m : ℕ} (δ : ℝ) (z : AiryBridgePins n m)
    (r : Fin m) (i : Fin n) : Prop :=
  |z r.castSucc i.castSucc-z r.castSucc i.succ| ≤ δ ∨
  |z r.succ i.castSucc-z r.succ i.succ| ≤ δ

theorem isClosed_airyBridgeCloseEdge {n m : ℕ} (δ : ℝ) (r : Fin m) (i : Fin n) :
    IsClosed {z : AiryBridgePins n m | airyBridgeCloseEdge δ z r i} := by
  have h (j : Fin (m+1)) : Continuous (fun z : AiryBridgePins n m ↦ |z j i.castSucc-z j i.succ|) :=
    (((continuous_apply i.castSucc).comp (continuous_apply j : Continuous (fun z : AiryBridgePins n m ↦ z j))).sub
      ((continuous_apply i.succ).comp (continuous_apply j : Continuous (fun z : AiryBridgePins n m ↦ z j)))).abs
  exact (isClosed_le (h r.castSucc) continuous_const).union (isClosed_le (h r.succ) continuous_const)

/-- A connected component of the close-gap graph consists of consecutive
ranks for which every intervening edge is present. -/
@[expose] def airyBridgeSameComponent {n m : ℕ} (δ : ℝ) (z : AiryBridgePins n m) (r : Fin m)
    (i j : Fin (n+1)) : Prop :=
  ∀ a : Fin n, min i.val j.val ≤ a.val → a.val < max i.val j.val → airyBridgeCloseEdge δ z r a

/-- Conditioning on ordering only across the close edges imposes precisely
the hard ordering within the corresponding components. -/
theorem airyBridge_order_within_components_iff_close_edges {n m : ℕ} (δ : ℝ) (z : AiryBridgePins n m)
    (r : Fin m) (f : Fin (n+1) → ℝ) :
    (∀ i j : Fin (n+1), i < j → airyBridgeSameComponent δ z r i j → f j < f i) ↔
      ∀ a : Fin n, airyBridgeCloseEdge δ z r a → f a.succ < f a.castSucc := by
  constructor
  · intro h a ha
    refine h a.castSucc a.succ Fin.castSucc_lt_succ ?_
    intro b hb₀ hb₁
    have he : b = a := Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ, min_eq_left (Nat.le_succ _),
      max_eq_right (Nat.le_succ _)] at hb₀ hb₁; omega)
    simpa only [he] using ha
  · intro h i j hij hC
    have he (a b : Fin (n+1)) (hia : i ≤ a) (hbj : b ≤ j) (hab : a.val+1 = b.val) : f b < f a := by
      let c : Fin n := ⟨a.val, by have hb := b.isLt; omega⟩
      have hc := hC c (by rw [min_eq_left (show i.val ≤ j.val from hij.le)]; exact hia)
        (by rw [max_eq_right (show i.val ≤ j.val from hij.le)]; change a.val < j.val; omega)
      have h₁ : c.castSucc = a := Fin.ext rfl
      have h₂ : c.succ = b := Fin.ext hab
      simpa only [h₁,h₂] using h c hc
    have hInd (d : ℕ) (b : Fin (n+1)) (hb : b ≤ j) (hd : b.val = i.val+d) : f b ≤ f i := by
      induction d generalizing b with
      | zero =>
        have heq : b = i := Fin.ext (by simpa using hd)
        rw [heq]
      | succ d ih =>
        let a : Fin (n+1) := ⟨i.val+d, by have h := b.isLt; omega⟩
        exact (he a b (show i.val ≤ i.val+d by omega)
          hb (show i.val+d+1 = b.val by omega)).le.trans
          (ih a (show i.val+d ≤ j.val by omega) rfl)
    let i' : Fin (n+1) := ⟨j.val-1,by omega⟩
    have hh : i ≤ i' := by change i.val ≤ j.val-1; omega
    exact (he i' j hh le_rfl (by change j.val-1+1 = j.val; omega)).trans_le
      (hInd (i'.val-i.val) i' (show j.val-1 ≤ j.val by omega) (by omega))

/-- The line segment connecting the two endpoints of a bridge. -/
@[expose] def bridgePinLine (T : ℝ≥0) (a b : ℝ) (s : ℝ≥0) : ℝ :=
  a+(s:ℝ)/(T:ℝ)*(b-a)

theorem sub_bridgePinLine {T : ℝ≥0} (a b c d : ℝ) (s : ℝ≥0) :
    bridgePinLine T a b s-bridgePinLine T c d s =
      (1-(s:ℝ)/(T:ℝ))*(a-c)+(s:ℝ)/(T:ℝ)*(b-d) := by
  unfold bridgePinLine
  ring

theorem le_sub_bridgePinLine {T : ℝ≥0} (hT : 0 < T) {s : ℝ≥0} (hs : s ≤ T) {a b c d δ : ℝ}
    (h₀ : δ ≤ a-c) (h₁ : δ ≤ b-d) :
    δ ≤ bridgePinLine T a b s-bridgePinLine T c d s := by
  have hU : (s:ℝ)/(T:ℝ) ≤ 1 := (div_le_one (NNReal.coe_pos.mpr hT)).mpr hs
  have hL : 0 ≤ (s:ℝ)/(T:ℝ) := by positivity
  rw [sub_bridgePinLine]
  calc
    δ = (1-(s:ℝ)/(T:ℝ))*δ+(s:ℝ)/(T:ℝ)*δ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hU)) (mul_le_mul_of_nonneg_left h₁ hL)

/-- Staying within a tube around the linear interpolation of its pins. -/
@[expose] def bridgeStaysInTube (T : ℝ≥0) (a b w : ℝ) (f : C(ℝ≥0,ℝ)) : Prop :=
  ∀ s ≤ T, |f s-bridgePinLine T a b s| < w

/-- The relaxed bridge representation keeps the ordering conditions
only at the close edges. -/
@[expose] def airyBridgeCloseOrder {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    (z : AiryBridgePins n m) (f : AiryBridgeSlabs n m) : Prop :=
  ∀ r i, airyBridgeCloseEdge δ z r i → ∀ s ≤ T, f r i.succ s < f r i.castSucc s

/-- On each slab retain close-edge constraints above the cut and every
ordering constraint below it, including avoidance of the lower wall. -/
@[expose] def airyBridgeHybridOrder {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    (z : AiryBridgePins n m) (cut : Fin m → Fin (n+1)) (wall : Fin m → C(ℝ≥0,ℝ))
    (f : AiryBridgeSlabs n m) : Prop :=
  (∀ r (i : Fin n), i.succ < cut r → airyBridgeCloseEdge δ z r i → ∀ s ≤ T, f r i.succ s < f r i.castSucc s) ∧
  (∀ r (i : Fin n), cut r ≤ i.castSucc → ∀ s ≤ T, f r i.succ s < f r i.castSucc s) ∧
  (∀ r s, s ≤ T → wall r s < f r (Fin.last n) s)

/-- The true Gibbs constraints on all slabs. -/
@[expose] def airyBridgeFullOrder {n m : ℕ} (T : ℝ≥0) (wall : Fin m → C(ℝ≥0,ℝ))
    (f : AiryBridgeSlabs n m) : Prop :=
  (∀ r (i : Fin n), ∀ s ≤ T, f r i.succ s < f r i.castSucc s) ∧
    (∀ r s, s ≤ T → wall r s < f r (Fin.last n) s)

theorem airyBridgeFullOrder.hybrid {n m : ℕ} {T : ℝ≥0} {δ : ℝ} {z : AiryBridgePins n m}
    {cut : Fin m → Fin (n+1)} {wall : Fin m → C(ℝ≥0,ℝ)} {f : AiryBridgeSlabs n m}
    (h : airyBridgeFullOrder T wall f) : airyBridgeHybridOrder T δ z cut wall f :=
  ⟨fun r i _ _ ↦ h.1 r i,fun r i _ ↦ h.1 r i,h.2⟩

/-- DV's failure-event inclusion. The hybrid satisfies the full Gibbs
constraints if the upper bridges remain in their tubes and the lower
bridge at each cut stays a full gap below the upper pin line. -/
theorem airyBridgeFullOrder_of_hybrid_tubes {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    {z : AiryBridgePins n m} (hPins : ∀ j, Antitone (z j))
    {cut : Fin m → Fin (n+1)} {wall : Fin m → C(ℝ≥0,ℝ)} {f : AiryBridgeSlabs n m}
    (h : airyBridgeHybridOrder T δ z cut wall f)
    (hTube : ∀ (r : Fin m) (i : Fin (n+1)), i < cut r →
      bridgeStaysInTube T (z r.castSucc i) (z r.succ i) (δ/2) (f r i))
    (hCut : ∀ (r : Fin m) (i : Fin n), i.succ = cut r → ∀ s ≤ T,
      f r i.succ s ≤ bridgePinLine T (z r.castSucc i.castSucc) (z r.succ i.castSucc) s-δ) :
    airyBridgeFullOrder T wall f := by
  refine ⟨fun r i s hs ↦ ?_,h.2.2⟩
  by_cases hUpper : i.succ < cut r
  · by_cases hClose : airyBridgeCloseEdge δ z r i
    · exact h.1 r i hUpper hClose s hs
    · have h₁ := hTube r i.succ hUpper s hs
      have h₂ := hTube r i.castSucc (Fin.castSucc_lt_succ.trans hUpper) s hs
      have hDiff₀ := sub_nonneg.mpr (hPins r.castSucc (Fin.castSucc_le_succ i))
      have hDiff₁ := sub_nonneg.mpr (hPins r.succ (Fin.castSucc_le_succ i))
      have hFar₀ : δ < z r.castSucc i.castSucc-z r.castSucc i.succ := by
        refine lt_of_not_ge fun hl ↦ hClose (Or.inl ?_)
        simpa only [abs_of_nonneg hDiff₀] using hl
      have hFar₁ : δ < z r.succ i.castSucc-z r.succ i.succ := by
        refine lt_of_not_ge fun hl ↦ hClose (Or.inr ?_)
        simpa only [abs_of_nonneg hDiff₁] using hl
      have hGap := le_sub_bridgePinLine hT hs hFar₀.le hFar₁.le
      linarith only [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1,hGap]
  · by_cases hLower : cut r ≤ i.castSucc
    · exact h.2.1 r i hLower s hs
    · have hS : i.succ = cut r := Fin.ext (by
        have hᵤ : ¬ i.val+1 < (cut r).val := hUpper
        have hₗ : ¬ (cut r).val ≤ i.val := hLower
        change i.val+1 = (cut r).val
        omega)
      have hTube' := hTube r i.castSucc (hS ▸ Fin.castSucc_lt_succ) s hs
      linarith only [(abs_lt.mp hTube').1,hCut r i hS s hs,hδ]

end HalfSpaceKPZ.Polymer
