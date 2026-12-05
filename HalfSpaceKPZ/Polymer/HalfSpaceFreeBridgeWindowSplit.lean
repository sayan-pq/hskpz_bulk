module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeBridgeFiniteLimit

/-! # Interior samples of a pinned bridge with moving total duration -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A lattice cut at limiting fraction `s`, leaving at least two edges on
its right for every row. The cap is inactive for all sufficiently large rows. -/
@[expose] def freeGammaLeftCutCount (s : ℝ) (q : ℕ) : ℕ :=
  min ⌊s*(q+1:ℕ)⌋₊ (q-1)

/-- A strictly interior deterministic sample fraction can be realized by
lattice windows whose physical durations converge to the expected split. -/
theorem tendsto_freeGammaLeftCutCount_duration {q : ℕ → ℕ} (hq : ∀ N, 0 < q N) {T : ℝ} (hT : 0 < T)
    (ht : Tendsto (fun N => freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 T))
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Tendsto (fun N => freeLogGammaMesh N*freeGammaLeftCutCount s (q N)) atTop (𝓝 (s*T)) := by
  let δ := freeLogGammaMesh
  let k (N : ℕ) := ⌊s*(q N+1:ℕ)⌋₊
  have hδ (N : ℕ) : 0 < δ N := by unfold δ freeLogGammaMesh; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ => le_max_right _ _) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  let e (N : ℕ) := δ N*(s*(q N+1:ℕ)-(k N:ℝ))
  have hErr (N : ℕ) : 0 ≤ e N ∧ e N ≤ δ N := by
    have hfloor := Nat.floor_le (mul_nonneg hs₀.le (Nat.cast_nonneg (q N+1)))
    have hceil := Nat.lt_floor_add_one (s*(q N+1:ℕ))
    change 0 ≤ δ N*(s*(q N+1:ℕ)-(k N:ℝ)) ∧ δ N*(s*(q N+1:ℕ)-(k N:ℝ)) ≤ δ N
    exact ⟨mul_nonneg (hδ N).le (sub_nonneg.mpr hfloor),
      mul_le_of_le_one_right (hδ N).le (by dsimp only [k]; linarith only [hceil])⟩
  have hElim : Tendsto e atTop (𝓝 0) := squeeze_zero (fun N => (hErr N).1) (fun N => (hErr N).2) hδlim
  have hk : Tendsto (fun N => δ N*k N) atTop (𝓝 (s*T)) := by
    have H := (ht.const_mul s).sub hElim
    rw [sub_zero] at H
    exact H.congr (fun N => by dsimp only [e]; ring)
  have hGap : Tendsto (fun N => (1-s)*(δ N*(q N+1:ℕ))-2*δ N) atTop (𝓝 ((1-s)*T)) := by
    simpa only [mul_zero,sub_zero] using (ht.const_mul (1-s)).sub (hδlim.const_mul 2)
  apply hk.congr'
  filter_upwards [hGap.eventually_const_lt (mul_pos (sub_pos.mpr hs₁) hT)] with N hN
  have hcut : s*(q N+1:ℕ) ≤ ((q N-1:ℕ):ℝ) := by
    apply (mul_le_mul_iff_of_pos_left (hδ N)).1
    rw [Nat.cast_sub (hq N),Nat.cast_one,Nat.cast_add,Nat.cast_one]
    have hN' : 0 < (1-s)*(δ N*((q N:ℝ)+1))-2*δ N := by
      simpa only [Nat.cast_add,Nat.cast_one] using hN
    nlinarith only [hN']
  have hkq : k N ≤ q N-1 := by
    exact_mod_cast (Nat.floor_le (mul_nonneg hs₀.le (Nat.cast_nonneg (q N+1)))).trans hcut
  unfold freeGammaLeftCutCount
  rw [show ⌊s*(q N+1:ℕ)⌋₊ = k N from rfl,min_eq_left hkq]

/-- Finite-dimensional convergence at all strictly interior limiting sample
fractions, for arbitrary moving total physical length and endpoint heights. -/
theorem tendsto_pinnedFreeGammaPathLaw_positions {J : Type*} [Fintype J]
    (initial : ℕ → Bool) (q : ℕ → ℕ) (hq : ∀ N, 0 < q N) (T : ℝ≥0) (hT : 0 < T)
    (ht : Tendsto (fun N => freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (T:ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (u : ℕ → J → Set.Icc (0:ℝ) 1) (u₀ : J → Set.Icc (0:ℝ) 1) (hu : ∀ j, Tendsto (fun N => u N j) atTop (𝓝 (u₀ j)))
    (hInterior : ∀ j, (u₀ j).val < 1) :
    Tendsto (fun N => (pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)).map
      (fun f j => f (u N j))) atTop
      (𝓝 (brownianPathLaw.toProbabilityMeasure.map (fun p j =>
        brownianBridgePath T a₀ b₀ p (T*(u₀ j).val.toNNReal)))) := by
  classical
  let D : Finset ℝ := insert 0 (Finset.univ.image fun j => (u₀ j).val)
  have hD : D.Nonempty := ⟨0,mem_insert_self _ _⟩
  let s := (D.max' hD+1)/2
  have hD₀ : 0 ≤ D.max' hD := Finset.le_max' _ _ (mem_insert_self _ _)
  have hD₁ : D.max' hD < 1 := by
    have hmem := D.max'_mem hD
    rcases Finset.mem_insert.mp hmem with hz | hj
    · rw [hz]; norm_num
    · obtain ⟨j,_,hj'⟩ := Finset.mem_image.mp hj
      rw [←hj']
      exact hInterior j
  have hs₀ : 0 < s := by dsimp [s]; linarith
  have hs₁ : s < 1 := by dsimp [s]; linarith
  have hs (j : J) : (u₀ j).val < s :=
    (Finset.le_max' D _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).trans_lt
      (by dsimp [s]; linarith)
  let m (N : ℕ) := freeGammaLeftCutCount s (q N)
  let n (N : ℕ) := q N-m N
  have hq' (N : ℕ) : m N ≤ q N-1 := min_le_right _ _
  have hn (N : ℕ) : 0 < n N := by dsimp [n]; have := hq' N; have := hq N; omega
  have hsum (N : ℕ) : m N+n N=q N := by dsimp [n]; have := hq' N; omega
  let L : ℝ≥0 := ⟨s*T,mul_nonneg hs₀.le T.property⟩
  let R : ℝ≥0 := ⟨(1-s)*T,mul_nonneg (sub_nonneg.mpr hs₁.le) T.property⟩
  have hLT : L+R=T := by apply NNReal.eq; change s*(T:ℝ)+(1-s)*(T:ℝ)=T; ring
  have hL : 0 < L := mul_pos hs₀ hT
  have hR : 0 < R := mul_pos (sub_pos.mpr hs₁) hT
  have hm : Tendsto (fun N => freeLogGammaMesh N*m N) atTop (𝓝 (L:ℝ)) :=
    tendsto_freeGammaLeftCutCount_duration hq hT ht hs₀ hs₁
  have hrem : Tendsto (fun N => freeLogGammaMesh N*(n N+1:ℕ)) atTop (𝓝 (R:ℝ)) := by
    have H := ht.sub hm
    have hT' : (T:ℝ)-(L:ℝ)=R := by change (T:ℝ)-s*(T:ℝ)=(1-s)*(T:ℝ); ring
    rw [hT'] at H
    apply H.congr
    intro N
    have he : (n N+1:ℕ)+m N=q N+1 := by have := hsum N; omega
    rw [←he,Nat.cast_add,mul_add,add_sub_cancel_right]
  have hI (j : J) : (u₀ j).val < (L:ℝ)/((L:ℝ)+R) := by
    have he : (L:ℝ)/((L:ℝ)+R)=s := by
      rw [←NNReal.coe_add,hLT]
      change s*(T:ℝ)/(T:ℝ)=s
      field_simp [(show (0:ℝ)<(T:ℝ) from hT).ne']
    rw [he]
    exact hs j
  have H := tendsto_pinnedFreeGammaPathLaw_positions_of_cut initial m n hn L R hL hR hm hrem
    a b a₀ b₀ ha hb u u₀ hu hI
  convert H using 2
  · rename_i N
    simp only [hsum N]
  · rw [hLT]

end HalfSpaceKPZ.Polymer
