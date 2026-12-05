module

public import HalfSpaceKPZ.Polymer.RobinEndpointIncrement
public import HalfSpaceKPZ.Polymer.WalkKernelBounds

/-! # Common transition increments for the three discrete polymer sheets -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- The dimensionless kernel used on the terminal leg of a walk expansion. -/
@[expose] noncomputable def walkEndpointTransition (kind : WalkKind) (m : ℝ)
    (n : ℕ) (i j : ℤ) : ℝ :=
  (if forcedDeparture kind j then 2 else 1) * walkModelTransition kind m n i j

theorem walkModelEndpointFactor_mul_walkModelTransition (N : ℕ) (kind : WalkKind) (m : ℝ)
    (n : ℕ) (i : ℤ) (q : Site) :
    walkModelEndpointFactor N kind q * walkModelTransition kind m n i (position q) =
      (sqrt N/2) * walkEndpointTransition kind m n i (position q) := by
  unfold walkModelEndpointFactor walkEndpointTransition
  split <;> ring

theorem walkEndpointTransition_eq_walkModelTransition {kind : WalkKind} {m : ℝ}
    {n : ℕ} {i j : ℤ} (h : ¬ forcedDeparture kind j) :
    walkEndpointTransition kind m n i j = walkModelTransition kind m n i j := by
  simp [walkEndpointTransition,h]

theorem walkEndpointTransition_nonneg {m : ℝ} (hm : 0 ≤ m) (kind : WalkKind)
    (n : ℕ) (i j : ℤ) : 0 ≤ walkEndpointTransition kind m n i j := by
  unfold walkEndpointTransition
  exact mul_nonneg (by split <;> norm_num) (walkModelTransition_nonneg hm kind n i j)

theorem walkEndpointTransition_eq_zero_of_start_neg {kind : WalkKind} (h : kind ≠ .full)
    (m : ℝ) (n : ℕ) {i : ℤ} (hi : i < 0) (j : ℤ) : walkEndpointTransition kind m n i j = 0 := by
  cases kind with
  | full => exact (h rfl).elim
  | killed => simp [walkEndpointTransition,walkModelTransition,walkTransitionMass_killed_eq_zero_of_start_nonpos hi.le]
  | reflected => simp [walkEndpointTransition,walkModelTransition,
      reflectedTiltedTransition_eq_zero_of_negative m n i j (Or.inl hi)]

/-- Uniform point and total-mass bounds after terminal normalization. -/
theorem walkEndpointTransition_mass_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ (kind : WalkKind),
      let K := walkEndpointTransition kind (sqrt N/(sqrt N+A)) n
      (∀ i j, K i j ≤ C/sqrt n) ∧
      ∀ (S : Finset ℤ) (i : ℤ), (∑ j ∈ S, K i j) ≤ C ∧ (∑ j ∈ S, K j i) ≤ C := by
  obtain ⟨G,hG,hbound⟩ := walkModelTransition_le_gaussian A hT
  let C := 2*G*(1+sqrt (4*π))
  have hC₁ : 2*G ≤ C := by
    simpa only [C,mul_one] using mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (a := (1:ℝ)) (sqrt_nonneg (4*π))) (show 0 ≤ 2*G by positivity)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N n hN hn htime hlarge kind K
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hroot₁ : 1 ≤ sqrt (n:ℝ) := one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hK (i j : ℤ) : K i j ≤ 2*G/sqrt n * exp (-(1/(4*(n:ℝ)))*((j-i:ℤ):ℝ)^2) := by
    have h := hbound N n hN hlarge hn htime kind i j
    unfold K walkEndpointTransition
    obtain hh := mul_le_mul_of_nonneg_left h (by split <;> norm_num : 0 ≤ (if forcedDeparture kind j then (2:ℝ) else 1))
    refine hh.trans ?_
    have hEq : G/sqrt n*exp (-((j-i:ℤ):ℝ)^2/(4*(n:ℝ))) =
        G/sqrt n*exp (-(1/(4*(n:ℝ)))*((j-i:ℤ):ℝ)^2) := by congr 2; ring
    rw [hEq]
    calc
      _ ≤ 2*(G/sqrt n*exp (-(1/(4*(n:ℝ)))*((j-i:ℤ):ℝ)^2)) :=
        mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity)
      _ = _ := by ring
  constructor
  · intro i j
    refine (hK i j).trans ((mul_le_of_le_one_right (by positivity) ?_).trans
      (div_le_div_of_nonneg_right hC₁ (sqrt_nonneg _)))
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  · intro S i
    have hSum : (∑ j ∈ S, 2*G/sqrt n * exp (-(1/(4*(n:ℝ)))*((j-i:ℤ):ℝ)^2)) ≤ C := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_int_gaussian_sub_le S i (by positivity))
        (by positivity)).trans ?_
      rw [show π/(1/(4*(n:ℝ))) = (4*π)*(n:ℝ) by field_simp,sqrt_mul (by positivity : 0 ≤ 4*π)]
      have htemp : 1+sqrt (4*π)*sqrt (n:ℝ) ≤ (1+sqrt (4*π))*sqrt (n:ℝ) := by linarith
      calc
        _ ≤ (2*G/sqrt (n:ℝ))*((1+sqrt (4*π))*sqrt (n:ℝ)) :=
          mul_le_mul_of_nonneg_left htemp (by positivity)
        _ = _ := by unfold C; field_simp
    refine ⟨(Finset.sum_le_sum fun j _ ↦ hK i j).trans hSum,
      (Finset.sum_le_sum fun j _ ↦ ?_).trans hSum⟩
    have hsym : ((i-j:ℤ):ℝ)^2 = ((j-i:ℤ):ℝ)^2 := by push_cast; ring
    simpa only [hsym] using hK j i

private theorem killedTransition_comm (n : ℕ) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    walkTransitionMass .killed n i j = walkTransitionMass .killed n j i := by
  rw [walkTransitionMass_killed_of_nonneg hi hj,walkTransitionMass_killed_of_nonneg hj hi,
    show i-j = -(j-i) by ring,simpleWalkMass_neg,add_comm i j]

/-- Two time steps or two spatial steps preserve the polymer lattice parity.
The resulting transition increments are uniform on the diffusive window. -/
theorem walkEndpointTransition_increment_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ (kind : WalkKind) (i j : ℤ),
      (kind = .full ∨ (0 ≤ i ∧ 0 ≤ j)) →
      let m := sqrt (N:ℝ)/(sqrt N+A)
      let K := walkEndpointTransition kind m
      |K n (i+2) j-K n i j| ≤ C/(n:ℝ) ∧
      |K n i (j+2)-K n i j| ≤ C/(n:ℝ) ∧
      |K (n+2) i j-K n i j| ≤ C/((n:ℝ)*sqrt n) := by
  obtain ⟨C₁,hC₁,hspace⟩ := simpleWalkMass_abs_spatial_diff_le_gaussian
  obtain ⟨C₂,hC₂,htime⟩ := simpleWalkMass_abs_time_diff_le_gaussian
  obtain ⟨C₃,hC₃,hkspace⟩ := walkTransitionMass_killed_abs_spatial_diff_le
  obtain ⟨C₄,hC₄,hktime⟩ := walkTransitionMass_killed_abs_time_diff_le
  obtain ⟨C₅,hC₅,hrinc⟩ := robinEndpointTransition_increment_bounds A hT
  let C := C₁+C₂+C₃+C₄+C₅
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N n hN hn htimeN hlarge kind i j hpos m K
  have hle₁ : C₁ ≤ C := by dsimp [C]; linarith
  have hle₂ : C₂ ≤ C := by dsimp [C]; linarith
  have hle₃ : C₃ ≤ C := by dsimp [C]; linarith
  have hle₄ : C₄ ≤ C := by dsimp [C]; linarith
  have hle₅ : C₅ ≤ C := by dsimp [C]; linarith
  have hspace' (x : ℤ) : |simpleWalkMass n (x+2)-simpleWalkMass n x| ≤ C/(n:ℝ) := by
    refine (hspace n hn x).trans ((mul_le_of_le_one_right (by positivity) ?_).trans
      (div_le_div_of_nonneg_right hle₁ (Nat.cast_nonneg _)))
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  cases kind with
  | full =>
    have h₁ := hspace' (i-j)
    rw [show i-j+2 = -(j-(i+2)) by ring,show i-j = -(j-i) by ring,
      simpleWalkMass_neg,simpleWalkMass_neg] at h₁
    have h₂ := hspace' (j-i)
    rw [show j-i+2 = j+2-i by ring] at h₂
    have h₃ := (htime n hn (j-i)).trans ((mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
      (div_le_div_of_nonneg_right hle₂ (by positivity)))
    simpa only [K,walkEndpointTransition,forcedDeparture,ite_false,one_mul,walkModelTransition,
      walkTransitionMass_full] using And.intro h₁ (And.intro h₂ h₃)
  | killed =>
    obtain ⟨hi,hj⟩ := hpos.resolve_left (by intro h; cases h)
    have h₁ := hkspace n hn j i hj hi
    rw [killedTransition_comm n hj (show 0 ≤ i+2 by omega),killedTransition_comm n hj hi] at h₁
    have h₂ := hkspace n hn i j hi hj
    have h₃ := hktime n hn i j hi hj
    have hLift := div_le_div_of_nonneg_right hle₃ (Nat.cast_nonneg (α := ℝ) n)
    have hLiftT := div_le_div_of_nonneg_right hle₄ (show 0 ≤ (n:ℝ)*sqrt n by positivity)
    simpa only [K,walkEndpointTransition,forcedDeparture,ite_false,one_mul,walkModelTransition]
      using And.intro (h₁.trans hLift) (And.intro (h₂.trans hLift) (h₃.trans hLiftT))
  | reflected =>
    obtain ⟨hi,hj⟩ := hpos.resolve_left (by intro h; cases h)
    obtain ⟨h₁,h₂,h₃⟩ := hrinc N n hN hn htimeN hlarge i j hi hj
    have hLift := div_le_div_of_nonneg_right hle₅ (Nat.cast_nonneg (α := ℝ) n)
    have hLiftT := div_le_div_of_nonneg_right hle₅ (show 0 ≤ (n:ℝ)*sqrt n by positivity)
    simpa only [K,walkEndpointTransition,forcedDeparture,walkModelTransition,robinEndpointTransition]
      using And.intro (h₁.trans hLift) (And.intro (h₂.trans hLift) (h₃.trans hLiftT))

private theorem abs_sub_le_mul_of_steps (f : ℕ → ℝ) (q : ℕ) (C : ℝ)
    (h : ∀ j < q, |f (j+1)-f j| ≤ C) : |f q-f 0| ≤ q*C := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : f (q+1)-f 0 = (f (q+1)-f q)+(f q-f 0) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add (h q (Nat.lt_succ_self q))
      (ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj))).trans_eq ?_)
    push_cast
    ring

/-- Telescoping the parity-preserving step bounds controls displacements of
any even lattice size. -/
theorem walkEndpointTransition_displacement_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n q : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ (kind : WalkKind) (i j : ℤ),
      (kind = .full ∨ (0 ≤ i ∧ 0 ≤ j)) →
      let K := walkEndpointTransition kind (sqrt (N:ℝ)/(sqrt N+A))
      |K n (i+2*(q:ℤ)) j-K n i j| ≤ C*q/(n:ℝ) ∧
      |K n i (j+2*(q:ℤ))-K n i j| ≤ C*q/(n:ℝ) ∧
      (((n+2*q:ℕ):ℝ) ≤ T*N → |K (n+2*q) i j-K n i j| ≤ C*q/((n:ℝ)*sqrt n)) := by
  obtain ⟨C,hC,hInc⟩ := walkEndpointTransition_increment_bounds A hT
  refine ⟨C,hC,?_⟩
  intro N n q hN hn hshort hlarge kind i j hpos K
  have hleft (u : ℕ) : kind = .full ∨ (0 ≤ i+2*(u:ℤ) ∧ 0 ≤ j) :=
    hpos.imp_right fun ⟨hi,hj⟩ ↦ ⟨by omega,hj⟩
  have hright (u : ℕ) : kind = .full ∨ (0 ≤ i ∧ 0 ≤ j+2*(u:ℤ)) :=
    hpos.imp_right fun ⟨hi,hj⟩ ↦ ⟨hi,by omega⟩
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_,?_,?_⟩
  · have h := abs_sub_le_mul_of_steps (fun u ↦ K n (i+2*(u:ℤ)) j) q (C/(n:ℝ))
      (fun u _ ↦ by
        have h := (hInc N n hN hn hshort hlarge kind (i+2*(u:ℤ)) j (hleft u)).1
        simpa only [Nat.cast_succ, show ∀ z w : ℤ, z+2*(w+1) = z+2*w+2 by intros; ring, K] using h)
    simpa only [Nat.cast_zero,mul_zero,add_zero,← mul_div_assoc,mul_comm (q:ℝ) C] using h
  · have h := abs_sub_le_mul_of_steps (fun u ↦ K n i (j+2*(u:ℤ))) q (C/(n:ℝ))
      (fun u _ ↦ by
        have h := (hInc N n hN hn hshort hlarge kind i (j+2*(u:ℤ)) (hright u)).2.1
        simpa only [Nat.cast_succ, show ∀ z w : ℤ, z+2*(w+1) = z+2*w+2 by intros; ring, K] using h)
    simpa only [Nat.cast_zero,mul_zero,add_zero,← mul_div_assoc,mul_comm (q:ℝ) C] using h
  · intro hq
    have h := abs_sub_le_mul_of_steps (fun u ↦ K (n+2*u) i j) q (C/((n:ℝ)*sqrt n))
      (fun u hu ↦ by
        have htime : ((n+2*u:ℕ):ℝ) ≤ T*N :=
          (show ((n+2*u:ℕ):ℝ) ≤ (n+2*q:ℕ) by exact_mod_cast (by omega : n+2*u ≤ n+2*q)).trans hq
        have h := (hInc N (n+2*u) hN (by omega) htime hlarge kind i j hpos).2.2
        rw [show n+2*(u+1) = n+2*u+2 by omega]
        refine h.trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_)
        have hnu : (n:ℝ) ≤ (n+2*u:ℕ) := by exact_mod_cast (Nat.le_add_right n (2*u))
        exact mul_le_mul hnu (sqrt_le_sqrt hnu) (sqrt_nonneg _) (by positivity))
    simpa only [mul_zero,add_zero,← mul_div_assoc,mul_comm (q:ℝ) C] using h

private theorem sum_sq_sub_le_of_abs_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    {D M : ℝ} (hD : 0 ≤ D) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hDiff : ∀ i ∈ S, |f i-g i| ≤ D) (hfM : ∑ i ∈ S, f i ≤ M)
    (hgM : ∑ i ∈ S, g i ≤ M) : ∑ i ∈ S, (f i-g i)^2 ≤ 2*M*D := by
  calc
    _ ≤ ∑ i ∈ S, D*(f i+g i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← sq_abs (f i-g i),pow_two]
      exact mul_le_mul (hDiff i hi)
        ((abs_sub _ _).trans (by rw [abs_of_nonneg (hf i hi),abs_of_nonneg (hg i hi)]))
        (abs_nonneg _) hD
    _ = D*((∑ i ∈ S, f i)+(∑ i ∈ S, g i)) := by rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ D*(M+M) := mul_le_mul_of_nonneg_left (add_le_add hfM hgM) hD
    _ = _ := by ring

/-- Squared increments of a terminal leg, summed over its other endpoint.
Both spatial directions and the two ways of fixing an endpoint in a time
increment obey the same bounds. -/
theorem walkEndpointTransition_sum_sq_displacement_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n q : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ (kind : WalkKind) (S : Finset ℤ) (i : ℤ),
      (kind = .full ∨ (0 ≤ i ∧ ∀ j ∈ S, 0 ≤ j)) →
      let K := walkEndpointTransition kind (sqrt (N:ℝ)/(sqrt N+A))
      (∑ j ∈ S, (K n (i+2*(q:ℤ)) j-K n i j)^2) ≤ C*q/(n:ℝ) ∧
      (∑ j ∈ S, (K n j (i+2*(q:ℤ))-K n j i)^2) ≤ C*q/(n:ℝ) ∧
      (((n+2*q:ℕ):ℝ) ≤ T*N →
        (∑ j ∈ S, (K (n+2*q) i j-K n i j)^2) ≤ C*q/((n:ℝ)*sqrt n) ∧
        (∑ j ∈ S, (K (n+2*q) j i-K n j i)^2) ≤ C*q/((n:ℝ)*sqrt n)) := by
  obtain ⟨D,hD,hInc⟩ := walkEndpointTransition_displacement_bounds A hT
  obtain ⟨M,hM,hMass⟩ := walkEndpointTransition_mass_bounds A hT
  refine ⟨2*M*D,by positivity,?_⟩
  intro N n q hN hn hshort hlarge kind S i hpos K
  have hsN : 0 < sqrt (N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hm : 0 ≤ sqrt (N:ℝ)/(sqrt N+A) := div_nonneg hsN.le (by linarith [neg_abs_le A,abs_nonneg A])
  have hK (l : ℕ) (x y : ℤ) : 0 ≤ K l x y := walkEndpointTransition_nonneg hm kind l x y
  have hrows (l : ℕ) (hl : 0 < l) (hshort' : (l:ℝ) ≤ T*N) (x : ℤ) :
      (∑ j ∈ S, K l x j) ≤ M ∧ (∑ j ∈ S, K l j x) ≤ M :=
    (hMass N l hN hl hshort' hlarge kind).2 S x
  have hlo (j : ℤ) (hj : j ∈ S) : kind = .full ∨ (0 ≤ i ∧ 0 ≤ j) :=
    hpos.imp_right fun ⟨hi,h⟩ ↦ ⟨hi,h j hj⟩
  have hhi (j : ℤ) (hj : j ∈ S) : kind = .full ∨ (0 ≤ j ∧ 0 ≤ i) :=
    (hlo j hj).imp_right And.symm
  have hleft (x : ℤ) := (hrows n hn hshort x).1
  have hright (x : ℤ) := (hrows n hn hshort x).2
  refine ⟨?_,?_,?_⟩
  · refine (sum_sq_sub_le_of_abs_le S _ _ (by positivity : 0 ≤ D*q/(n:ℝ))
      (fun j _ ↦ hK n _ j) (fun j _ ↦ hK n i j)
      (fun j hj ↦ (hInc N n q hN hn hshort hlarge kind i j (hlo j hj)).1)
      (hleft _) (hleft _)).trans_eq (by ring)
  · refine (sum_sq_sub_le_of_abs_le S _ _ (by positivity : 0 ≤ D*q/(n:ℝ))
      (fun j _ ↦ hK n j _) (fun j _ ↦ hK n j i)
      (fun j hj ↦ (hInc N n q hN hn hshort hlarge kind j i (hhi j hj)).2.1)
      (hright _) (hright _)).trans_eq (by ring)
  · intro hq
    obtain ⟨htleft,htright⟩ := hrows (n+2*q) (by omega) hq i
    refine ⟨?_,?_⟩
    · refine (sum_sq_sub_le_of_abs_le S _ _ (by positivity : 0 ≤ D*q/((n:ℝ)*sqrt n))
        (fun j _ ↦ hK _ i j) (fun j _ ↦ hK n i j)
        (fun j hj ↦ (hInc N n q hN hn hshort hlarge kind i j (hlo j hj)).2.2 hq)
        htleft (hleft _)).trans_eq (by ring)
    · refine (sum_sq_sub_le_of_abs_le S _ _ (by positivity : 0 ≤ D*q/((n:ℝ)*sqrt n))
        (fun j _ ↦ hK _ j i) (fun j _ ↦ hK n j i)
        (fun j hj ↦ (hInc N n q hN hn hshort hlarge kind j i (hhi j hj)).2.2 hq)
        htright (hright _)).trans_eq (by ring)

/-- The terminal spatial difference has the usual square bounds of a
single transition and sharper bounds proportional to the displacement. -/
theorem walkEndpointTransition_terminal_spatial_square_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N n u : ℕ), 0 < N → (n:ℝ) ≤ T*N → 2* |A| ≤ sqrt N →
    ∀ (kind : WalkKind) (j : ℤ), (kind = .full ∨ 0 ≤ j) →
      let K := walkEndpointTransition kind (sqrt (N:ℝ)/(sqrt N+A)) n
      let Δ (i : ℤ) := K i (j+2*(u:ℤ))-K i j
      (∀ i, 0 < n → (Δ i)^2 ≤ C/(n:ℝ) ∧ (Δ i)^2 ≤ C*u/((n:ℝ)*sqrt n)) ∧
      ∀ S : Finset ℤ,
        (∑ i ∈ S, (Δ i)^2) ≤ (if n = 0 then C else C/sqrt n) ∧
        (0 < n → (∑ i ∈ S, (Δ i)^2) ≤ C*u/(n:ℝ)) := by
  obtain ⟨C₀,hC₀,hSq⟩ := walkModelTransition_sq_bounds A hT
  obtain ⟨G,hG,hMass⟩ := walkEndpointTransition_mass_bounds A hT
  obtain ⟨B,hB,hDisp⟩ := walkEndpointTransition_displacement_bounds A hT
  obtain ⟨D,hD,hSum⟩ := walkEndpointTransition_sum_sq_displacement_bounds A hT
  let C := 16*C₀+2*G*B+D
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hC : 1 ≤ C := by unfold C; nlinarith only [hC₀,hD,show 0 ≤ 2*G*B by positivity]
  have hCshort : 16*C₀ ≤ C := by unfold C; linarith only [hD,show 0 ≤ 2*G*B by positivity]
  have hCpoint : 2*G*B ≤ C := by unfold C; linarith only [hC₀,hD]
  have hClong : D ≤ C := by unfold C; linarith only [hC₀,show 0 ≤ 2*G*B by positivity]
  refine ⟨C,hC,?_⟩
  intro N n u hN hshort hlarge kind j hj K Δ
  let m := sqrt (N:ℝ)/(sqrt N+A)
  have hsN : 0 < sqrt (N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hm : 0 ≤ m := div_nonneg hsN.le (by linarith [neg_abs_le A,abs_nonneg A])
  have hpos (i l : ℤ) : 0 ≤ K i l := walkEndpointTransition_nonneg hm kind n i l
  let P := walkModelTransition kind m n
  have hnorm (i l : ℤ) : (K i l)^2 ≤ 4*(P i l)^2 := by
    change ((if forcedDeparture kind l then (2:ℝ) else 1)*P i l)^2 ≤ _
    split
    · ring_nf
      exact le_rfl
    · rw [one_mul]
      nlinarith only [sq_nonneg (P i l)]
  have hsq (i : ℤ) : (Δ i)^2 ≤ 8*((P i (j+2*(u:ℤ)))^2+(P i j)^2) := by
    unfold Δ
    have h₁ := hnorm i (j+2*(u:ℤ))
    have h₂ := hnorm i j
    nlinarith only [h₁,h₂,sq_nonneg (K i (j+2*(u:ℤ))+K i j)]
  have hzero (hnf : kind ≠ .full) {i : ℤ} (hi : i < 0) : Δ i = 0 := by
    unfold Δ K
    rw [walkEndpointTransition_eq_zero_of_start_neg hnf _ _ hi,
      walkEndpointTransition_eq_zero_of_start_neg hnf _ _ hi,sub_self]
  have hP := hSq N n hN hlarge hshort kind
  refine ⟨?_,?_⟩
  · intro i hn
    have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨?_,?_⟩
    · refine (hsq i).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (hP.1 i _ hn) (hP.1 i _ hn)) (by norm_num)).trans ?_)
      rw [← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hCshort]) hn₀.le
    · have hd' : |Δ i| ≤ B*u/(n:ℝ) := by
        by_cases hKind : kind = .full
        · exact (hDisp N n u hN hn hshort hlarge kind i j (Or.inl hKind)).2.1
        · by_cases hi : 0 ≤ i
          · exact (hDisp N n u hN hn hshort hlarge kind i j
              (Or.inr ⟨hi,hj.resolve_left hKind⟩)).2.1
          · rw [hzero hKind (lt_of_not_ge hi),abs_zero]
            positivity
      have hMass' := (hMass N n hN hn hshort hlarge kind).1
      have hAbs : |Δ i| ≤ 2*G/sqrt n := by
        unfold Δ
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hpos i _),abs_of_nonneg (hpos i _)]
        exact (add_le_add (hMass' i _) (hMass' i _)).trans_eq (by ring)
      rw [← sq_abs (Δ i),pow_two]
      refine (mul_le_mul hd' hAbs (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = (2*G*B)*u/((n:ℝ)*sqrt n) := by ring
        _ ≤ _ := by gcongr
  · intro S
    refine ⟨?_,?_⟩
    · have h : (∑ i ∈ S, (Δ i)^2) ≤ 8*((∑ i ∈ S, (P i (j+2*(u:ℤ)))^2)+(∑ i ∈ S, (P i j)^2)) := by
        rw [← Finset.sum_add_distrib,Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hsq i
      refine h.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (hP.2 S _).2 (hP.2 S _).2) (by norm_num)).trans ?_)
      split_ifs
      · linarith only [hCshort,hC₀]
      · rw [← add_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hCshort]) (sqrt_nonneg _)
    · intro hn
      have hFin (S' : Finset ℤ) (hS' : kind = .full ∨ (0 ≤ j ∧ ∀ i ∈ S', 0 ≤ i)) :
          (∑ i ∈ S', (Δ i)^2) ≤ C*u/(n:ℝ) := by
        refine ((hSum N n u hN hn hshort hlarge kind S' j hS').2.1.trans ?_)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hClong (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      by_cases hKind : kind = .full
      · exact hFin S (Or.inl hKind)
      · classical
        have hfilter : (∑ i ∈ S.filter (fun i ↦ 0 ≤ i), (Δ i)^2) = ∑ i ∈ S, (Δ i)^2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi ho ↦ ?_
          have hneg : i < 0 := lt_of_not_ge (fun hp ↦ ho (Finset.mem_filter.mpr ⟨hi,hp⟩))
          rw [hzero hKind hneg,zero_pow (by decide : 2 ≠ 0)]
        rw [← hfilter]
        exact hFin _ (Or.inr ⟨hj.resolve_left hKind,fun i hi ↦ (Finset.mem_filter.mp hi).2⟩)

end HalfSpaceKPZ.Polymer
