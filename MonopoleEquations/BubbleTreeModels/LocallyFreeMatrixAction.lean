import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open Metric Filter Set Topology
noncomputable section
namespace MonopoleEquations
namespace LocallyFreeMatrixAction

variable {r L : ℕ}

lemma act_apply (g : StandardInnerSpaceEnd r) (X : FrameSamples r L) (p : Fin r × Fin L) :
    FrameSamples.act g X p = ∑ b, g.entry p.1 b * X (b, p.2) := by
  simp [FrameSamples.act]

lemma entry_add (g h : StandardInnerSpaceEnd r) (a b : Fin r) : (g + h).entry a b = g.entry a b + h.entry a b := by
  simp [StandardInnerSpaceEnd.entry]
lemma entry_smul (c : ℝ) (g : StandardInnerSpaceEnd r) (a b : Fin r) : (c • g).entry a b = c * g.entry a b := by
  simp [StandardInnerSpaceEnd.entry]
lemma entry_sub (g h : StandardInnerSpaceEnd r) (a b : Fin r) : (g - h).entry a b = g.entry a b - h.entry a b := by
  simp [StandardInnerSpaceEnd.entry]
lemma entry_one (a b : Fin r) : (1 : StandardInnerSpaceEnd r).entry a b = if a = b then 1 else 0 := by
  simp [StandardInnerSpaceEnd.entry]

lemma act_one (X : FrameSamples r L) : FrameSamples.act 1 X = X := by
  ext p
  simp [act_apply, entry_one]

lemma act_sub_left (g h : StandardInnerSpaceEnd r) (X : FrameSamples r L) :
    FrameSamples.act (g - h) X = FrameSamples.act g X - FrameSamples.act h X := by
  ext p
  simp [act_apply, entry_sub, sub_mul, Finset.sum_sub_distrib]

lemma act_sub_right (g : StandardInnerSpaceEnd r) (X Y : FrameSamples r L) :
    FrameSamples.act g (X - Y) = FrameSamples.act g X - FrameSamples.act g Y := by
  ext p
  simp [act_apply, mul_sub, Finset.sum_sub_distrib]

def actLinearMap (Y : FrameSamples r L) : StandardInnerSpaceEnd r →ₗ[ℝ] FrameSamples r L where
  toFun g := FrameSamples.act g Y
  map_add' g h := by ext p; simp [act_apply, entry_add, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by ext p; simp [act_apply, entry_smul, mul_assoc, Finset.mul_sum]

lemma actLinearMap_apply (Y : FrameSamples r L) (g : StandardInnerSpaceEnd r) : actLinearMap Y g = FrameSamples.act g Y := rfl

lemma continuous_act (Y : FrameSamples r L) : Continuous fun g : StandardInnerSpaceEnd r => FrameSamples.act g Y :=
  (actLinearMap Y).continuous_of_finiteDimensional

lemma abs_entry_le_norm (g : StandardInnerSpaceEnd r) (a b : Fin r) : |g.entry a b| ≤ ‖g‖ := by
  have h1 : ‖g (EuclideanSpace.single b (1:ℝ)) a‖ ≤ ‖g (EuclideanSpace.single b (1:ℝ))‖ :=
    PiLp.norm_apply_le _ _
  have h2 := g.le_opNorm (EuclideanSpace.single b (1:ℝ))
  simp only [EuclideanSpace.norm_single, norm_one, mul_one] at h2
  simpa [StandardInnerSpaceEnd.entry, Real.norm_eq_abs] using h1.trans h2

lemma abs_apply_le_norm (X : FrameSamples r L) (p : Fin r × Fin L) : |X p| ≤ ‖X‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le X p

lemma norm_le_card_mul_of_abs_le {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i, |x i| ≤ B) : ‖x‖ ≤ Fintype.card ι * B := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hc : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · simp [h0]
    · have : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast h0
      nlinarith
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = Fintype.card ι * B ^ 2 := by simp
    _ ≤ (Fintype.card ι * B) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg B)

lemma norm_act_le (M : StandardInnerSpaceEnd r) (Z : FrameSamples r L) :
    ‖FrameSamples.act M Z‖ ≤ (Fintype.card (Fin r × Fin L) * r) * (‖M‖ * ‖Z‖) := by
  have hB : ∀ p, |FrameSamples.act M Z p| ≤ r * (‖M‖ * ‖Z‖) := by
    intro p
    rw [act_apply]
    calc |∑ b, M.entry p.1 b * Z (b, p.2)| ≤ ∑ b, |M.entry p.1 b * Z (b, p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin r, ‖M‖ * ‖Z‖ := Finset.sum_le_sum fun b _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_entry_le_norm _ _ _) (abs_apply_le_norm _ _) (abs_nonneg _) (norm_nonneg _)
      _ = r * (‖M‖ * ‖Z‖) := by simp
  have := norm_le_card_mul_of_abs_le _ _ (by positivity) hB
  rw [mul_assoc]; exact this

lemma actLinearMap_injective (X : FrameSamples r L)
    (hX : ∀ c : Fin r → ℝ, (∀ l, ∑ a, c a * X (a, l) = 0) → c = 0) :
    Function.Injective (actLinearMap X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  have hent : ∀ a b, M.entry a b = 0 := by
    intro a
    have := hX (fun b => M.entry a b) (fun l => by
      have := congrArg (fun W : FrameSamples r L => W (a, l)) hM
      simpa [actLinearMap_apply, act_apply] using this)
    intro b; exact congrFun this b
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.ext fun b => ?_
  ext a
  simpa [StandardInnerSpaceEnd.entry] using hent a b

lemma exists_norm_le_mul_norm_act (X : FrameSamples r L)
    (hX : ∀ c : Fin r → ℝ, (∀ l, ∑ a, c a * X (a, l) = 0) → c = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : StandardInnerSpaceEnd r, ‖M‖ ≤ K * ‖FrameSamples.act M X‖ := by
  obtain ⟨K, hK, hA⟩ := (actLinearMap X).injective_iff_antilipschitz.mp (actLinearMap_injective X hX)
  refine ⟨(K : ℝ), by exact_mod_cast hK, fun M => ?_⟩
  have := hA.le_mul_dist M 0
  rw [map_zero, dist_zero_right, dist_zero_right, actLinearMap_apply] at this
  exact this

lemma norm_le_two_mul_norm_act_of_norm_sub_le (X Y : FrameSamples r L) (K C δ : ℝ) (hK : 0 < K) (hC : 0 ≤ C)
    (hlow : ∀ M : StandardInnerSpaceEnd r, ‖M‖ ≤ K * ‖FrameSamples.act M X‖)
    (hup : ∀ (M : StandardInnerSpaceEnd r) (Z : FrameSamples r L), ‖FrameSamples.act M Z‖ ≤ C * (‖M‖ * ‖Z‖))
    (hY : ‖Y - X‖ ≤ δ) (hδ : K * C * δ ≤ 1/2) (M : StandardInnerSpaceEnd r) :
    ‖M‖ ≤ 2 * K * ‖FrameSamples.act M Y‖ := by
  have e : FrameSamples.act M X = FrameSamples.act M Y - FrameSamples.act M (Y - X) := by rw [act_sub_right]; abel
  have h1 := hlow M
  have h2 : ‖FrameSamples.act M X‖ ≤ ‖FrameSamples.act M Y‖ + C * (‖M‖ * δ) := by
    rw [e]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ((hup M _).trans ?_))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (norm_nonneg _)) hC
  have h3 := mul_le_mul_of_nonneg_left h2 hK.le
  have h4 := mul_le_mul_of_nonneg_right hδ (norm_nonneg M)
  nlinarith [norm_nonneg M]

lemma eq_zero_of_norm_exp_smul_sub_one_le (ξ : StandardInnerSpaceEnd r) (h : ∀ t : ℝ, ‖NormedSpace.exp (t • ξ) - 1‖ ≤ 1/2) :
    ξ = 0 := by
  have key : ∀ n : ℕ, ∀ t : ℝ, ‖NormedSpace.exp (t • ξ) - 1‖ ≤ (2/3:ℝ)^n * (1/2) := by
    intro n
    induction n with
    | zero => intro t; simpa using h t
    | succ n ih =>
      intro t
      set u := NormedSpace.exp (t • ξ) - 1 with hu
      have e2 : NormedSpace.exp ((2*t) • ξ) - 1 = u * u + (2:ℝ) • u := by
        have : (2*t) • ξ = t • ξ + t • ξ := by rw [two_mul, add_smul]
        have hb : ∀ x : StandardInnerSpaceEnd r, x ∈ Metric.eball (0 : StandardInnerSpaceEnd r) (NormedSpace.expSeries ℝ (StandardInnerSpaceEnd r)).radius :=
          fun x => (NormedSpace.expSeries_radius_eq_top ℝ (StandardInnerSpaceEnd r)).symm ▸ edist_lt_top _ _
        rw [this, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _) (hb _) (hb _),
          hu, two_smul]
        noncomm_ring
      have e3 : (2:ℝ) • u = (NormedSpace.exp ((2*t) • ξ) - 1) - u * u := by rw [e2]; abel
      have h2 := norm_sub_le (NormedSpace.exp ((2*t) • ξ) - 1) (u*u)
      rw [← e3, norm_smul] at h2
      have h3 : ‖u * u‖ ≤ ‖u‖ * ‖u‖ := norm_mul_le _ _
      have h4 : ‖u‖ ≤ 1/2 := h t
      have h5 := ih (2*t)
      have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg u)
      norm_num at h2
      rw [pow_succ]; nlinarith [norm_nonneg u]
  have hz : ∀ t : ℝ, NormedSpace.exp (t • ξ) = 1 := by
    intro t
    have hlim : Tendsto (fun n : ℕ => (2/3:ℝ)^n * (1/2)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2/3:ℝ) < 1)).mul_const (1/2:ℝ)
    have := ge_of_tendsto' hlim (fun n => key n t)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) ξ 0
  have hc : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • ξ)) 0 0 := by
    have : (fun u : ℝ => NormedSpace.exp (u • ξ)) = fun _ => 1 := funext hz
    rw [this]; exact hasDerivAt_const _ _
  have := hd.unique hc
  simpa using this

lemma exists_pos_eq_zero_of_exp_orbit_mem_closedBall (X : FrameSamples r L)
    (hX : ∀ c : Fin r → ℝ, (∀ l, ∑ a, c a * X (a, l) = 0) → c = 0) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ ≤ ε → ∀ Y ∈ closedBall X δ, ∀ ξ : StandardInnerSpaceEnd r,
      (∀ t : ℝ, FrameSamples.act (NormedSpace.exp (t • ξ)) Y ∈ closedBall X δ) → ξ = 0 := by
  obtain ⟨K, hK, hlow⟩ := exists_norm_le_mul_norm_act X hX
  set C : ℝ := Fintype.card (Fin r × Fin L) * r with hCdef
  have hC : 0 ≤ C := by positivity
  refine ⟨1 / (2 * K * C + 8 * K), by positivity, fun δ hδ hδε Y hY ξ hξ => ?_⟩
  have hm : δ * (2 * K * C + 8 * K) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδε
  have hKCδ : K * C * δ ≤ 1/2 := by nlinarith [mul_pos hK hδ]
  have hKδ : 4 * K * δ ≤ 1/2 := by nlinarith [mul_nonneg (mul_nonneg hK.le hC) hδ.le]
  have hY' : ‖Y - X‖ ≤ δ := by rw [mem_closedBall, dist_eq_norm] at hY; exact hY
  apply eq_zero_of_norm_exp_smul_sub_one_le
  intro t
  have hlow' := norm_le_two_mul_norm_act_of_norm_sub_le X Y K C δ hK hC hlow (fun M Z => norm_act_le M Z) hY' hKCδ
    (NormedSpace.exp (t • ξ) - 1)
  rw [act_sub_left, act_one] at hlow'
  have hd : ‖FrameSamples.act (NormedSpace.exp (t • ξ)) Y - Y‖ ≤ 2 * δ := by
    have h1 := hξ t
    rw [mem_closedBall, dist_eq_norm] at h1
    calc _ = ‖(FrameSamples.act (NormedSpace.exp (t • ξ)) Y - X) - (Y - X)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2*δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2*K)]

end LocallyFreeMatrixAction

open LocallyFreeMatrixAction in
theorem closedBallsNoOneParameterOrbits : ClosedBallsNoOneParameterOrbits := by
  intro r L F hF
  classical
  have hloc : ∀ X ∈ F, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ Y ∈ closedBall X δ, ∀ ξ : StandardInnerSpaceEnd r,
      (∀ t : ℝ, FrameSamples.act (NormedSpace.exp (t • ξ)) Y ∈ closedBall X δ) → ξ = 0 := by
    intro X hX
    obtain ⟨ε, hε, h⟩ := exists_pos_eq_zero_of_exp_orbit_mem_closedBall X (hF X hX)
    filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ using h δ hδ.1 hδ.2
  have hsep : ∀ X ∈ F, ∀ X' ∈ F, ∀ᶠ δ in 𝓝[>] (0:ℝ), X ≠ X' → 3 * δ < dist X X' := by
    intro X _ X' _
    by_cases hXX : X = X'
    · exact Eventually.of_forall fun _ h => absurd hXX h
    · have hpos : 0 < dist X X' / 3 := by have := dist_pos.mpr hXX; positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ _
      have := hδ.2; linarith
  have hall := (eventually_all_finset F).mpr fun X hX =>
    (hloc X hX).and ((eventually_all_finset F).mpr (hsep X hX))
  obtain ⟨δ, hδ, hδpos⟩ := (hall.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδpos, ?_⟩
  intro Y hY ξ _ horb
  simp only [mem_iUnion] at hY
  obtain ⟨X, hXF, hYX⟩ := hY
  obtain ⟨hl, hs⟩ := hδ X hXF
  set f : ℝ → FrameSamples r L := fun t => FrameSamples.act (NormedSpace.exp (t • ξ)) Y with hf
  have hfc : Continuous f := (continuous_act Y).comp (continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) ξ t).continuousAt)
  let S := f ⁻¹' closedBall X δ
  have hSc : IsClosed S := isClosed_closedBall.preimage hfc
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [hfc.continuousAt.preimage_mem_nhds (ball_mem_nhds (f t) hδpos)] with s hs'
    have hmem := horb s
    simp only [mem_iUnion] at hmem
    obtain ⟨X', hX'F, hsX'⟩ := hmem
    by_cases hXX : X = X'
    · subst hXX; exact hsX'
    · exfalso
      have h3 := hs X' hX'F hXX
      have d1 : dist (f s) X' ≤ δ := hsX'
      have d2 : dist (f s) (f t) < δ := hs'
      have d3 : dist (f t) X ≤ δ := ht
      have := dist_triangle4 X (f t) (f s) X'
      rw [dist_comm X (f t), dist_comm (f t) (f s)] at this
      linarith
  have hS0 : (0:ℝ) ∈ S := by
    show f 0 ∈ closedBall X δ
    simpa [hf, act_one] using hYX
  have hSu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨0, hS0⟩
  exact hl Y hYX ξ fun t => (show t ∈ S by rw [hSu]; trivial)

instance instFactClosedBallsNoOneParameterOrbits : Fact ClosedBallsNoOneParameterOrbits := ⟨closedBallsNoOneParameterOrbits⟩

end MonopoleEquations
