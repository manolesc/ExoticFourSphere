import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace IntertwiningCoeffBounds

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem iteratedCovariantDerivAlong_append (e : Frame) (Γ : Connection W) (I J : List (Fin 4)) (u : RealFourSpace → W) :
    iteratedCovariantDerivAlong e Γ (I ++ J) u = iteratedCovariantDerivAlong e Γ I (iteratedCovariantDerivAlong e Γ J u) := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [List.cons_append, iteratedCovariantDerivAlong, ih]

theorem covariantDerivAlong_congr (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {f g : RealFourSpace → W}
    (h : EqOn f g U) (i : Fin 4) : EqOn (covariantDerivAlong e Γ i f) (covariantDerivAlong e Γ i g) U := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := h.eventuallyEq_of_mem (hU.mem_nhds hx)
  simp only [covariantDerivAlong, Frame.directionalDeriv, hev.fderiv_eq, h hx]

theorem iteratedCovariantDerivAlong_congr (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {f g : RealFourSpace → W}
    (h : EqOn f g U) (I : List (Fin 4)) : EqOn (iteratedCovariantDerivAlong e Γ I f) (iteratedCovariantDerivAlong e Γ I g) U := by
  induction I with
  | nil => exact h
  | cons i I ih => exact covariantDerivAlong_congr e Γ hU ih i

theorem differentiableAt_of_contDiffOn_of_isOpen {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace} (hU : IsOpen U)
    {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem covariantDerivAlong_add (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {f g : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (i : Fin 4) :
    EqOn (covariantDerivAlong e Γ i fun y => f y + g y) (fun y => covariantDerivAlong e Γ i f y + covariantDerivAlong e Γ i g y) U := by
  intro x hx
  have h1 : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_fun_add (differentiableAt_of_contDiffOn_of_isOpen hU hf hx) (differentiableAt_of_contDiffOn_of_isOpen hU hg hx)
  simp only [covariantDerivAlong, Frame.directionalDeriv, h1, add_apply, map_add]
  abel

theorem iteratedCovariantDerivAlong_add [Fact CovariantDerivCommutatorIdentities] (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) {f g : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (I : List (Fin 4)) :
    EqOn (iteratedCovariantDerivAlong e Γ I fun y => f y + g y) (fun y => iteratedCovariantDerivAlong e Γ I f y + iteratedCovariantDerivAlong e Γ I g y) U := by
  induction I with
  | nil => intro x _; rfl
  | cons i I ih =>
    have hc := (Fact.out : CovariantDerivCommutatorIdentities)
    exact (covariantDerivAlong_congr e Γ he.isOpen ih i).trans
      (covariantDerivAlong_add e Γ he.isOpen ((hc W e U Γ f he hΓ hf).1 I) ((hc W e U Γ g he hΓ hg).1 I) i)

theorem covariantDerivAlong_map_eq_add (e : Frame) (Γ : Connection W) (Γ' : Connection W') {U : Set RealFourSpace} (hU : IsOpen U)
    {L : RealFourSpace → W →L[ℝ] W'} {u : RealFourSpace → W} (hL : ContDiffOn ℝ ∞ L U) (hu : ContDiffOn ℝ ∞ u U)
    (hI : ∀ x i v, Γ' x i (L x v) = L x (Γ x i v)) (i : Fin 4) :
    EqOn (covariantDerivAlong e Γ' i fun y => L y (u y))
      (fun y => e.directionalDeriv i L y (u y) + L y (covariantDerivAlong e Γ i u y)) U := by
  intro x hx
  have h1 := fderiv_clm_apply (differentiableAt_of_contDiffOn_of_isOpen hU hL hx) (differentiableAt_of_contDiffOn_of_isOpen hU hu hx)
  simp only [covariantDerivAlong, Frame.directionalDeriv, h1, hI, add_apply, map_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

end

section
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def IntertwinesConnections (Γ : ι → Connection W) (Γ' : ι → Connection W') (T : W →L[ℝ] W') : Prop :=
  ∀ n x i v, Γ' n x i (T v) = T (Γ n x i v)

theorem intertwinesConnections_directionalDeriv {Γ : ι → Connection W} {Γ' : ι → Connection W'} {L : RealFourSpace → W →L[ℝ] W'}
    (h : ∀ x, IntertwinesConnections Γ Γ' (L x)) (e : Frame) (j : Fin 4) (x : RealFourSpace) : IntertwinesConnections Γ Γ' (e.directionalDeriv j L x) := by
  by_cases hd : DifferentiableAt ℝ L x
  · intro n y i v
    let Λ : (W →L[ℝ] W') →L[ℝ] W' :=
      (Γ' n y i) ∘L (ContinuousLinearMap.apply ℝ W' v) -
        ContinuousLinearMap.apply ℝ W' (Γ n y i v)
    have h0 : (fun z => Λ (L z)) = fun _ => 0 := by
      funext z
      simp [Λ, h z n y i v]
    have h1 : HasFDerivAt (fun z => Λ (L z)) (Λ ∘L fderiv ℝ L x) x :=
      Λ.hasFDerivAt.comp x hd.hasFDerivAt
    rw [h0] at h1
    have h2 := h1.unique (hasFDerivAt_const (0 : W') x)
    have h3 := congrArg (fun T : RealFourSpace →L[ℝ] W' => T (e.basisVector j x)) h2
    simpa [Λ, Frame.directionalDeriv, sub_eq_zero] using h3
  · intro n y i v
    simp [Frame.directionalDeriv, fderiv_zero_of_not_differentiableAt hd]

theorem contDiffOn_of_uniformContDiffBound {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {V : ι → Set E} {k : ℕ} {f : ι → E → A} (h : UniformContDiffBound ⊤ V k f) (n : ι) :
    ContDiffOn ℝ ∞ (f n) (V n) := by
  obtain ⟨_, hC⟩ := h
  exact (eventually_top.1 hC n).2.1

theorem uniformContDiffBound_directionalDeriv [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] {U : ι → Set RealFourSpace} {e : ι → Frame} (hF : UniformlyBoundedFrames ⊤ U e)
    {L : ι → RealFourSpace → W →L[ℝ] W'} (hL : ∀ k, UniformContDiffBound ⊤ U k L) (j : Fin 4) (k : ℕ) :
    UniformContDiffBound ⊤ U k fun n x => (e n).directionalDeriv j (L n) x := by
  have hc := (Fact.out : UniformContDiffBoundClosure)
  have hv : UniformContDiffBound ⊤ U k fun n x => (e n).basisVector j x :=
    (hc ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) RealFourSpace RealFourSpace ⊤ U).2.2.2.1 k
      (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single j (1 : ℝ))) e
      ((((Fact.out : CovariantCoordinateBounds) ι W ⊤ U e hF).1 k).1)
  have hd : UniformContDiffBound ⊤ U k fun n => fderiv ℝ (L n) :=
    (((hc ι RealFourSpace (W →L[ℝ] W') RealFourSpace RealFourSpace ⊤ U).2.2.2.2.2.2.1 k L).1 (hL (k + 1))).2
  exact (hc ι RealFourSpace (RealFourSpace →L[ℝ] (W →L[ℝ] W')) RealFourSpace (W →L[ℝ] W') ⊤ U).2.2.2.2.1 k
    (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] (W →L[ℝ] W'))) _ _ hd hv

theorem norm_iteratedCovariantDerivAlong_map_le_pow [Fact CovariantDerivCommutatorIdentities] [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact HasWeightLinearityRules] (F : FramedScaleFamily ι)
    (Γ : ι → Connection W) (Γ' : ι → Connection W') (hJ : ∀ n d x t, F.jetBound n d x t → 1 ≤ t)
    (hF : UniformlyBoundedFrames ⊤ F.domain F.frame) (hΓ' : ∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n)) (k : ℕ) :
    ∀ (L : ι → RealFourSpace → W →L[ℝ] W'), (∀ k, UniformContDiffBound ⊤ F.domain k L) → (∀ n x, IntertwinesConnections Γ Γ' (L n x)) →
    ∀ (u : ι → RealFourSpace → W) (w d : ℕ), F.HasWeight Γ u w d → ∃ C : ℝ, ∀ n, ∀ x ∈ F.domain n, ∀ t,
      F.jetBound n (d + k) x t → ∀ I : List (Fin 4), I.length = k →
      ‖iteratedCovariantDerivAlong (F.frame n) (Γ' n) I (fun y => L n y (u n y)) x‖ ≤ C * t ^ (w + k) := by
  induction k with
  | zero =>
    intro L hL _ u w d hu
    obtain ⟨C₀, hC₀⟩ := hL 0
    obtain ⟨C, hC⟩ := hu.norm_iteratedCovariantDeriv_le 0
    refine ⟨C₀ * C, fun n x hx t hJ' I hI => ?_⟩
    obtain rfl : I = [] := List.length_eq_zero_iff.1 hI
    have h1 : ‖L n x‖ ≤ C₀ := by
      simpa using (eventually_top.1 hC₀ n).2.2 0 le_rfl x hx
    have h2 : ‖u n x‖ ≤ C * t ^ (w + 0) := hC n x hx t hJ' [] rfl
    calc ‖L n x (u n x)‖ ≤ ‖L n x‖ * ‖u n x‖ := (L n x).le_opNorm _
      _ ≤ C₀ * (C * t ^ (w + 0)) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C₀ * C * t ^ (w + 0) := by ring
  | succ k ih =>
    intro L hL hI u w d hu
    have hu1 : ∀ j, F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) j (u n)) (w + 1) (d + 1) := fun j =>
      ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.2.2 u w d j hu
    have hdL : ∀ j k, UniformContDiffBound ⊤ F.domain k fun n x => (F.frame n).directionalDeriv j (L n) x := fun j k => uniformContDiffBound_directionalDeriv hF hL j k
    have hdI : ∀ j n x, IntertwinesConnections Γ Γ' ((F.frame n).directionalDeriv j (L n) x) := fun j n x =>
      intertwinesConnections_directionalDeriv (hI n) (F.frame n) j x
    choose C₁ h₁ using fun j => ih _ (hdL j) (hdI j) u w d hu
    choose C₂ h₂ using fun j => ih L hL hI _ (w + 1) (d + 1) (hu1 j)
    refine ⟨∑ j, (|C₁ j| + |C₂ j|), fun n x hx t hJ' I hlen => ?_⟩
    have ht : 1 ≤ t := hJ _ _ _ _ hJ'
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    obtain ⟨I', j, rfl⟩ : ∃ I' j, I = I' ++ [j] := by
      rcases List.eq_nil_or_concat' I with rfl | ⟨I', j, rfl⟩
      · simp at hlen
      · exact ⟨I', j, rfl⟩
    have hlen' : I'.length = k := by simpa using hlen
    have hU := (F.frame_isSmoothOn n).isOpen
    have hLs := contDiffOn_of_uniformContDiffBound (hL 0) n
    have hs₁ : ContDiffOn ℝ ∞ (fun y => (F.frame n).directionalDeriv j (L n) y (u n y)) (F.domain n) :=
      (contDiffOn_of_uniformContDiffBound (hdL j 0) n).clm_apply (hu.contDiffOn_section n)
    have hs₂ : ContDiffOn ℝ ∞ (fun y => L n y (covariantDerivAlong (F.frame n) (Γ n) j (u n) y)) (F.domain n) :=
      hLs.clm_apply ((hu1 j).contDiffOn_section n)
    have heq : iteratedCovariantDerivAlong (F.frame n) (Γ' n) (I' ++ [j]) (fun y => L n y (u n y)) x =
        iteratedCovariantDerivAlong (F.frame n) (Γ' n) I' (fun y => (F.frame n).directionalDeriv j (L n) y (u n y)) x +
        iteratedCovariantDerivAlong (F.frame n) (Γ' n) I' (fun y => L n y (covariantDerivAlong (F.frame n) (Γ n) j (u n) y)) x := by
      rw [iteratedCovariantDerivAlong_append]
      exact (iteratedCovariantDerivAlong_congr (F.frame n) (Γ' n) hU
        (covariantDerivAlong_map_eq_add (F.frame n) (Γ n) (Γ' n) hU hLs (hu.contDiffOn_section n) (fun x i v => hI n x n x i v) j) I' hx).trans
        (iteratedCovariantDerivAlong_add (F.frame n) (Γ' n) (F.frame_isSmoothOn n) (hΓ' n) hs₁ hs₂ I' hx)
    have hJk : F.jetBound n (d + k) x t := F.jetBound_of_succ n (d + k) x t hJ'
    have hJk' : F.jetBound n (d + 1 + k) x t := by
      have : d + 1 + k = d + (k + 1) := by omega
      rwa [this]
    have b₁ := h₁ j n x hx t hJk I' hlen'
    have b₂ := h₂ j n x hx t hJk' I' hlen'
    have hp : t ^ (w + k) ≤ t ^ (w + (k + 1)) := pow_le_pow_right₀ ht (by omega)
    have hp' : t ^ (w + 1 + k) = t ^ (w + (k + 1)) := by congr 1; omega
    have hT : 0 ≤ t ^ (w + (k + 1)) := pow_nonneg ht0 _
    rw [heq]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C₁ j * t ^ (w + k) + C₂ j * t ^ (w + 1 + k) := add_le_add b₁ b₂
      _ ≤ |C₁ j| * t ^ (w + (k + 1)) + |C₂ j| * t ^ (w + (k + 1)) := by
        rw [hp']
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hT)
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht0 _)).trans
          (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      _ = (|C₁ j| + |C₂ j|) * t ^ (w + (k + 1)) := by ring
      _ ≤ (∑ j, (|C₁ j| + |C₂ j|)) * t ^ (w + (k + 1)) :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => |C₁ j| + |C₂ j|)
            (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)) hT

end
end IntertwiningCoeffBounds

theorem weightPreservedByEquivariantMul [Fact CovariantDerivCommutatorIdentities] [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact HasWeightLinearityRules] : WeightPreservedByEquivariantMul := by
  intro ι W W' _ _ _ _ F Γ Γ' L N hJ hF hL hΓ' hLN hN u w d hu
  refine ⟨hΓ', fun n => (IntertwiningCoeffBounds.contDiffOn_of_uniformContDiffBound (hL 0) n).clm_apply (hu.contDiffOn_section n), fun k => ?_⟩
  exact IntertwiningCoeffBounds.norm_iteratedCovariantDerivAlong_map_le_pow F Γ Γ' hJ hF hΓ' k L hL (fun n x => hN _ (hLN n x)) u w d hu

instance instFactHasWeightConnectionCoeffRule [Fact CovariantDerivCommutatorIdentities] [Fact UniformContDiffBoundClosure]
    [Fact CovariantCoordinateBounds] [Fact HasWeightLinearityRules] : Fact WeightPreservedByEquivariantMul :=
  ⟨weightPreservedByEquivariantMul⟩

end MonopoleEquations
