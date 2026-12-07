import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace WeightLinearity

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem covariantDerivAlong_congr (e : Frame) (Γ : Connection W) (i : Fin 4) {U : Set RealFourSpace} (hU : IsOpen U)
    {u v : RealFourSpace → W} (h : EqOn u v U) {x : RealFourSpace} (hx : x ∈ U) :
    covariantDerivAlong e Γ i u x = covariantDerivAlong e Γ i v x := by
  have hev : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp only [covariantDerivAlong, Frame.directionalDeriv, hev.fderiv_eq, h hx]

theorem iteratedCovariantDerivAlong_congr (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U)
    {u v : RealFourSpace → W} (h : EqOn u v U) (I : List (Fin 4)) :
    EqOn (iteratedCovariantDerivAlong e Γ I u) (iteratedCovariantDerivAlong e Γ I v) U := by
  induction I with
  | nil => exact h
  | cons i I ih => intro x hx; exact covariantDerivAlong_congr e Γ i hU ih hx

theorem covariantDerivAlong_add (e : Frame) (Γ : Connection W) (i : Fin 4) {u v : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    covariantDerivAlong e Γ i (fun y => u y + v y) x = covariantDerivAlong e Γ i u x + covariantDerivAlong e Γ i v x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv]
  rw [fderiv_fun_add hu hv]
  simp only [_root_.add_apply, map_add]
  abel

theorem covariantDerivAlong_map (e : Frame) (Γ : Connection W) (Γ' : Connection W') (L : W →L[ℝ] W') (i : Fin 4)
    {u : RealFourSpace → W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x)
    (hL : ∀ v, Γ' x i (L v) = L (Γ x i v)) :
    covariantDerivAlong e Γ' i (fun y => L (u y)) x = L (covariantDerivAlong e Γ i u x) := by
  simp only [covariantDerivAlong, Frame.directionalDeriv]
  have h : fderiv ℝ (fun y => L (u y)) x = L ∘L fderiv ℝ u x :=
    (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [h, hL]
  simp

theorem differentiableAt_iteratedCovariantDerivAlong [Fact CovariantDerivCommutatorIdentities] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (I : List (Fin 4)) {x : RealFourSpace} (hx : x ∈ U) : DifferentiableAt ℝ (iteratedCovariantDerivAlong e Γ I u) x :=
  (((Fact.out : CovariantDerivCommutatorIdentities) W e U Γ u he hΓ hu).1 I |>.contDiffAt
    (he.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem iteratedCovariantDerivAlong_add [Fact CovariantDerivCommutatorIdentities] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u v : RealFourSpace → W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) (I : List (Fin 4)) :
    EqOn (iteratedCovariantDerivAlong e Γ I (fun y => u y + v y)) (fun y => iteratedCovariantDerivAlong e Γ I u y + iteratedCovariantDerivAlong e Γ I v y) U := by
  induction I with
  | nil => exact fun _ _ => rfl
  | cons i I ih =>
    intro x hx
    exact (covariantDerivAlong_congr e Γ i he.isOpen ih hx).trans
      (covariantDerivAlong_add e Γ i (differentiableAt_iteratedCovariantDerivAlong he hΓ hu I hx) (differentiableAt_iteratedCovariantDerivAlong he hΓ hv I hx))

theorem iteratedCovariantDerivAlong_map [Fact CovariantDerivCommutatorIdentities] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    (L : W →L[ℝ] W') {u : RealFourSpace → W} (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hu : ContDiffOn ℝ ∞ u U) (hL : ∀ x i v, Γ' x i (L v) = L (Γ x i v)) (I : List (Fin 4)) :
    EqOn (iteratedCovariantDerivAlong e Γ' I (fun y => L (u y))) (fun y => L (iteratedCovariantDerivAlong e Γ I u y)) U := by
  induction I with
  | nil => exact fun _ _ => rfl
  | cons i I ih =>
    intro x hx
    exact (covariantDerivAlong_congr e Γ' i he.isOpen ih hx).trans
      (covariantDerivAlong_map e Γ Γ' L i (differentiableAt_iteratedCovariantDerivAlong he hΓ hu I hx) (hL x i))

theorem iteratedCovariantDerivAlong_zero (e : Frame) (Γ : Connection W) (I : List (Fin 4)) (x : RealFourSpace) :
    iteratedCovariantDerivAlong e Γ I (fun _ => (0 : W)) x = 0 := by
  induction I generalizing x with
  | nil => rfl
  | cons i I ih =>
    have h : iteratedCovariantDerivAlong e Γ I (fun _ => (0 : W)) = fun _ => 0 := funext ih
    simp [iteratedCovariantDerivAlong, covariantDerivAlong, Frame.directionalDeriv, h]

theorem iteratedCovariantDerivAlong_covariantDerivAlong (e : Frame) (Γ : Connection W) (I : List (Fin 4)) (i : Fin 4) (u : RealFourSpace → W) :
    iteratedCovariantDerivAlong e Γ I (covariantDerivAlong e Γ i u) = iteratedCovariantDerivAlong e Γ (I ++ [i]) u := by
  induction I with
  | nil => rfl
  | cons j I ih => simp only [List.cons_append, iteratedCovariantDerivAlong, ih]
end

section
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (F : FramedScaleFamily ι)

theorem jetBound_of_le {n : ι} {d d' : ℕ} {x : RealFourSpace} {t : ℝ} (h : d ≤ d') (hJ : F.jetBound n d' x t) :
    F.jetBound n d x t := by
  induction h with
  | refl => exact hJ
  | step _ ih => exact ih (F.jetBound_of_succ _ _ _ _ hJ)

variable {F} {Γ : ι → Connection W} {Γ' : ι → Connection W'}

theorem hasWeight_congr {s s' : ι → RealFourSpace → W} {w d : ℕ} (h : F.HasWeight Γ s w d)
    (hs : ∀ n, EqOn (s' n) (s n) (F.domain n)) : F.HasWeight Γ s' w d := by
  refine ⟨h.contDiffOn_connection, fun n => (h.contDiffOn_section n).congr (hs n), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.norm_iteratedCovariantDeriv_le k
  refine ⟨C, fun n x hx t hJ I hI => ?_⟩
  rw [iteratedCovariantDerivAlong_congr (F.frame n) (Γ n) (F.frame_isSmoothOn n).isOpen (hs n) I hx]
  exact hC n x hx t hJ I hI

theorem hasWeight_of_jetOrder_le {s : ι → RealFourSpace → W} {w d d' : ℕ} (h : F.HasWeight Γ s w d) (hd : d ≤ d') :
    F.HasWeight Γ s w d' := by
  refine ⟨h.contDiffOn_connection, h.contDiffOn_section, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.norm_iteratedCovariantDeriv_le k
  exact ⟨C, fun n x hx t hJ I hI => hC n x hx t (jetBound_of_le F (by omega) hJ) I hI⟩

theorem hasWeight_add [Fact CovariantDerivCommutatorIdentities] {s s' : ι → RealFourSpace → W} {w d : ℕ} (h : F.HasWeight Γ s w d)
    (h' : F.HasWeight Γ s' w d) : F.HasWeight Γ (fun n x => s n x + s' n x) w d := by
  refine ⟨h.contDiffOn_connection, fun n => (h.contDiffOn_section n).add (h'.contDiffOn_section n), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.norm_iteratedCovariantDeriv_le k
  obtain ⟨C', hC'⟩ := h'.norm_iteratedCovariantDeriv_le k
  refine ⟨C + C', fun n x hx t hJ I hI => ?_⟩
  rw [iteratedCovariantDerivAlong_add (F.frame_isSmoothOn n) (h.contDiffOn_connection n) (h.contDiffOn_section n) (h'.contDiffOn_section n) I hx, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC n x hx t hJ I hI) (hC' n x hx t hJ I hI))

theorem hasWeight_zero {w d : ℕ} (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) :
    F.HasWeight Γ (fun _ _ => (0 : W)) w d := by
  refine ⟨hΓ, fun n => contDiffOn_const, fun k => ⟨0, fun n x hx t hJ I hI => ?_⟩⟩
  rw [iteratedCovariantDerivAlong_zero]
  simp

theorem hasWeight_sum [Fact CovariantDerivCommutatorIdentities] {κ : Type} (S : Finset κ) (s : κ → ι → RealFourSpace → W) {w d : ℕ}
    (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) (h : ∀ a ∈ S, F.HasWeight Γ (s a) w d) :
    F.HasWeight Γ (fun n x => ∑ a ∈ S, s a n x) w d := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasWeight_zero hΓ
  | insert a S ha ih =>
    have h1 := hasWeight_add (h a (Finset.mem_insert_self a S))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine hasWeight_congr h1 fun n x _ => ?_
    simp only [Finset.sum_insert ha]

theorem hasWeight_map [Fact CovariantDerivCommutatorIdentities] (L : W →L[ℝ] W') {s : ι → RealFourSpace → W} {w d : ℕ}
    (hΓ' : ∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n))
    (hL : ∀ n x i v, Γ' n x i (L v) = L (Γ n x i v)) (h : F.HasWeight Γ s w d) :
    F.HasWeight Γ' (fun n x => L (s n x)) w d := by
  refine ⟨hΓ', fun n => L.contDiff.comp_contDiffOn (h.contDiffOn_section n), fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.norm_iteratedCovariantDeriv_le k
  refine ⟨‖L‖ * C, fun n x hx t hJ I hI => ?_⟩
  rw [iteratedCovariantDerivAlong_map L (F.frame_isSmoothOn n) (h.contDiffOn_connection n) (h.contDiffOn_section n) (hL n) I hx, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n x hx t hJ I hI) (norm_nonneg _))

theorem hasWeight_covariantDerivAlong [Fact CovariantDerivCommutatorIdentities] {s : ι → RealFourSpace → W} {w d : ℕ} (i : Fin 4) (h : F.HasWeight Γ s w d) :
    F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i (s n)) (w + 1) (d + 1) := by
  refine ⟨h.contDiffOn_connection, fun n => ?_, fun k => ?_⟩
  · exact ((Fact.out : CovariantDerivCommutatorIdentities) W (F.frame n) (F.domain n) (Γ n) (s n) (F.frame_isSmoothOn n) (h.contDiffOn_connection n) (h.contDiffOn_section n)).1 [i]
  · obtain ⟨C, hC⟩ := h.norm_iteratedCovariantDeriv_le (k + 1)
    refine ⟨C, fun n x hx t hJ I hI => ?_⟩
    rw [iteratedCovariantDerivAlong_covariantDerivAlong]
    have hJ' : F.jetBound n (d + (k + 1)) x t := by
      have e1 : d + (k + 1) = d + 1 + k := by omega
      rwa [e1]
    have := hC n x hx t hJ' (I ++ [i]) (by simp [hI])
    have e2 : w + 1 + k = w + (k + 1) := by omega
    rwa [e2]
end
end WeightLinearity

open WeightLinearity in
theorem hasWeightLinearityRules_holds [Fact CovariantDerivCommutatorIdentities] : HasWeightLinearityRules := by
  intro ι W W' _ _ _ _ F Γ Γ'
  exact ⟨fun s s' w d h hs => hasWeight_congr h hs, fun s w d d' h hd => hasWeight_of_jetOrder_le h hd,
    fun s s' w d h h' => hasWeight_add h h', fun κ S s w d hΓ h => hasWeight_sum S s hΓ h,
    fun L s w d hΓ' hL h => hasWeight_map L hΓ' hL h, fun s w d i h => hasWeight_covariantDerivAlong i h⟩

instance instFactHasWeightLinearityRules [Fact CovariantDerivCommutatorIdentities] : Fact HasWeightLinearityRules := ⟨hasWeightLinearityRules_holds⟩

end MonopoleEquations
