import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.IteratedCovariantDerivComp

section
variable {F G W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem fderiv_fderiv_apply_add_of_equivariant {N : F → W} {S : Set F} (hS : IsOpen S) (hN : ContDiffOn ℝ ∞ N S)
    (R : F →L[ℝ] F) (R' : W →L[ℝ] W) (h : ∀ p ∈ S, fderiv ℝ N p (R p) = R' (N p))
    {p : F} (hp : p ∈ S) (k : F) :
    fderiv ℝ (fderiv ℝ N) p (R p) k + fderiv ℝ N p (R k) = R' (fderiv ℝ N p k) := by
  have hNp : ContDiffAt ℝ ∞ N p := hN.contDiffAt (hS.mem_nhds hp)
  have h1 : DifferentiableAt ℝ (fderiv ℝ N) p :=
    ((hN.fderiv_of_isOpen (m := ∞) hS (by simp)).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have h0 : DifferentiableAt ℝ N p := hNp.differentiableAt (by simp)
  have he : (fun q => fderiv ℝ N q (R q)) =ᶠ[𝓝 p] fun q => R' (N q) :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hp) h
  have h2 := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply h1 R.differentiableAt,
    show fderiv ℝ (fun q => R' (N q)) p = R'.comp (fderiv ℝ N p) from
      (R'.hasFDerivAt.comp p h0.hasFDerivAt).fderiv] at h2
  have h3 := congrArg (fun T => T k) h2
  have hs := hNp.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) (R p) k
  simp at h3
  rw [hs, ← h3, add_comm]

theorem norm_iteratedFDeriv_comp_clm_le {f : F → W} {S : Set F} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (A : G →L[ℝ] F) (hA : ‖A‖ ≤ 1) {z : G} (hz : A z ∈ S) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (A y)) z‖ ≤ ‖iteratedFDeriv ℝ j f (A z)‖ := by
  have hS' : IsOpen (A ⁻¹' S) := hS.preimage A.continuous
  have h := A.iteratedFDerivWithin_comp_right hf hS.uniqueDiffOn hS'.uniqueDiffOn hz (i := j)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hS' hz, iteratedFDerivWithin_of_isOpen j hS hz] at h
  change ‖iteratedFDeriv ℝ j (f ∘ A) z‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hA

theorem norm_iteratedFDeriv_clm_le (D : G →L[ℝ] F) {T : ℝ} (hD : ‖D‖ ≤ T) {z : G} (hz : ‖D z‖ ≤ T) (j : ℕ) :
    ‖iteratedFDeriv ℝ j D z‖ ≤ T := by
  rcases j with _ | j
  · simpa using hz
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ D = fun _ => D from funext fun _ => D.fderiv]
  rcases j with _ | j
  · simpa using hD
  · rw [iteratedFDeriv_succ_const]; simpa using (norm_nonneg _).trans hD

theorem norm_iteratedFDeriv_apply_le {f : G → F →L[ℝ] W} {g : G → F} {S : Set G} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) {z : G} (hz : z ∈ S) {d : ℕ} {M K : ℝ}
    (bf : ∀ j ≤ d, ‖iteratedFDeriv ℝ j f z‖ ≤ M) (bg : ∀ j ≤ d, ‖iteratedFDeriv ℝ j g z‖ ≤ K) :
    ∀ j ≤ d, ‖iteratedFDeriv ℝ j (fun y => f y (g y)) z‖ ≤ 2 ^ d * M * K := by
  intro j hj
  have hM : 0 ≤ M := (norm_nonneg _).trans (bf 0 (Nat.zero_le _))
  have hK : 0 ≤ K := (norm_nonneg _).trans (bg 0 (Nat.zero_le _))
  have h := norm_iteratedFDerivWithin_clm_apply hf hg hS.uniqueDiffOn hz (n := j)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hz] at h
  refine h.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * K := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := Finset.mem_range.1 hi
        gcongr
        · exact bf i (by omega)
        · exact bg _ (by omega)
    _ = 2 ^ j * M * K := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; simp
    _ ≤ _ := by gcongr; norm_num
end

section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivAlong_concat (e : Frame) (Γ : Connection W) (I : List (Fin 4)) (i : Fin 4) (u : RealFourSpace → W) :
    iteratedCovariantDerivAlong e Γ (I ++ [i]) u = iteratedCovariantDerivAlong e Γ I (covariantDerivAlong e Γ i u) := by
  induction I with
  | nil => rfl
  | cons j I ih => simp only [List.cons_append, iteratedCovariantDerivAlong, ih]

theorem covariantDerivAlong_congr {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (Γ : Connection W) (i : Fin 4)
    {f g : RealFourSpace → W} (h : EqOn f g U) : EqOn (covariantDerivAlong e Γ i f) (covariantDerivAlong e Γ i g) U := by
  intro x hx
  have hfg : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp only [covariantDerivAlong, Frame.directionalDeriv, hfg.fderiv_eq, h hx]

theorem iteratedCovariantDerivAlong_congr {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (Γ : Connection W) (I : List (Fin 4))
    {f g : RealFourSpace → W} (h : EqOn f g U) : EqOn (iteratedCovariantDerivAlong e Γ I f) (iteratedCovariantDerivAlong e Γ I g) U := by
  induction I with
  | nil => exact h
  | cons i I ih => exact covariantDerivAlong_congr hU Γ i ih

def fstScaledSnd (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) : V × V →L[ℝ] OrthogonalSum V V :=
  orthogonalSumProd (ContinuousLinearMap.fst ℝ V V) (c • ContinuousLinearMap.snd ℝ V V)

@[simp] theorem orthogonalSumFst_fstScaledSnd (c : ℝ) (p : V × V) : orthogonalSumFst V V (fstScaledSnd V c p) = p.1 := rfl
@[simp] theorem orthogonalSumSnd_fstScaledSnd (c : ℝ) (p : V × V) : orthogonalSumSnd V V (fstScaledSnd V c p) = c • p.2 := rfl
@[simp] theorem orthogonalSumFst_connection_orthogonalSum (Γ : Connection V) (x : RealFourSpace) (i : Fin 4) (p : OrthogonalSum V V) :
    orthogonalSumFst V V (Γ.orthogonalSum Γ x i p) = Γ x i (orthogonalSumFst V V p) := rfl
@[simp] theorem orthogonalSumSnd_connection_orthogonalSum (Γ : Connection V) (x : RealFourSpace) (i : Fin 4) (p : OrthogonalSum V V) :
    orthogonalSumSnd V V (Γ.orthogonalSum Γ x i p) = Γ x i (orthogonalSumSnd V V p) := rfl
theorem orthogonalSum_ext {p q : OrthogonalSum V V} (h1 : orthogonalSumFst V V p = orthogonalSumFst V V q) (h2 : orthogonalSumSnd V V p = orthogonalSumSnd V V q) :
    p = q := by
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext h1 h2
theorem norm_orthogonalSumFst_le (p : OrthogonalSum V V) : ‖orthogonalSumFst V V p‖ ≤ ‖p‖ := WithLp.norm_fst_le _ p
theorem norm_orthogonalSumSnd_le (p : OrthogonalSum V V) : ‖orthogonalSumSnd V V p‖ ≤ ‖p‖ := WithLp.norm_snd_le _ p
theorem norm_fstScaledSnd_le (c : ℝ) (p : V × V) : ‖fstScaledSnd V c p‖ ≤ ‖p.1‖ + ‖c • p.2‖ := by
  have h : ‖fstScaledSnd V c p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖c • p.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h]; nlinarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg (c • p.2))]

theorem iteratedCovariantDerivAlong_fstScaledSnd {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (Γ : Connection V) (c : ℝ) {u w : RealFourSpace → V}
    (hu : ∀ J, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ J u) U) (hw : ∀ J, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ J w) U)
    (J : List (Fin 4)) : EqOn (iteratedCovariantDerivAlong e (Γ.orthogonalSum Γ) J fun y => fstScaledSnd V c (u y, w y))
      (fun y => fstScaledSnd V c (iteratedCovariantDerivAlong e Γ J u y, iteratedCovariantDerivAlong e Γ J w y)) U := by
  induction J with
  | nil => intro x _; rfl
  | cons j J ih =>
    intro x hx
    have h1 := (((hu J).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (((hw J).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((fstScaledSnd V c).hasFDerivAt.comp x (h1.prodMk h2)).fderiv
    refine (covariantDerivAlong_congr hU _ j ih hx).trans ?_
    simp only [iteratedCovariantDerivAlong, covariantDerivAlong, Frame.directionalDeriv]
    erw [h3]
    apply orthogonalSum_ext <;> simp
end

end MonopoleEquations.IteratedCovariantDerivComp
