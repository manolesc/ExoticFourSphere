import MonopoleEquations.BubblingCompactness.OrthogonalSumCovariantDerivatives
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.IteratedCovariantDerivComp

section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

def projFirstSummand (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : RealFourSpace × OrthogonalSum V V →L[ℝ] RealFourSpace × V :=
  (ContinuousLinearMap.fst ℝ RealFourSpace (OrthogonalSum V V)).prod (orthogonalSumFst V V ∘L ContinuousLinearMap.snd ℝ RealFourSpace (OrthogonalSum V V))
def scaledProjSecondSummand (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : ℝ) :
    RealFourSpace × OrthogonalSum V V →L[ℝ] RealFourSpace × V :=
  (0 : RealFourSpace × OrthogonalSum V V →L[ℝ] RealFourSpace).prod (T • orthogonalSumSnd V V ∘L ContinuousLinearMap.snd ℝ RealFourSpace (OrthogonalSum V V))
def basisVectorInl (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (i : Fin 4) :
    (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] RealFourSpace × V :=
  ContinuousLinearMap.inl ℝ RealFourSpace V ∘L ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))
@[simp] theorem projFirstSummand_apply (z : RealFourSpace × OrthogonalSum V V) : projFirstSummand V z = (z.1, orthogonalSumFst V V z.2) := rfl
@[simp] theorem scaledProjSecondSummand_apply (T : ℝ) (z : RealFourSpace × OrthogonalSum V V) : scaledProjSecondSummand V T z = (0, T • orthogonalSumSnd V V z.2) := rfl
@[simp] theorem basisVectorInl_apply (i : Fin 4) (f : RealFourSpace →L[ℝ] RealFourSpace) :
    basisVectorInl V i f = (f (EuclideanSpace.single i (1 : ℝ)), 0) := rfl
theorem norm_projFirstSummand_le_one : ‖projFirstSummand V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [projFirstSummand_apply, one_mul, norm_prod_le_iff]
  exact ⟨norm_fst_le z, (norm_orthogonalSumFst_le _).trans (norm_snd_le z)⟩
theorem norm_basisVectorInl_le_one (i : Fin 4) : ‖basisVectorInl V i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [basisVectorInl_apply, one_mul, norm_prod_le_iff]
  exact ⟨by simpa using f.le_opNorm (EuclideanSpace.single i (1 : ℝ)), by simp⟩
theorem norm_scaledProjSecondSummand_le {T : ℝ} (hT : 0 ≤ T) : ‖scaledProjSecondSummand V T‖ ≤ T := by
  refine ContinuousLinearMap.opNorm_le_bound _ hT fun z => ?_
  rw [scaledProjSecondSummand_apply, norm_prod_le_iff]
  refine ⟨by simp; positivity, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hT]
  exact mul_le_mul_of_nonneg_left ((norm_orthogonalSumSnd_le _).trans (norm_snd_le z)) hT

def derivDirection (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : Frame) (i : Fin 4) (T : ℝ)
    (z : RealFourSpace × OrthogonalSum V V) : RealFourSpace × V := basisVectorInl V i (e z.1) + scaledProjSecondSummand V T z
def fderivAlongDirection (N : RealFourSpace × V → W) (e : Frame) (i : Fin 4) (T : ℝ) (z : RealFourSpace × OrthogonalSum V V) : W :=
  fderiv ℝ N (projFirstSummand V z) (derivDirection V e i T z)

variable {e : Frame} {U : Set RealFourSpace} {N : RealFourSpace × V → W}

theorem contDiffOn_frame_comp_fst (he : e.IsSmoothOn U) :
    ContDiffOn ℝ ∞ (fun z : RealFourSpace × OrthogonalSum V V => e z.1) (U ×ˢ univ) :=
  he.contDiffOn.comp contDiffOn_fst fun _ hz => hz.1
theorem contDiffOn_derivDirection (he : e.IsSmoothOn U) (i : Fin 4) (T : ℝ) : ContDiffOn ℝ ∞ (derivDirection V e i T) (U ×ˢ univ) :=
  ((basisVectorInl V i).contDiff.comp_contDiffOn (contDiffOn_frame_comp_fst he)).add (scaledProjSecondSummand V T).contDiff.contDiffOn
theorem contDiffOn_fderiv_comp_projFirstSummand (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ N (projFirstSummand V z)) (U ×ˢ univ) :=
  (hN.fderiv_of_isOpen (m := ∞) (hU.prod isOpen_univ) (by simp)).comp (projFirstSummand V).contDiff.contDiffOn
    fun _ hz => ⟨hz.1, trivial⟩
theorem contDiffOn_fderivAlongDirection (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) (i : Fin 4) (T : ℝ) :
    ContDiffOn ℝ ∞ (fderivAlongDirection N e i T) (U ×ˢ univ) := (contDiffOn_fderiv_comp_projFirstSummand he.isOpen hN).clm_apply (contDiffOn_derivDirection he i T)

theorem norm_iteratedFDeriv_fderivAlongDirection_le (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) (i : Fin 4) {T K M : ℝ}
    (hT : 1 ≤ T) {d : ℕ} {x : RealFourSpace} (hx : x ∈ U) {p : OrthogonalSum V V} (hp : ‖T • orthogonalSumSnd V V p‖ ≤ T)
    (be : ∀ j ≤ d, ‖iteratedFDeriv ℝ j e x‖ ≤ K)
    (bN : ∀ j ≤ d + 1, ‖iteratedFDeriv ℝ j N (x, orthogonalSumFst V V p)‖ ≤ M) :
    ∀ j ≤ d, ‖iteratedFDeriv ℝ j (fderivAlongDirection N e i T) (x, p)‖ ≤ 2 ^ d * M * ((K + 1) * T) := by
  have hS : IsOpen (U ×ˢ (univ : Set (OrthogonalSum V V))) := he.isOpen.prod isOpen_univ
  have hz : (x, p) ∈ U ×ˢ (univ : Set (OrthogonalSum V V)) := ⟨hx, trivial⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (be 0 (Nat.zero_le _))
  refine norm_iteratedFDeriv_apply_le hS (contDiffOn_fderiv_comp_projFirstSummand he.isOpen hN) (contDiffOn_derivDirection he i T) hz (fun j hj => ?_) fun j hj => ?_
  · refine (norm_iteratedFDeriv_comp_clm_le (he.isOpen.prod isOpen_univ)
      (hN.fderiv_of_isOpen (m := ∞) (he.isOpen.prod isOpen_univ) (by simp)) (projFirstSummand V) norm_projFirstSummand_le_one
      (z := (x, p)) ⟨hx, trivial⟩ j).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact bN _ (by omega)
  · have h1 : ContDiffAt ℝ ∞ (fun z : RealFourSpace × OrthogonalSum V V => e z.1) (x, p) :=
      (contDiffOn_frame_comp_fst he).contDiffAt (hS.mem_nhds hz)
    have hj' : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h2 := iteratedFDeriv_add_apply (i := j) (x := (x, p))
      (((basisVectorInl V i).contDiff.contDiffAt.comp _ h1).of_le hj') (scaledProjSecondSummand V T).contDiff.contDiffAt
    have h3 := (basisVectorInl V i).norm_iteratedFDeriv_comp_left h1 hj'
    have h4 := norm_iteratedFDeriv_comp_clm_le he.isOpen he.contDiffOn (ContinuousLinearMap.fst ℝ RealFourSpace (OrthogonalSum V V))
      (ContinuousLinearMap.norm_fst_le _ _ _) (z := (x, p)) hx j
    have h5 := norm_iteratedFDeriv_clm_le (scaledProjSecondSummand V T) (norm_scaledProjSecondSummand_le (by linarith)) (z := (x, p))
      (by rw [scaledProjSecondSummand_apply, norm_prod_le_iff]; exact ⟨by simp; linarith, hp⟩) j
    have h6 : ‖basisVectorInl V i‖ * ‖iteratedFDeriv ℝ j (fun z : RealFourSpace × OrthogonalSum V V => e z.1) (x, p)‖ ≤ 1 * K :=
      mul_le_mul (norm_basisVectorInl_le_one i) (h4.trans (be j hj)) (norm_nonneg _) zero_le_one
    refine (congrArg norm h2).le.trans ((norm_add_le _ _).trans ?_)
    refine (add_le_add (h3.trans h6) h5).trans ?_
    nlinarith

theorem fderiv_fderivAlongDirection_fiber_eq (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) (i : Fin 4) (T : ℝ)
    (R : V →L[ℝ] V) (R' : W →L[ℝ] W)
    (h : ∀ y ∈ U, ∀ v, fderiv ℝ N (y, v) (0, R v) = R' (N (y, v))) {y : RealFourSpace} (hy : y ∈ U)
    (p q : OrthogonalSum V V) (h1 : orthogonalSumFst V V q = R (orthogonalSumFst V V p)) (h2 : orthogonalSumSnd V V q = R (orthogonalSumSnd V V p)) :
    fderiv ℝ (fderivAlongDirection N e i T) (y, p) (0, q) = R' (fderivAlongDirection N e i T (y, p)) := by
  have hS : IsOpen (U ×ˢ (univ : Set V)) := he.isOpen.prod isOpen_univ
  have hz : projFirstSummand V (y, p) ∈ U ×ˢ (univ : Set V) := ⟨hy, trivial⟩
  have key := fderiv_fderiv_apply_add_of_equivariant hS hN ((0 : RealFourSpace × V →L[ℝ] RealFourSpace).prod (R ∘L ContinuousLinearMap.snd ℝ RealFourSpace V)) R'
    (fun z hz => h z.1 hz.1 z.2) hz (derivDirection V e i T (y, p))
  have d1 := ((((hN.fderiv_of_isOpen (m := ∞) hS (by simp)).contDiffAt
    (hS.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).comp (y, p) (projFirstSummand V).hasFDerivAt
  have d2 : HasFDerivAt e (fderiv ℝ e y) (y, p).1 :=
    ((he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have d3 := ((basisVectorInl V i).hasFDerivAt.comp (y, p) (d2.comp (y, p) hasFDerivAt_fst)).add
    (scaledProjSecondSummand V T).hasFDerivAt
  have d4 := (d1.clm_apply d3).fderiv
  unfold fderivAlongDirection
  rw [← key]
  erw [d4]
  simp [h1, h2, derivDirection, add_comm, Prod.mk_zero_zero]
end

theorem exists_norm_iteratedCovariantDerivAlong_comp_le (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (K : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : Frame)
    (U : Set RealFourSpace) (Γ : Connection V) (Γ' : Connection W) (Φ : RealFourSpace → V) (N : RealFourSpace × V → W), e.IsSmoothOn U →
    (∀ J, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ J Φ) U) → ContDiffOn ℝ ∞ N (U ×ˢ univ) →
    (∀ x ∈ U, ∀ i, ∀ y ∈ U, ∀ v, fderiv ℝ N (y, v) (0, Γ x i v) = Γ' x i (N (y, v))) →
    ∀ x ∈ U, ∀ M T : ℝ, 1 ≤ T → (∀ j ≤ d, ‖iteratedFDeriv ℝ j e x‖ ≤ K) →
    (∀ j ≤ d, ‖iteratedFDeriv ℝ j N (x, Φ x)‖ ≤ M) → ∀ I : List (Fin 4), I.length ≤ d →
    (∀ J : List (Fin 4), 1 ≤ J.length → J.length ≤ I.length → ‖iteratedCovariantDerivAlong e Γ J Φ x‖ ≤ T ^ J.length) →
    ‖iteratedCovariantDerivAlong e Γ' I (fun y => N (y, Φ y)) x‖ ≤ C * M * T ^ I.length := by
  induction d with
  | zero =>
    refine ⟨1, zero_le_one, fun V _ _ e U Γ Γ' Φ N he hΦ hN hq x hx M T hT be bN I hI hJ => ?_⟩
    obtain rfl : I = [] := List.length_eq_zero_iff.1 (by omega)
    simpa [iteratedCovariantDerivAlong] using bN 0 le_rfl
  | succ d ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨1 + C * 2 ^ d * |K + 1| * 2 ^ d, by positivity,
      fun V _ _ e U Γ Γ' Φ N he hΦ hN hq x hx M T hT be bN I hI hJ => ?_⟩
    have hK : 0 ≤ K := (norm_nonneg _).trans (be 0 (Nat.zero_le _))
    have hM : 0 ≤ M := (norm_nonneg _).trans (bN 0 (Nat.zero_le _))
    have hT0 : 0 < T := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ K + 1)]
    rcases List.eq_nil_or_concat' I with rfl | ⟨I, i, rfl⟩
    · have := bN 0 (Nat.zero_le _)
      have h2 : 0 ≤ C * 2 ^ d * (K + 1) * 2 ^ d * M := by positivity
      simp [iteratedCovariantDerivAlong] at this ⊢
      nlinarith
    simp only [List.length_append, List.length_singleton] at hI hJ ⊢
    have hψ : ∀ J, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ J (covariantDerivAlong e Γ i Φ)) U := fun J => by
      rw [← iteratedCovariantDerivAlong_concat]; exact hΦ _
    have hpr := iteratedCovariantDerivAlong_fstScaledSnd he.isOpen Γ T⁻¹ hΦ hψ
    have heq : EqOn (covariantDerivAlong e Γ' i fun y => N (y, Φ y))
        (fun y => fderivAlongDirection N e i T (y, fstScaledSnd V T⁻¹ (Φ y, covariantDerivAlong e Γ i Φ y))) U := by
      intro y hy
      have d1 : HasFDerivAt N (fderiv ℝ N (y, Φ y)) (y, Φ y) := ((hN.contDiffAt
        ((he.isOpen.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
      have d2 : HasFDerivAt Φ (fderiv ℝ Φ y) y :=
        (((hΦ []).contDiffAt (he.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have d3 := (HasFDerivAt.comp y (f := fun y => (y, Φ y)) d1 ((hasFDerivAt_id y).prodMk d2)).fderiv
      simp only [covariantDerivAlong, Frame.directionalDeriv, fderivAlongDirection, derivDirection]
      erw [d3]
      rw [← hq y hy i y hy]
      simp [smul_smul, hT0.ne', ← map_add, Frame.basisVector]
    rw [iteratedCovariantDerivAlong_concat, iteratedCovariantDerivAlong_congr he.isOpen Γ' I heq hx]
    have hb := ih (OrthogonalSum V V) e U (Γ.orthogonalSum Γ) Γ' (fun y => fstScaledSnd V T⁻¹ (Φ y, covariantDerivAlong e Γ i Φ y)) (fderivAlongDirection N e i T) he
      (fun J => ((fstScaledSnd V T⁻¹).contDiff.comp_contDiffOn ((hΦ J).prodMk (hψ J))).congr (hpr J))
      (contDiffOn_fderivAlongDirection he hN i T)
      (fun x hx j y hy p => fderiv_fderivAlongDirection_fiber_eq he hN i T (Γ x j) (Γ' x j) (hq x hx j) hy p _ rfl rfl)
      x hx _ (2 * T) (by linarith) (fun j hj => be j (by omega))
      (norm_iteratedFDeriv_fderivAlongDirection_le he hN i hT hx (by
        have := hJ [i] (by simp) (by simp)
        simpa [smul_smul, hT0.ne', iteratedCovariantDerivAlong] using this) (fun j hj => be j (by omega)) bN)
      I (by omega) (fun J h1 h2 => by
        rw [hpr J hx]
        refine (norm_fstScaledSnd_le _ _).trans ?_
        have a1 := hJ J h1 (by omega)
        have a2 := hJ (J ++ [i]) (by simp) (by simp; omega)
        rw [iteratedCovariantDerivAlong_concat, List.length_append, List.length_singleton, pow_succ] at a2
        have a3 : ‖T⁻¹ • iteratedCovariantDerivAlong e Γ J (covariantDerivAlong e Γ i Φ) x‖ ≤ T ^ J.length := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hT0]; linarith
        have a4 : (2 : ℝ) ^ 1 ≤ 2 ^ J.length := pow_le_pow_right₀ one_le_two h1
        have a5 : 0 ≤ T ^ J.length := by positivity
        rw [mul_pow]
        nlinarith)
    refine hb.trans ?_
    have a4 : (2 : ℝ) ^ I.length ≤ 2 ^ d := pow_le_pow_right₀ one_le_two (by omega)
    calc C * (2 ^ d * M * ((K + 1) * T)) * (2 * T) ^ I.length
        = C * 2 ^ d * (K + 1) * 2 ^ I.length * M * T ^ (I.length + 1) := by rw [mul_pow]; ring
      _ ≤ _ := by
        gcongr
        have : C * 2 ^ d * (K + 1) * 2 ^ I.length ≤ C * 2 ^ d * (K + 1) * 2 ^ d := by gcongr
        linarith

end MonopoleEquations.IteratedCovariantDerivComp

namespace MonopoleEquations
theorem equivariantCovariantJetChainRule [Fact CovariantDerivCommutatorIdentities] : EquivariantCovariantJetChainRule := by
  intro L V W _ _ _ _ _ _ ρ ρ' d K
  obtain ⟨C, -, hC⟩ := IteratedCovariantDerivComp.exists_norm_iteratedCovariantDerivAlong_comp_le W K d
  refine ⟨C * K, fun e U a Φ N he hf ha hΦ hN hq x hx hK T hT I hI hJ => ?_⟩
  have hΓ : ContDiffOn ℝ ∞ (fun y i => ρ (a y i)) U :=
    contDiffOn_pi.2 fun i => ρ.contDiff.comp_contDiffOn (contDiffOn_pi.1 ha i)
  exact hC V e U _ _ Φ N he ((Fact.out : CovariantDerivCommutatorIdentities) V e U _ Φ he hΓ hΦ).1 hN.contDiffOn
    (fun x _ i y hy v => hq y hy v _) x hx K T hT (hf x hx).2 (fun j hj => hN.norm_iteratedFDeriv_le j hj x hx _ hK)
    I hI hJ

instance instFactNonlinearityChainRule [Fact CovariantDerivCommutatorIdentities] : Fact EquivariantCovariantJetChainRule := ⟨equivariantCovariantJetChainRule⟩
end MonopoleEquations
