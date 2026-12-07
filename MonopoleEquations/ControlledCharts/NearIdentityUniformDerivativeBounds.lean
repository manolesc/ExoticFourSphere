import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityCoordinateChange
open MonopoleEquations.BubbleGluing

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by exact le_of_eq (by rfl)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem contDiffAt_of_isSmoothNear {f : E → F} {x : E} (h : IsSmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds
theorem contDiffAt_fderiv_of_contDiffAt {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right top_add_one_le_top
theorem differentiableAt_of_contDiffAt {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by simp)
theorem hasFDerivAt_fderiv_of_contDiffAt {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (differentiableAt_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt h)).hasFDerivAt
end

section
variable [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem hasUniformDerivBounds_const (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (hc : ∃ C, ∀ i, ‖c i‖ ≤ C * w i)
    (hw : ∀ i, 0 ≤ w i) : HasUniformDerivBounds k S w fun i (_ : E) => c i :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).1 c hc hw
theorem hasUniformDerivBounds_affine (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (L : ι → (E →L[ℝ] A))
    (h : ∃ C, ∀ i, ‖L i‖ ≤ C * w i ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds k S w fun i x => c i + L i x :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.1 c L h hw
theorem hasUniformDerivBounds_mono {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (w' : ι → ℝ) (k' : ℕ)
    (h : HasUniformDerivBounds k S w g) (hk : k' ≤ k) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, w i ≤ C * w' i) : HasUniformDerivBounds k' S w' g :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w').2.2.1 g k' S h hk (fun _ => le_rfl)
    ⟨C, hC, fun i _ => hw i⟩
theorem hasUniformDerivBounds_congr {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (g' : ι → E → A)
    (h : HasUniformDerivBounds k S w g) (he : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' h he
theorem hasUniformDerivBounds_reindex {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} {κ : Type} (p : κ → ι)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k (S ∘ p) (w ∘ p) (g ∘ p) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.1 g p h
theorem hasUniformDerivBounds_add {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').1
theorem hasUniformDerivBounds_clm_apply {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (L : A →L[ℝ] B)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w fun i x => L (g i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.1 g L h
theorem hasUniformDerivBounds_bilinear {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) (D := D) k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh
theorem hasUniformDerivBounds_fderiv {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds (k + 1) S w g) :
    HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) :=
  (((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g).mp h).2
theorem exists_norm_le_of_hasUniformDerivBounds {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds k S w g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ‖g i x‖ ≤ C * w i := by
  obtain ⟨C, hC, hb⟩ := h.2
  exact ⟨C, hC, fun i x hx => by simpa [norm_iteratedFDeriv_zero] using hb i x hx 0 (Nat.zero_le _)⟩
end

section
variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
theorem hasUniformDerivBounds_comp [hC : Fact UniformDerivBoundsClosedUnderComp] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} (S' : ι → Set A)
    (F : ι → A → B) (h : ι → E → A) (hF : HasUniformDerivBounds (k + 1) S' w F) (hm : ∀ i, MapsTo (h i) (S i) (S' i))
    (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hd : HasUniformDerivBounds k S 1 fun i => fderiv ℝ (h i)) :
    HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i :=
  (hC.out (ι := ι) (E := E) (A := A) (B := B) k S w).1 S' F h hF hm hs hd
end

section
variable [hO : Fact UniformBoundsInvLogDetInvSqrt] {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem hasUniformDerivBounds_inverse_and_logDet {k : ℕ} {S : ι → Set E} {H : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)} (c : ℝ) (hc : 0 < c)
    (hH : HasUniformDerivBounds k S 1 H) (hl : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H i x v‖) :
    HasUniformDerivBounds k S 1 (fun i x => (H i x).inverse) ∧ HasUniformDerivBounds k S 1 (fun i x => Real.log |(H i x).det|) :=
  let h := (hO.out (ι := ι) (E := E) k S 1 c H H hc hH).1 hl
  ⟨h.1, h.2.1⟩
theorem hasUniformDerivBounds_inverse_sub_and_logDet_sub {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {H H' : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)} (c : ℝ) (hc : 0 < c)
    (hH : HasUniformDerivBounds k S 1 H) (hl : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H i x v‖) (hH' : HasUniformDerivBounds k S 1 H')
    (hl' : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H' i x v‖) (hd : HasUniformDerivBounds k S w fun i x => H i x - H' i x) :
    HasUniformDerivBounds k S w (fun i x => (H i x).inverse - (H' i x).inverse) ∧
      HasUniformDerivBounds k S w fun i x => Real.log |(H i x).det| - Real.log |(H' i x).det| :=
  ((hO.out (ι := ι) (E := E) k S w c H H' hc hH).1 hl).2.2 hH' hl' hd
theorem hasUniformDerivBounds_inverseSqrt_and_lower_bound {k : ℕ} {S : ι → Set E} {H : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)} (c : ℝ) (hc : 0 < c)
    (hH : HasUniformDerivBounds k S 1 H) (hp : ∀ i, ∀ x ∈ S i, H i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H i x v, v⟫) :
    HasUniformDerivBounds k S 1 (fun i x => inverseSqrt (H i x)) ∧ ∃ c' > 0, ∀ i, ∀ x ∈ S i, ∀ v, c' * ‖v‖ ≤ ‖inverseSqrt (H i x) v‖ :=
  let h := (hO.out (ι := ι) (E := E) k S 1 c H H hc hH).2 hp
  ⟨h.1, h.2.1⟩
theorem hasUniformDerivBounds_inverseSqrt_sub {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {H H' : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)} (c : ℝ)
    (hc : 0 < c) (hH : HasUniformDerivBounds k S 1 H) (hp : ∀ i, ∀ x ∈ S i, H i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H i x v, v⟫)
    (hH' : HasUniformDerivBounds k S 1 H') (hp' : ∀ i, ∀ x ∈ S i, H' i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H' i x v, v⟫)
    (hd : HasUniformDerivBounds k S w fun i x => H i x - H' i x) : HasUniformDerivBounds k S w fun i x => inverseSqrt (H i x) - inverseSqrt (H' i x) :=
  ((hO.out (ι := ι) (E := E) k S w c H H' hc hH).2 hp).2.2 hH' hp' hd
end

def covectorCompBilinearL : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace)) →L[ℝ] (RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] ℝ)) :=
  (ContinuousLinearMap.compL ℝ RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] ℝ)).comp (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ)
def precompSecondArgL : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] ℝ)) →L[ℝ] (RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] ℝ)) :=
  (ContinuousLinearMap.compL ℝ RealFourSpace (RealFourSpace →L[ℝ] ℝ) (RealFourSpace →L[ℝ] ℝ)).comp (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ).flip
def precompFirstArgL : (RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] ℝ)) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] ℝ)) :=
  ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace (RealFourSpace →L[ℝ] ℝ)
def operatorCompL : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace

theorem operatorCompL_apply (S T : RealFourSpace →L[ℝ] RealFourSpace) : operatorCompL S T = S ∘L T := rfl

theorem fderiv_fderiv_comp {u : RealFourSpace → ℝ} {G : RealFourSpace → RealFourSpace} {y : RealFourSpace} (hG : IsSmoothNear G y) (hu : IsSmoothNear u (G y)) :
    fderiv ℝ (fderiv ℝ (fun z => u (G z))) y = covectorCompBilinearL (fderiv ℝ u (G y)) (fderiv ℝ (fderiv ℝ G) y) +
      precompSecondArgL (fderiv ℝ G y) (precompFirstArgL (fderiv ℝ (fderiv ℝ u) (G y)) (fderiv ℝ G y)) := by
  have e : fderiv ℝ (fun z => u (G z)) =ᶠ[𝓝 y] fun z => (fderiv ℝ u (G z)).comp (fderiv ℝ G z) := by
    filter_upwards [hG, (contDiffAt_of_isSmoothNear hG).continuousAt.eventually hu] with z hz huz
    exact fderiv_comp z (differentiableAt_of_contDiffAt huz) (differentiableAt_of_contDiffAt hz)
  have hc : HasFDerivAt (fun z => fderiv ℝ u (G z))
      ((fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y)) y :=
    (hasFDerivAt_fderiv_of_contDiffAt (contDiffAt_of_isSmoothNear hu)).comp y (differentiableAt_of_contDiffAt (contDiffAt_of_isSmoothNear hG)).hasFDerivAt
  have h := hc.clm_comp (hasFDerivAt_fderiv_of_contDiffAt (contDiffAt_of_isSmoothNear hG))
  rw [e.fderiv_eq, h.fderiv]
  rfl

theorem covectorCompBilinearL_add_precomp_sub_eq (α : RealFourSpace →L[ℝ] ℝ) (T : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) (Bq : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ)
    (Mq : RealFourSpace →L[ℝ] RealFourSpace) : covectorCompBilinearL α T + precompSecondArgL Mq (precompFirstArgL Bq Mq) - Bq =
      covectorCompBilinearL α T + precompSecondArgL Mq (precompFirstArgL Bq (Mq - 1)) + precompSecondArgL (Mq - 1) Bq := by
  ext a b
  simp [covectorCompBilinearL, precompSecondArgL, precompFirstArgL, map_sub]
  ring

theorem fderiv_fderiv_add {u u' : RealFourSpace → ℝ} {x : RealFourSpace} (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) :
    fderiv ℝ (fderiv ℝ fun y => u y + u' y) x = fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ u') x := by
  have e : fderiv ℝ (fun y => u y + u' y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ u' y := by
    filter_upwards [hu, hu'] with y hy hy'
    exact fderiv_fun_add (differentiableAt_of_contDiffAt hy) (differentiableAt_of_contDiffAt hy')
  rw [e.fderiv_eq]
  exact fderiv_fun_add (differentiableAt_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt (contDiffAt_of_isSmoothNear hu))) (differentiableAt_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt (contDiffAt_of_isSmoothNear hu')))

def dualEquiv : (RealFourSpace →L[ℝ] ℝ) ≃L[ℝ] RealFourSpace :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun f => (InnerProductSpace.toDual ℝ RealFourSpace).symm f
    invFun := fun v => InnerProductSpace.toDual ℝ RealFourSpace v
    map_add' := fun f g => by simp
    map_smul' := fun c f => by simp
    left_inv := fun f => by simp
    right_inv := fun v => by simp }

theorem fderiv_gradient_eq_dualEquiv_comp (u : RealFourSpace → ℝ) (x : RealFourSpace) :
    fderiv ℝ (gradient u) x = (dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp (fderiv ℝ (fderiv ℝ u) x) := by
  rw [show gradient u = dualEquiv ∘ fderiv ℝ u from rfl, ContinuousLinearEquiv.comp_fderiv]

def complexSecondDerivLinear : (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) →ₗ[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) where
  toFun B := (1 / 2 : ℝ) • ((dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp B -
    complexStructureCLM.comp (((dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp B).comp complexStructureCLM))
  map_add' B B' := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ← smul_add]
    congr 1; abel
  map_smul' c B := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
      smul_comm c, ← smul_sub]

def complexSecondDerivCLM : (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := LinearMap.toContinuousLinearMap complexSecondDerivLinear

theorem complexSecondDeriv_eq_complexSecondDerivCLM (u : RealFourSpace → ℝ) (y : RealFourSpace) : complexSecondDeriv u y = complexSecondDerivCLM (fderiv ℝ (fderiv ℝ u) y) := by
  rw [complexSecondDeriv, fderiv_gradient_eq_dualEquiv_comp]; rfl

def complexLinearPartLinear : (RealFourSpace →L[ℝ] RealFourSpace) →ₗ[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) where
  toFun := complexLinearPart
  map_add' B B' := by
    simp only [complexLinearPart, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ← smul_add]
    congr 1; abel
  map_smul' c B := by
    simp only [complexLinearPart, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
      smul_comm c, ← smul_sub]
def complexLinearPartCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := LinearMap.toContinuousLinearMap complexLinearPartLinear
theorem complexLinearPartCLM_apply (T : RealFourSpace →L[ℝ] RealFourSpace) : complexLinearPartCLM T = complexLinearPart T := rfl

theorem complexLinearPart_one [hL : Fact OrthogonalComplexStructureFacts] : complexLinearPart 1 = 1 := by
  ext1 v
  have h : complexStructureCLM (complexStructureCLM v) = -v := hL.out.complexStructure_complexStructure v
  simp only [complexLinearPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, h, sub_neg_eq_add, ← two_smul ℝ v,
    smul_smul]
  norm_num

def adjointLinear : (RealFourSpace →L[ℝ] RealFourSpace) →ₗ[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) where
  toFun A := ContinuousLinearMap.adjoint A
  map_add' A A' := map_add _ A A'
  map_smul' c A := by simp
def adjointCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := LinearMap.toContinuousLinearMap adjointLinear

theorem adjointConj_sub_eq (A H H' : RealFourSpace →L[ℝ] RealFourSpace) :
    adjointConj A H - H' = operatorCompL (operatorCompL (adjointCLM (A - 1)) H) A + operatorCompL H (A - 1) + (H - H') := by
  have e : adjointCLM (A - 1) = ContinuousLinearMap.adjoint A - 1 := by
    show ContinuousLinearMap.adjoint (A - 1) = _
    rw [map_sub]
    congr 1
    exact ContinuousLinearMap.adjoint_id
  rw [e]
  ext1 v
  simp only [adjointConj, operatorCompL, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub]
  abel

theorem isInvertible_of_norm_sub_one_lt_one {H : RealFourSpace →L[ℝ] RealFourSpace} (h : ‖H - 1‖ < 1) : H.IsInvertible := by
  have h' : ‖1 - H‖ < 1 := by rwa [norm_sub_rev]
  let u := Units.oneSub (1 - H) h'
  have hu : (u : RealFourSpace →L[ℝ] RealFourSpace) = H := by simp [u, Units.val_oneSub]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ((u⁻¹ : (RealFourSpace →L[ℝ] RealFourSpace)ˣ) : RealFourSpace →L[ℝ] RealFourSpace)) ?_ ?_
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

theorem half_norm_le_norm_apply_of_norm_sub_one_le_half {H : RealFourSpace →L[ℝ] RealFourSpace} (h : ‖H - 1‖ ≤ 1 / 2) (v : RealFourSpace) : 1 / 2 * ‖v‖ ≤ ‖H v‖ := by
  have h1 : ‖(H - 1) v‖ ≤ 1 / 2 * ‖v‖ := ((H - 1).le_opNorm v).trans (by gcongr)
  have e : v = H v - (H - 1) v := by simp
  have h2 := norm_sub_le (H v) ((H - 1) v)
  rw [← e] at h2
  linarith

end MonopoleEquations.NearIdentityCoordinateChange
