import MonopoleEquations.ControlledCharts.NearIdentityInverse
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityInverse
open MonopoleEquations.BubbleGluing

section
variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem hasUniformDerivBounds_const [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (hc : ∃ C, ∀ i, ‖c i‖ ≤ C * w i)
    (hw : ∀ i, 0 ≤ w i) : HasUniformDerivBounds k S w fun i _ => c i :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).1 c hc hw

theorem hasUniformDerivBounds_mono [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k k' : ℕ} {S S' : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (hk : k' ≤ k) (hS : ∀ i, S' i ⊆ S i) (hw : ∃ C, 0 ≤ C ∧ ∀ i, (S' i).Nonempty → w i ≤ C * w' i) :
    HasUniformDerivBounds k' S' w' g :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w').2.2.1 g k' S' h hk hS hw

theorem hasUniformDerivBounds_congr [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' h h'

theorem hasUniformDerivBounds_add [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w fun i x => g i x + g' i x :=
  ((hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').1

theorem hasUniformDerivBounds_succ_iff [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} :
    HasUniformDerivBounds (k + 1) S w g ↔ HasUniformDerivBounds 0 S w g ∧ HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) :=
  (hU.out (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g

theorem hasUniformDerivBounds_comp [hU : Fact UniformDerivBoundsClosedUnderComp] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (S' : ι → Set A) (F : ι → A → B)
    (h : ι → E → A) (hF : HasUniformDerivBounds (k + 1) S' w F) (hm : ∀ i, MapsTo (h i) (S i) (S' i))
    (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hd : HasUniformDerivBounds k S 1 fun i => fderiv ℝ (h i)) :
    HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i :=
  (hU.out (ι := ι) (E := E) (A := A) (B := B) k S w).1 S' F h hF hm hs hd

theorem hasUniformDerivBounds_inverse_sub_inverse [hU : Fact UniformBoundsInvLogDetInvSqrt] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ℝ) (H H' : ι → E → (RealFourSpace →L[ℝ] RealFourSpace))
    (hc : 0 < c) (hH : HasUniformDerivBounds k S 1 H) (hl : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H i x v‖) (hH' : HasUniformDerivBounds k S 1 H')
    (hl' : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H' i x v‖) (hd : HasUniformDerivBounds k S w fun i x => H i x - H' i x) :
    HasUniformDerivBounds k S w fun i x => (H i x).inverse - (H' i x).inverse :=
  (((hU.out (ι := ι) (E := E) k S w c H H' hc hH).1 hl).2.2 hH' hl' hd).1
end

def IsNearIdentityData (k : ℕ) (q : (RealFourSpace → RealFourSpace) × ℝ) : Prop :=
  0 ≤ q.2 ∧ q.2 ≤ 1 / 4 ∧ q.1 0 = 0 ∧ IsSmoothWithDerivBound (k + 1) (ball 0 2) (fun x => q.1 x - x) q.2
abbrev NearIdentityData (k : ℕ) : Type := {q : (RealFourSpace → RealFourSpace) × ℝ // IsNearIdentityData k q}

section
variable (k : ℕ)
def bound (i : NearIdentityData k) : ℝ := i.1.2
def invSubId (i : NearIdentityData k) (y : RealFourSpace) : RealFourSpace := invOnBall i.1.1 y - y
def fderivSubId (i : NearIdentityData k) : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fderiv ℝ (fun x => i.1.1 x - x)
def unitBall : NearIdentityData k → Set RealFourSpace := fun _ => ball 0 1

variable {k}
theorem contDiffAt_invOnBall_of_nearIdentityData (i : NearIdentityData k) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) : ContDiffAt ℝ ∞ (invOnBall i.1.1) y :=
  (contDiffAt_invOnBall_and_fderiv_eq i.2.2.2.2 i.2.2.1 hy).1

theorem isSmoothNear_invOnBall (i : NearIdentityData k) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) : IsSmoothNear (invOnBall i.1.1) y := by
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact contDiffAt_invOnBall_of_nearIdentityData i hz

theorem contDiffAt_fderivSubId (i : NearIdentityData k) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) : ContDiffAt ℝ ∞ (fderivSubId k i) x :=
  (contDiffAt_sub_id i.2.2.2.2 hx).fderiv_right (m := ∞) (by exact_mod_cast le_top)

theorem fderiv_invSubId (i : NearIdentityData k) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    fderiv ℝ (invSubId k i) y = fderiv ℝ (invOnBall i.1.1) y - 1 := by
  show fderiv ℝ (fun y => invOnBall i.1.1 y - y) y = _
  rw [fderiv_fun_sub ((contDiffAt_invOnBall_of_nearIdentityData i hy).differentiableAt withTop_top_ne_zero) differentiableAt_fun_id, fderiv_id']
  rfl

theorem hasUniformDerivBounds_fderivSubId (m : ℕ) (hm : m ≤ k) : HasUniformDerivBounds m (fun _ : NearIdentityData k => ball (0 : RealFourSpace) (3 / 2)) (bound k) (fderivSubId k) := by
  have hs : ball (0 : RealFourSpace) (3 / 2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  refine ⟨fun i x hx => ?_, 1, zero_le_one, fun i x hx j hj => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (hs hx)] with z hz
    exact contDiffAt_fderivSubId i hz
  · rw [one_mul, fderivSubId, norm_iteratedFDeriv_fderiv]
    exact (i.2.2.2.2 x (hs hx)).2 (j + 1) (by omega)

theorem hasUniformDerivBounds_zero_invSubId : HasUniformDerivBounds 0 (unitBall k) (bound k) (invSubId k) := by
  refine ⟨fun i x hx => ?_, 1, zero_le_one, fun i x hx j hj => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact (contDiffAt_invOnBall_of_nearIdentityData i hz).sub contDiffAt_id
  · obtain rfl : j = 0 := by omega
    rw [one_mul, norm_iteratedFDeriv_zero]
    exact norm_invOnBall_sub_le i.2.2.2.2 i.2.2.1 hx

theorem hasUniformDerivBounds_zero_fderivSubId_comp : HasUniformDerivBounds 0 (unitBall k) (bound k) (fun i y => fderivSubId k i (invOnBall i.1.1 y)) := by
  refine ⟨fun i x hx => ?_, 1, zero_le_one, fun i x hx j hj => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    have h1 := (norm_invOnBall_lt_and_apply_eq i.2.2.2.2 i.2.2.1 hz).1
    exact (contDiffAt_fderivSubId i (mem_ball_zero_iff.2 (by linarith))).comp z (contDiffAt_invOnBall_of_nearIdentityData i hz)
  · obtain rfl : j = 0 := by omega
    rw [one_mul, norm_iteratedFDeriv_zero]
    have h1 := (norm_invOnBall_lt_and_apply_eq i.2.2.2.2 i.2.2.1 hx).1
    exact norm_fderiv_sub_id_le i.2.2.2.2 (mem_ball_zero_iff.2 (by linarith))

variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformBoundsInvLogDetInvSqrt]

theorem hasUniformDerivBounds_const_one (m : ℕ) : HasUniformDerivBounds m (unitBall k) 1 (fun (_ : NearIdentityData k) (_ : RealFourSpace) => (1 : RealFourSpace →L[ℝ] RealFourSpace)) :=
  hasUniformDerivBounds_const m (unitBall k) 1 (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace))
    ⟨1, fun _ => by show ‖(1 : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ 1 * 1; rw [one_mul]; exact ContinuousLinearMap.norm_id_le⟩
    (fun _ => zero_le_one)

theorem hasUniformDerivBounds_one_of_bound {m : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : NearIdentityData k → RealFourSpace → A}
    (h : HasUniformDerivBounds m (unitBall k) (bound k) g) : HasUniformDerivBounds m (unitBall k) 1 g :=
  hasUniformDerivBounds_mono h le_rfl (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by show i.1.2 ≤ 1 * 1; linarith [i.2.2.1]⟩

theorem hasUniformDerivBounds_succ_fderivSubId_comp (m : ℕ) (hm : m + 1 ≤ k) (hP : HasUniformDerivBounds (m + 1) (unitBall k) (bound k) (invSubId k)) :
    HasUniformDerivBounds (m + 1) (unitBall k) (bound k) (fun i y => fderivSubId k i (invOnBall i.1.1 y)) := by
  have h1 := hasUniformDerivBounds_one_of_bound (hasUniformDerivBounds_succ_iff.1 hP).2
  have h4 := hasUniformDerivBounds_add h1 (hasUniformDerivBounds_const_one m)
  have hd : HasUniformDerivBounds m (unitBall k) 1 fun i => fderiv ℝ (invOnBall i.1.1) := hasUniformDerivBounds_congr h4 fun i x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    rw [fderiv_invSubId i hz]; exact (sub_add_cancel _ _).symm
  exact hasUniformDerivBounds_comp m (unitBall k) (bound k) (fun _ => ball (0 : RealFourSpace) (3 / 2)) (fderivSubId k) (fun i => invOnBall i.1.1) (hasUniformDerivBounds_fderivSubId (m + 1) hm)
    (fun i y hy => mem_ball_zero_iff.2 (norm_invOnBall_lt_and_apply_eq i.2.2.2.2 i.2.2.1 hy).1) (fun i y hy => isSmoothNear_invOnBall i hy) hd

theorem hasUniformDerivBounds_fderiv_invSubId (m : ℕ) (hQ : HasUniformDerivBounds m (unitBall k) (bound k) (fun i y => fderivSubId k i (invOnBall i.1.1 y))) :
    HasUniformDerivBounds m (unitBall k) (bound k) fun i => fderiv ℝ (invSubId k i) := by
  have hA : ∀ (i : NearIdentityData k), ∀ y ∈ unitBall k i, ‖fderivSubId k i (invOnBall i.1.1 y)‖ ≤ 1 / 4 := fun i y hy => by
    have h1 := (norm_invOnBall_lt_and_apply_eq i.2.2.2.2 i.2.2.1 hy).1
    exact (norm_fderiv_sub_id_le i.2.2.2.2 (mem_ball_zero_iff.2 (by linarith) : invOnBall i.1.1 y ∈ ball (0 : RealFourSpace) 2)).trans i.2.2.1
  have hH := hasUniformDerivBounds_add (hasUniformDerivBounds_const_one m) (hasUniformDerivBounds_one_of_bound hQ)
  have hd : HasUniformDerivBounds m (unitBall k) (bound k) fun i y => ((1 : RealFourSpace →L[ℝ] RealFourSpace) + fderivSubId k i (invOnBall i.1.1 y)) - 1 :=
    hasUniformDerivBounds_congr hQ fun i x hx => Filter.Eventually.of_forall fun z => add_sub_cancel_left _ _
  have hl : ∀ i, ∀ y ∈ unitBall k i, ∀ v : RealFourSpace, 1 / 2 * ‖v‖ ≤ ‖((1 : RealFourSpace →L[ℝ] RealFourSpace) + fderivSubId k i (invOnBall i.1.1 y)) v‖ := by
    intro i y hy v
    have h1 := hA i y hy
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
    have h2 := (fderivSubId k i (invOnBall i.1.1 y)).le_opNorm v
    have h3 : ‖v‖ ≤ ‖v + fderivSubId k i (invOnBall i.1.1 y) v‖ + ‖fderivSubId k i (invOnBall i.1.1 y) v‖ := by
      calc ‖v‖ = ‖(v + fderivSubId k i (invOnBall i.1.1 y) v) - fderivSubId k i (invOnBall i.1.1 y) v‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg v, norm_nonneg (fderivSubId k i (invOnBall i.1.1 y))]
  have hl' : ∀ (i : NearIdentityData k), ∀ y ∈ unitBall k i, ∀ v : RealFourSpace, 1 / 2 * ‖v‖ ≤ ‖(1 : RealFourSpace →L[ℝ] RealFourSpace) v‖ := by
    intro i y hy v
    rw [ContinuousLinearMap.one_apply]; linarith [norm_nonneg v]
  have hinv := hasUniformDerivBounds_inverse_sub_inverse m (unitBall k) (bound k) (1 / 2) (fun i y => (1 : RealFourSpace →L[ℝ] RealFourSpace) + fderivSubId k i (invOnBall i.1.1 y))
    (fun _ _ => 1) (by norm_num) hH hl (hasUniformDerivBounds_const_one m) hl' hd
  have hi1 : (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse = 1 := ContinuousLinearMap.inverse_id
  refine hasUniformDerivBounds_congr hinv fun i x hx => ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  rw [fderiv_invSubId i hz, (contDiffAt_invOnBall_and_fderiv_eq i.2.2.2.2 i.2.2.1 hz).2, hi1]
  rfl

theorem hasUniformDerivBounds_invSubId : ∀ m ≤ k, HasUniformDerivBounds m (unitBall k) (bound k) (invSubId k) := by
  intro m
  induction m with
  | zero => intro _; exact hasUniformDerivBounds_zero_invSubId
  | succ m ih =>
    intro hm
    refine hasUniformDerivBounds_succ_iff.2 ⟨hasUniformDerivBounds_zero_invSubId, hasUniformDerivBounds_fderiv_invSubId m ?_⟩
    cases m with
    | zero => exact hasUniformDerivBounds_zero_fderivSubId_comp
    | succ m' => exact hasUniformDerivBounds_succ_fderivSubId_comp m' (by omega) (ih (by omega))

end
end MonopoleEquations.NearIdentityInverse

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.NearIdentityInverse

theorem existsInverseNearId_of_uniformBounds [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformBoundsInvLogDetInvSqrt] : ExistsInverseNearId := by
  intro k
  obtain ⟨hsm, C, hC0, hC⟩ := hasUniformDerivBounds_invSubId (k := k) k le_rfl
  refine ⟨1 / 4, C, by norm_num, hC0, fun Ph ε hε0 hε hP0 hCk => ?_⟩
  let i : NearIdentityData k := ⟨(Ph, ε), hε0, hε, hP0, hCk⟩
  refine ⟨invOnBall Ph, invOnBall_zero hCk hε hP0, fun y hy => ⟨hsm i y hy, fun j hj => hC i y hy j hj⟩, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := norm_invOnBall_lt_and_apply_eq hCk hε hy
  exact ⟨mem_ball_zero_iff.2 h1, h2⟩

instance instFactInverseNearIdentity [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformBoundsInvLogDetInvSqrt] : Fact ExistsInverseNearId :=
  ⟨existsInverseNearId_of_uniformBounds⟩

end MonopoleEquations.BubbleGluing
