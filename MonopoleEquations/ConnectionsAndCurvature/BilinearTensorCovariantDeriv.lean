import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivBilinear
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem norm_toLp_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℝ}
    (hc : 0 ≤ c) (f : Fin 4 → W'') (w : CotangentTensor V) (h : ∀ j, ‖f j‖ ≤ c * ‖w j‖) :
    ‖(WithLp.toLp 2 f : CotangentTensor W'')‖ ≤ c * ‖w‖ := by
  have h2 : ‖(WithLp.toLp 2 f : CotangentTensor W'')‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

def bilinTensorLeft (β : W →L[ℝ] W' →L[ℝ] W'') : CotangentTensor W →L[ℝ] W' →L[ℝ] CotangentTensor W'' :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (w : CotangentTensor W) (v : W') => (WithLp.toLp 2 fun j => β (w j) v : CotangentTensor W''))
      (fun w₁ w₂ v => PiLp.ext fun j => by simp)
      (fun c w v => PiLp.ext fun j => by simp)
      (fun w v₁ v₂ => PiLp.ext fun j => by simp)
      (fun c w v => PiLp.ext fun j => by simp))
    ‖β‖ fun w v => by
      refine (norm_toLp_le (c := ‖β‖ * ‖v‖) (by positivity) _ w fun j => ?_).trans (le_of_eq (by ring))
      exact (β.le_opNorm₂ _ _).trans (le_of_eq (by ring))

def bilinTensorRight (β : W →L[ℝ] W' →L[ℝ] W'') : W →L[ℝ] CotangentTensor W' →L[ℝ] CotangentTensor W'' :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (u : W) (w : CotangentTensor W') => (WithLp.toLp 2 fun j => β u (w j) : CotangentTensor W''))
      (fun u₁ u₂ w => PiLp.ext fun j => by simp)
      (fun c u w => PiLp.ext fun j => by simp)
      (fun u w₁ w₂ => PiLp.ext fun j => by simp)
      (fun c u w => PiLp.ext fun j => by simp))
    ‖β‖ fun u w => by
      refine (norm_toLp_le (c := ‖β‖ * ‖u‖) (by positivity) _ w fun j => ?_).trans (le_of_eq (by ring))
      exact (β.le_opNorm₂ _ _).trans (le_of_eq (by ring))

@[simp] theorem bilinTensorLeft_apply (β : W →L[ℝ] W' →L[ℝ] W'') (w : CotangentTensor W) (v : W') (j : Fin 4) :
    bilinTensorLeft β w v j = β (w j) v := rfl
@[simp] theorem bilinTensorRight_apply (β : W →L[ℝ] W' →L[ℝ] W'') (u : W) (w : CotangentTensor W') (j : Fin 4) :
    bilinTensorRight β u w j = β u (w j) := rfl
theorem norm_bilinTensorLeft_le (β : W →L[ℝ] W' →L[ℝ] W'') : ‖bilinTensorLeft β‖ ≤ ‖β‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg _) _
theorem norm_bilinTensorRight_le (β : W →L[ℝ] W' →L[ℝ] W'') : ‖bilinTensorRight β‖ ≤ ‖β‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg _) _

theorem covariantDerivAlong_bilinear_eq {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} {u : RealFourSpace → W} {v : RealFourSpace → W'} (hβ : IsParallelBilinear U Γ Γ' Γ'' β) {x : RealFourSpace}
    (hx : x ∈ U) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    covariantDerivAlong e Γ'' i (fun y => β (u y) (v y)) x =
      β (covariantDerivAlong e Γ i u x) (v x) + β (u x) (covariantDerivAlong e Γ' i v x) := by
  simp only [covariantDerivAlong, Frame.directionalDeriv_bilinear β hu hv, hβ x hx, map_add, add_apply]
  abel

theorem isParallelBilinear_bilinTensorLeft {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} (hβ : IsParallelBilinear U Γ Γ' Γ'' β) :
    IsParallelBilinear U (Γ.cotangentTensor e) Γ' (Γ''.cotangentTensor e) (bilinTensorLeft β) := by
  intro x hx i w v
  refine PiLp.ext fun j => ?_
  simp only [Connection.cotangentTensor_apply, bilinTensorLeft_apply, PiLp.add_apply, hβ x hx, map_sub, map_sum, map_smul,
    sub_apply, sum_apply, smul_apply,
    add_apply]
  abel

theorem isParallelBilinear_bilinTensorRight {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} (hβ : IsParallelBilinear U Γ Γ' Γ'' β) :
    IsParallelBilinear U Γ (Γ'.cotangentTensor e) (Γ''.cotangentTensor e) (bilinTensorRight β) := by
  intro x hx i u w
  refine PiLp.ext fun j => ?_
  simp only [Connection.cotangentTensor_apply, bilinTensorRight_apply, PiLp.add_apply, hβ x hx, map_sub, map_sum, map_smul,
    sub_apply, sum_apply, smul_apply,
    add_apply]
  abel

theorem covariantDeriv_bilinear_eq {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} {u : RealFourSpace → W} {v : RealFourSpace → W'} (hβ : IsParallelBilinear U Γ Γ' Γ'' β) {x : RealFourSpace}
    (hx : x ∈ U) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    covariantDeriv e Γ'' (fun y => β (u y) (v y)) x = bilinTensorLeft β (covariantDeriv e Γ u x) (v x) + bilinTensorRight β (u x) (covariantDeriv e Γ' v x) := by
  refine PiLp.ext fun i => ?_
  simp only [covariantDeriv_apply, PiLp.add_apply, bilinTensorLeft_apply, bilinTensorRight_apply, covariantDerivAlong_bilinear_eq hβ hx hu hv]

theorem differentiableAt_of_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace} {f : RealFourSpace → A}
    {x : RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

theorem differentiableAt_bilinear_apply {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
    (B : A →L[ℝ] A' →L[ℝ] A'') {f : RealFourSpace → A} {g : RealFourSpace → A'} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => B (f y) (g y)) x :=
  (B.differentiableAt.comp x hf).clm_apply hg

theorem contDiffOn_bilinear_apply {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
    (B : A →L[ℝ] A' →L[ℝ] A'') {f : RealFourSpace → A} {g : RealFourSpace → A'} {U : Set RealFourSpace}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun y => B (f y) (g y)) U :=
  (B.contDiff.comp_contDiffOn hf).clm_apply hg

theorem iteratedCovariantDerivTensor_add {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {g₁ g₂ : RealFourSpace → W} (hU : IsOpen U)
    (k : ℕ) (h₁ : ∀ j < k, ∀ y ∈ U, DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ j g₁) y)
    (h₂ : ∀ j < k, ∀ y ∈ U, DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ j g₂) y) :
    ∀ x ∈ U, iteratedCovariantDerivTensor e Γ k (fun y => g₁ y + g₂ y) x = iteratedCovariantDerivTensor e Γ k g₁ x + iteratedCovariantDerivTensor e Γ k g₂ x := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    have hev : iteratedCovariantDerivTensor e Γ k (fun y => g₁ y + g₂ y) =ᶠ[𝓝 x]
        fun y => iteratedCovariantDerivTensor e Γ k g₁ y + iteratedCovariantDerivTensor e Γ k g₂ y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
        ih (fun j hj => h₁ j (by omega)) (fun j hj => h₂ j (by omega)) y hy
    refine PiLp.ext fun I => ?_
    rw [iteratedCovariantDeriv_succ_apply, (covariantDerivAlong_congr hev (I 0)).eq_of_nhds,
      covariantDerivAlong_add (h₁ k (by omega) x hx) (h₂ k (by omega) x hx)]
    rfl

theorem snoc_apply_zero {k : ℕ} (J : Fin (k + 1) → Fin 4) (j : Fin 4) :
    (Fin.snoc (α := fun _ => Fin 4) J j : Fin (k + 2) → Fin 4) 0 = J 0 := by
  rw [← Fin.cons_self_tail J, ← Fin.cons_snoc_eq_snoc_cons]; simp

theorem tail_snoc_eq_snoc_tail {k : ℕ} (J : Fin (k + 1) → Fin 4) (j : Fin 4) :
    Fin.tail (Fin.snoc (α := fun _ => Fin 4) J j : Fin (k + 2) → Fin 4) =
      Fin.snoc (α := fun _ => Fin 4) (Fin.tail J) j := by
  conv_lhs => rw [← Fin.cons_self_tail J, ← Fin.cons_snoc_eq_snoc_cons]
  simp

@[simp] theorem cotangentTensorPowSnoc_apply (k : ℕ) (w : CotangentTensorPow (k + 1) W) (I : Fin k → Fin 4) (j : Fin 4) :
    cotangentTensorPowSnoc W k w I j = w (Fin.snoc (α := fun _ => Fin 4) I j) := rfl

theorem cotangentTensorPowSnoc_iteratedCovariantDerivTensor_succ (hT : CotangentTensorPowRebracketing) (hP : ParallelMapProperties) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W}
    {f : RealFourSpace → W} (hU : IsOpen U) (k : ℕ)
    (hf : ∀ j ≤ k, ∀ y ∈ U, DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ j f) y) :
    ∀ x ∈ U, cotangentTensorPowSnoc W k (iteratedCovariantDerivTensor e Γ (k + 1) f x) = iteratedCovariantDerivTensor e (Γ.cotangentTensor e) k (covariantDeriv e Γ f) x := by
  induction k with
  | zero =>
    intro x hx
    have h0 := hf 0 le_rfl x hx
    have hd : DifferentiableAt ℝ f x :=
      (piLpProj W (Fin.elim0 : Fin 0 → Fin 4)).differentiableAt.comp x h0
    refine PiLp.ext fun I => PiLp.ext fun j => ?_
    rw [cotangentTensorPowSnoc_apply, iteratedCovariantDeriv_succ_apply]
    have h1 : (Fin.snoc (α := fun _ => Fin 4) I j : Fin 1 → Fin 4) 0 = j := rfl
    rw [h1]
    show e.directionalDeriv j (iteratedCovariantDerivTensor e Γ 0 f) x _ + Γ.cotangentTensorPow e 0 x j (iteratedCovariantDerivTensor e Γ 0 f x) _ = covariantDerivAlong e Γ j f x
    rw [Frame.directionalDeriv_piLp_apply h0, Connection.cotangentTensorPow_apply]
    simp only [iteratedCovariantDerivTensor_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rfl
  | succ k ih =>
    intro x hx
    have ih' := ih (fun j hj => hf j (by omega))
    have hev : iteratedCovariantDerivTensor e (Γ.cotangentTensor e) k (covariantDeriv e Γ f) =ᶠ[𝓝 x] fun y => cotangentTensorPowSnoc W k (iteratedCovariantDerivTensor e Γ (k + 1) f y) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (ih' y hy).symm
    have hpar := (hT.isParallel e U Γ k 0).2.1
    have hc : ∀ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensorPow e k) i (fun y => cotangentTensorPowSnoc W k (iteratedCovariantDerivTensor e Γ (k + 1) f y)) x =
        cotangentTensorPowSnoc W k (covariantDerivAlong e (Γ.cotangentTensorPow e (k + 1)) i (iteratedCovariantDerivTensor e Γ (k + 1) f) x) :=
      hP.covariantDerivAlong_map_eq hU hpar x hx (hf (k + 1) (by omega) x hx)
    refine PiLp.ext fun J => PiLp.ext fun j => ?_
    rw [iteratedCovariantDeriv_succ_apply e (Γ.cotangentTensor e), (covariantDerivAlong_congr hev (J 0)).eq_of_nhds, hc (J 0), cotangentTensorPowSnoc_apply,
      cotangentTensorPowSnoc_apply, iteratedCovariantDeriv_succ_apply, snoc_apply_zero, tail_snoc_eq_snoc_tail]

theorem cotangentTensorPowSnoc_iteratedTensorMap (k : ℕ) (κ : W' →L[ℝ] W'') (w : CotangentTensorPow (k + 1) W') :
    cotangentTensorPowSnoc W'' k (iteratedTensorMap (k + 1) 1 κ w) = iteratedTensorMap k 1 (pullbackTensorMap 1 κ) (cotangentTensorPowSnoc W' k w) := by
  refine PiLp.ext fun I => PiLp.ext fun j => ?_
  rw [cotangentTensorPowSnoc_apply, iteratedTensorMap_one_apply, iteratedTensorMap_one_apply, cotangentTensorMap_one_apply, cotangentTensorPowSnoc_apply]

theorem cotangentTensorMap_one_eq_bilinTensorRight (β : W →L[ℝ] W' →L[ℝ] W'') (a : W) : pullbackTensorMap 1 (β a) = bilinTensorRight β a := by
  ext w j
  rw [cotangentTensorMap_one_apply, bilinTensorRight_apply]

def tensorPowSnocSymm (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (k : ℕ) :
    CotangentTensorPow k (CotangentTensor W) →L[ℝ] CotangentTensorPow (k + 1) W :=
  piLpCLM fun J => piLpProj W (J (Fin.last k)) ∘L piLpProj (CotangentTensor W) (Fin.init J)

theorem tensorPowSnocSymm_cotangentTensorPowSnoc (k : ℕ) (w : CotangentTensorPow (k + 1) W) : tensorPowSnocSymm W k (cotangentTensorPowSnoc W k w) = w := by
  refine PiLp.ext fun J => ?_
  simp only [tensorPowSnocSymm, piLpCLM_apply, ContinuousLinearMap.comp_apply, piLpProj_apply, cotangentTensorPowSnoc_apply,
    Fin.snoc_init_self]

theorem sum_shift_left_mul_le_convolution_succ (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a (j + 1) * b (k - j) ≤
      ∑ j ∈ Finset.range (k + 1 + 1), a j * b (k + 1 - j) := by
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (ha 0) (hb _))

theorem sum_mul_shift_right_le_convolution_succ (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a j * b (k - j + 1) ≤
      ∑ j ∈ Finset.range (k + 1 + 1), a j * b (k + 1 - j) := by
  rw [Finset.sum_range_succ _ (k + 1)]
  have : ∑ j ∈ Finset.range (k + 1), a j * b (k - j + 1) =
      ∑ j ∈ Finset.range (k + 1), a j * b (k + 1 - j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj
      rw [show k - j + 1 = k + 1 - j by omega]
  rw [this]
  exact le_add_of_nonneg_right (mul_nonneg (ha _) (hb _))

theorem sum_shift_left_mul_le_shift_left_range_succ (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (k : ℕ) :
    ∑ j ∈ Finset.range k, a (j + 1) * b (k - 1 - j + 1) ≤
      ∑ j ∈ Finset.range (k + 1), a (j + 1) * b (k + 1 - 1 - j) := by
  rw [Finset.sum_range_succ _ k]
  have : ∑ j ∈ Finset.range k, a (j + 1) * b (k - 1 - j + 1) =
      ∑ j ∈ Finset.range k, a (j + 1) * b (k + 1 - 1 - j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj
      rw [show k - 1 - j + 1 = k + 1 - 1 - j by omega]
  rw [this]
  exact le_add_of_nonneg_right (mul_nonneg (ha _) (hb _))

end CovariantDerivBilinear
end MonopoleEquations
