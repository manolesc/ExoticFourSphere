import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelSymbolCovariantDeriv
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}

theorem connection_apply_sum_symbol_of_isParallel (hp : IsParallel e U (Γ.cotangentTensor e) Γ' fun _ => principalSymbol γ) (hx : x ∈ U) (i : Fin 4)
    (w : CotangentTensor W) : Γ' x i (∑ j, γ j (w j)) = ∑ j, γ j (Γ x i (w j) - ∑ k, e.connectionCoeff i j k x • w k) := by
  have h := congrArg (fun L => L w) (hp.frameDeriv_add_comp_eq_comp x hx i)
  simpa [Frame.directionalDeriv_const] using h

theorem connection_apply_symbol_of_isParallel (hp : IsParallel e U (Γ.cotangentTensor e) Γ' fun _ => principalSymbol γ) (hx : x ∈ U) (i j : Fin 4)
    (v : W) : Γ' x i (γ j v) = γ j (Γ x i v) - ∑ k, e.connectionCoeff i k j x • γ k v := by
  have h := connection_apply_sum_symbol_of_isParallel hp hx i (WithLp.toLp 2 (Pi.single j v))
  simpa [Pi.single_apply, apply_ite, map_sub, map_sum, Finset.sum_sub_distrib] using h

theorem piLp_sum_apply {ι κ : Type} [Fintype ι] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Finset κ) (f : κ → PiLp 2 (fun _ : ι => V)) (l : ι) :
    (∑ j ∈ s, f j) l = ∑ j ∈ s, f j l := map_sum (piLpProj V l) f s

theorem isParallel_principalSymbol_of_forall {W₀ W₀' : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
    [NormedAddCommGroup W₀'] [InnerProductSpace ℝ W₀'] {Γ₀ : Connection W₀} {Γ₀' : Connection W₀'}
    {g : Fin 4 → (W₀ →L[ℝ] W₀')}
    (h : ∀ x ∈ U, ∀ i (w : CotangentTensor W₀),
      Γ₀' x i (∑ j, g j (w j)) = ∑ j, g j (Γ₀ x i (w j) - ∑ k, e.connectionCoeff i j k x • w k)) :
    IsParallel e U (Γ₀.cotangentTensor e) Γ₀' fun _ => principalSymbol g := by
  refine ⟨contDiffOn_const, fun x hx i => ?_⟩
  ext w
  simpa [Frame.directionalDeriv_const] using h x hx i w

end ParallelSymbolCovariantDeriv
open ParallelSymbolCovariantDeriv
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}

theorem hasParallelAnticommutingSymbol_symm (hΓ : Γ.IsMetricOn U) (hΓ' : Γ'.IsMetricOn U) (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) :
    HasParallelAnticommutingSymbol e U Γ' Γ γs γ := by
  have adj' : ∀ i v w, ⟪γs i v, w⟫ = ⟪v, γ i w⟫ := fun i v w => by
    rw [real_inner_comm w, real_inner_comm (γ i w)]; exact (dt.inner_apply_eq_inner_adjoint i w v).symm
  refine ⟨adj', dt.comp_adjoint_add_comp_adjoint, dt.adjoint_comp_add_adjoint_comp, isParallel_principalSymbol_of_forall fun x hx i w => ?_⟩
  refine ext_inner_right ℝ fun v => ?_
  have key : ∀ j, γ j (Γ x i v) = Γ' x i (γ j v) + ∑ k, e.connectionCoeff i k j x • γ k v := by
    intro j; rw [connection_apply_symbol_of_isParallel dt.symbol_isParallel hx]; abel
  rw [hΓ.inner_apply_eq_neg x hx, sum_inner, sum_inner]
  simp only [adj', key, inner_add_right, inner_sub_left, inner_sum, sum_inner, inner_smul_right,
    inner_smul_left, hΓ'.inner_apply_eq_neg x hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_add,
    RCLike.conj_to_real]
  rw [Finset.sum_comm (f := fun j k => e.connectionCoeff i j k x * ⟪w k, γ j v⟫)]
  simp only [Finset.sum_neg_distrib]
  ring

theorem hasParallelAnticommutingSymbol_cotangentTensor (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) :
    HasParallelAnticommutingSymbol e U (Γ.cotangentTensor e) (Γ'.cotangentTensor e) (fun i => pullbackTensorMap 1 (γ i)) (fun i => pullbackTensorMap 1 (γs i)) ∧
    ∀ k, HasParallelAnticommutingSymbol e U (Γ.cotangentTensorPow e k) (Γ'.cotangentTensorPow e k) (fun i => iteratedTensorMap k 1 (γ i))
      fun i => iteratedTensorMap k 1 (γs i) := by
  refine ⟨⟨fun i v w => ?_, fun i j v => ?_, fun i j w => ?_, isParallel_principalSymbol_of_forall fun x hx i w => ?_⟩,
    fun k => ⟨fun i v w => ?_, fun i j v => ?_, fun i j w => ?_, ⟨contDiffOn_const, fun x hx i => ?_⟩⟩⟩
  · simp [PiLp.inner_apply, cotangentTensorMap_one_apply, dt.inner_apply_eq_inner_adjoint]
  · ext l; simp only [PiLp.add_apply, cotangentTensorMap_one_apply, dt.adjoint_comp_add_adjoint_comp]; split_ifs <;> simp
  · ext l; simp only [PiLp.add_apply, cotangentTensorMap_one_apply, dt.comp_adjoint_add_comp_adjoint]; split_ifs <;> simp
  · ext l
    have h := connection_apply_sum_symbol_of_isParallel dt.symbol_isParallel hx i (WithLp.toLp 2 fun j => w j l)
    simp only [PiLp.toLp_apply] at h
    rw [map_sum] at h
    simp only [Connection.cotangentTensor_apply, piLp_sum_apply, cotangentTensorMap_one_apply, PiLp.sub_apply, PiLp.smul_apply,
      map_sub, map_sum, map_smul, h, Finset.sum_sub_distrib, Finset.smul_sum]
    abel
  · simp only [PiLp.inner_apply, iteratedTensorMap_one_apply, dt.inner_apply_eq_inner_adjoint]
  · ext l; simp only [PiLp.add_apply, iteratedTensorMap_one_apply, dt.adjoint_comp_add_adjoint_comp]; split_ifs <;> simp
  · ext l; simp only [PiLp.add_apply, iteratedTensorMap_one_apply, dt.comp_adjoint_add_comp_adjoint]; split_ifs <;> simp
  · ext w I
    have h := connection_apply_sum_symbol_of_isParallel dt.symbol_isParallel hx i (WithLp.toLp 2 fun j => w j I)
    simp only [PiLp.toLp_apply] at h
    rw [map_sum] at h
    simp only [Frame.directionalDeriv_const, add_apply, zero_apply, zero_add, ContinuousLinearMap.comp_apply, principalSymbol_apply, Connection.cotangentTensor_apply, Connection.cotangentTensorPow_apply,
      piLp_sum_apply, iteratedTensorMap_one_apply, PiLp.sub_apply, PiLp.smul_apply,
      map_sub, map_sum, map_smul, h, Finset.sum_sub_distrib, Finset.smul_sum]
    abel

namespace ParallelSymbolCovariantDeriv
theorem orthogonalSum_fst_sum {κ A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (s : Finset κ) (f : κ → OrthogonalSum A B) :
    (∑ j ∈ s, f j).fst = ∑ j ∈ s, (f j).fst := map_sum (orthogonalSumFst A B) f s
theorem orthogonalSum_snd_sum {κ A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (s : Finset κ) (f : κ → OrthogonalSum A B) :
    (∑ j ∈ s, f j).snd = ∑ j ∈ s, (f j).snd := map_sum (orthogonalSumSnd A B) f s
theorem orthogonalSum_ext {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] {a b : OrthogonalSum A B} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)
end ParallelSymbolCovariantDeriv

theorem hasParallelAnticommutingSymbol_orthogonalSum {W₁ W₁' W₂ W₂' : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] [NormedAddCommGroup W₂'] [InnerProductSpace ℝ W₂']
    {Γ₁ : Connection W₁} {Γ₁' : Connection W₁'} {Γ₂ : Connection W₂} {Γ₂' : Connection W₂'} {γ₁ γs₁ γ₂ γs₂}
    (d1 : HasParallelAnticommutingSymbol e U Γ₁ Γ₁' γ₁ γs₁) (d2 : HasParallelAnticommutingSymbol e U Γ₂ Γ₂' γ₂ γs₂) :
    HasParallelAnticommutingSymbol e U (Γ₁.orthogonalSum Γ₂) (Γ₁'.orthogonalSum Γ₂')
      (fun i => orthogonalSumProd (γ₁ i ∘L orthogonalSumFst W₁ W₂) (γ₂ i ∘L orthogonalSumSnd W₁ W₂))
      fun i => orthogonalSumProd (γs₁ i ∘L orthogonalSumFst W₁' W₂') (γs₂ i ∘L orthogonalSumSnd W₁' W₂') := by
  refine ⟨fun i v w => ?_, fun i j v => ?_, fun i j w => ?_, isParallel_principalSymbol_of_forall fun x hx i w => ?_⟩
  · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (d1.inner_apply_eq_inner_adjoint i v.fst w.fst) (d2.inner_apply_eq_inner_adjoint i v.snd w.snd)
  · refine orthogonalSum_ext ?_ ?_
    · simp only [WithLp.add_fst, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, d1.adjoint_comp_add_adjoint_comp]
      split_ifs <;> simp
    · simp only [WithLp.add_snd, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, d2.adjoint_comp_add_adjoint_comp]
      split_ifs <;> simp
  · refine orthogonalSum_ext ?_ ?_
    · simp only [WithLp.add_fst, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, d1.comp_adjoint_add_comp_adjoint]
      split_ifs <;> simp
    · simp only [WithLp.add_snd, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, d2.comp_adjoint_add_comp_adjoint]
      split_ifs <;> simp
  · have h1 := connection_apply_sum_symbol_of_isParallel d1.symbol_isParallel hx i (WithLp.toLp 2 fun j => (w j).fst)
    have h2 := connection_apply_sum_symbol_of_isParallel d2.symbol_isParallel hx i (WithLp.toLp 2 fun j => (w j).snd)
    refine orthogonalSum_ext ?_ ?_
    · simp only [Connection.orthogonalSum, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, orthogonalSum_fst_sum, h1,
        WithLp.sub_fst, WithLp.smul_fst, Connection.cotangentTensor_apply, PiLp.sub_apply, piLp_sum_apply, PiLp.smul_apply,
        map_sub, map_sum, map_smul]
      rw [← map_sum, h1]; simp only [map_sub, map_sum, map_smul]
    · simp only [Connection.orthogonalSum, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, orthogonalSum_snd_sum, h2,
        WithLp.sub_snd, WithLp.smul_snd, Connection.cotangentTensor_apply, PiLp.sub_apply, piLp_sum_apply, PiLp.smul_apply,
        map_sub, map_sum, map_smul]
      rw [← map_sum, h2]; simp only [map_sub, map_sum, map_smul]

end MonopoleEquations
