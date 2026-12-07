import MonopoleEquations.ConnectionsAndCurvature.TensorPowerRebracketingParallel
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TensorPowerRebracketing
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem covariantDerivAlong_clm_comp {e : Frame} {Γ : Connection W} {Γ' : Connection W'} (κ : W →L[ℝ] W') {x : RealFourSpace}
    (h : ∀ i w, Γ' x i (κ w) = κ (Γ x i w)) {v : RealFourSpace → W} (hv : DifferentiableAt ℝ v x)
    (i : Fin 4) : covariantDerivAlong e Γ' i (fun y => κ (v y)) x = κ (covariantDerivAlong e Γ i v x) := by
  simp only [covariantDerivAlong, Frame.directionalDeriv_continuousLinearMap κ hv, h, map_add]

theorem iteratedCovariantDerivTensor_cast (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) {n m : ℕ} (h : n = m)
    (K : Fin m → Fin 4) : iteratedCovariantDerivTensor e Γ n u x (fun c => K (Fin.cast h c)) = iteratedCovariantDerivTensor e Γ m u x K := by
  subst h; rfl

theorem snoc_eq_cons_snoc_tail {k : ℕ} (I : Fin (k + 1) → Fin 4) (j : Fin 4) :
    (Fin.snoc (α := fun _ => Fin 4) I j : Fin (k + 1 + 1) → Fin 4) =
      Fin.cons (I 0) (Fin.snoc (α := fun _ => Fin 4) (Fin.tail I) j) := by
  conv_lhs => rw [← Fin.cons_self_tail I]
  exact (Fin.cons_snoc_eq_snoc_cons (I 0) (Fin.tail I) j).symm

theorem append_of_fin_zero {l : ℕ} (I : Fin 0 → Fin 4) (J : Fin l → Fin 4) :
    Fin.append I J = fun c => J (Fin.cast (Nat.zero_add l) c) := by
  funext c
  refine Fin.addCases (fun a => a.elim0) (fun b => ?_) c
  rw [Fin.append_right]
  congr 1
  ext; simp

theorem append_cast_zero {k l : ℕ} (h : k + l + 1 = k + 1 + l) (I : Fin (k + 1) → Fin 4)
    (J : Fin l → Fin 4) : Fin.append I J (Fin.cast h 0) = I 0 := by
  have : (Fin.cast h 0 : Fin (k + 1 + l)) = Fin.castAdd l 0 := by ext; simp
  rw [this, Fin.append_left]

theorem tail_append_cast {k l : ℕ} (h : k + l + 1 = k + 1 + l) (I : Fin (k + 1) → Fin 4)
    (J : Fin l → Fin 4) :
    Fin.tail (fun c => Fin.append I J (Fin.cast h c)) = Fin.append (Fin.tail I) J := by
  funext c
  refine Fin.addCases (fun a => ?_) (fun b => ?_) c
  · have : (Fin.cast h (Fin.castAdd l a).succ : Fin (k + 1 + l)) = Fin.castAdd l a.succ := by
      ext; simp
    simp only [Fin.tail, this, Fin.append_left]
  · have : (Fin.cast h (Fin.natAdd k b).succ : Fin (k + 1 + l)) = Fin.natAdd (k + 1) b := by
      ext; simp; omega
    simp only [Fin.tail, this, Fin.append_right]

section
variable {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W}

theorem cotangentTensorPowSnoc_iteratedCovariantDerivTensor (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) (k : ℕ) :
    ∀ y ∈ U, cotangentTensorPowSnoc W k (iteratedCovariantDerivTensor e Γ (k + 1) u y) = iteratedCovariantDerivTensor e (Γ.cotangentTensor e) k (covariantDeriv e Γ u) y := by
  have hd : ∀ n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ n u) y :=
    fun n y hy => he.differentiableAt (contDiffOn_iteratedCovariantDeriv he hΓ hu n) hy
  induction k with
  | zero =>
    intro y hy
    refine PiLp.ext fun I => PiLp.ext fun j => ?_
    rw [cotangentTensorPowSnoc_apply, iteratedCovariantDeriv_succ_apply]
    have h0 : (Fin.snoc (α := fun _ => Fin 4) I j : Fin (0 + 1) → Fin 4) 0 = j :=
      Fin.snoc_last (α := fun _ => Fin 4) (p := I) (x := j)
    rw [h0]
    let κ0 : W →L[ℝ] CotangentTensorPow 0 W := piLpCLM fun _ => ContinuousLinearMap.id ℝ W
    have hκ : ∀ i w, Γ.cotangentTensorPow e 0 y i (κ0 w) = κ0 (Γ y i w) := fun i w => by
      refine PiLp.ext fun K => ?_
      simp [κ0, Connection.cotangentTensorPow_apply]
    show (covariantDerivAlong e (Γ.cotangentTensorPow e 0) j (fun z => κ0 (u z)) y) _ = covariantDerivAlong e Γ j u y
    rw [covariantDerivAlong_clm_comp κ0 hκ (he.differentiableAt hu hy)]
    rfl
  | succ k ih =>
    intro y hy
    have hev : iteratedCovariantDerivTensor e (Γ.cotangentTensor e) k (covariantDeriv e Γ u) =ᶠ[𝓝 y] fun z => cotangentTensorPowSnoc W k (iteratedCovariantDerivTensor e Γ (k + 1) u z) :=
      Filter.eventually_of_mem (he.isOpen.mem_nhds hy) fun z hz => (ih z hz).symm
    refine PiLp.ext fun I => PiLp.ext fun j => ?_
    rw [cotangentTensorPowSnoc_apply, snoc_eq_cons_snoc_tail, iteratedCovariantDeriv_succ_apply, Fin.cons_zero, Fin.tail_cons,
      iteratedCovariantDeriv_succ_apply, (covariantDerivAlong_congr (e := e) (Γ := (Γ.cotangentTensor e).cotangentTensorPow e k) hev (I 0)).eq_of_nhds,
      covariantDerivAlong_clm_comp (cotangentTensorPowSnoc W k) (fun i w => cotangentTensorPow_apply_cotangentTensorPowSnoc e Γ k y i w) (hd (k + 1) y hy),
      cotangentTensorPowSnoc_apply]

theorem cotangentTensorPowAppend_iteratedCovariantDerivTensor (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) (l k : ℕ) :
    ∀ y ∈ U, cotangentTensorPowAppend W k l (iteratedCovariantDerivTensor e Γ (k + l) u y) = iteratedCovariantDerivTensor e (Γ.cotangentTensorPow e l) k (iteratedCovariantDerivTensor e Γ l u) y := by
  have hd : ∀ n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ n u) y :=
    fun n y hy => he.differentiableAt (contDiffOn_iteratedCovariantDeriv he hΓ hu n) hy
  induction k with
  | zero =>
    intro y hy
    refine PiLp.ext fun I => PiLp.ext fun J => ?_
    rw [cotangentTensorPowAppend_apply, append_of_fin_zero, iteratedCovariantDerivTensor_cast e Γ u y (Nat.zero_add l) J]
    rfl
  | succ k ih =>
    intro y hy
    have hev : iteratedCovariantDerivTensor e (Γ.cotangentTensorPow e l) k (iteratedCovariantDerivTensor e Γ l u) =ᶠ[𝓝 y]
        fun z => cotangentTensorPowAppend W k l (iteratedCovariantDerivTensor e Γ (k + l) u z) :=
      Filter.eventually_of_mem (he.isOpen.mem_nhds hy) fun z hz => (ih z hz).symm
    have h : k + l + 1 = k + 1 + l := by omega
    refine PiLp.ext fun I => PiLp.ext fun J => ?_
    rw [cotangentTensorPowAppend_apply, ← iteratedCovariantDerivTensor_cast e Γ u y h (Fin.append I J), iteratedCovariantDeriv_succ_apply, append_cast_zero,
      tail_append_cast, iteratedCovariantDeriv_succ_apply,
      (covariantDerivAlong_congr (e := e) (Γ := (Γ.cotangentTensorPow e l).cotangentTensorPow e k) hev (I 0)).eq_of_nhds,
      covariantDerivAlong_clm_comp (cotangentTensorPowAppend W k l) (fun i w => cotangentTensorPow_apply_cotangentTensorPowAppend e Γ k l y i w) (hd (k + l) y hy),
      cotangentTensorPowAppend_apply]
end

end TensorPowerRebracketing
end MonopoleEquations
