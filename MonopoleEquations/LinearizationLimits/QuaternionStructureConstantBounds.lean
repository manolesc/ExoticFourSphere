import MonopoleEquations.LinearizationLimits.CurvatureComponentBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace CurvatureIdentityBounds

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_imQuaternionTensorAction_le (P : QuaternionicRepresentation r s V) (η : Fin 3 → InfinitesimalGaugeAlgebra r s) (v : V) (F : ℝ) (hη : ∀ a, ‖η a‖ ≤ F) :
    ‖P.imQuaternionTensorAction η v‖ ≤ (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ * F * ‖v‖ := by
  unfold QuaternionicRepresentation.imQuaternionTensorAction
  rw [ContinuousLinearMap.sum_apply, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [ContinuousLinearMap.mul_apply]
  calc ‖P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (η a) v)‖ ≤ ‖P.quaternionMul (imaginaryUnits a)‖ * ‖P.infinitesimalAction (η a) v‖ := (P.quaternionMul (imaginaryUnits a)).le_opNorm _
    _ ≤ ‖P.quaternionMul (imaginaryUnits a)‖ * (‖P.infinitesimalAction‖ * ‖η a‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (P.infinitesimalAction.le_opNorm₂ _ _) (norm_nonneg _)
    _ ≤ ‖P.quaternionMul (imaginaryUnits a)‖ * (‖P.infinitesimalAction‖ * F * ‖v‖) := by
        gcongr
        exact hη a
    _ = _ := by ring

theorem norm_bracket_le (ξ η : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.bracket ξ η‖ ≤ ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ * ‖ξ‖ * ‖η‖ :=
  InfinitesimalGaugeAlgebra.bracket.le_opNorm₂ _ _

def imaginaryStructureConstantSum : ℝ := ∑ f : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, |imCoords (imaginaryUnits a * imaginaryUnits c) f|

theorem abs_imCoords_imaginaryUnits_mul_le (a c f : Fin 3) : |imCoords (imaginaryUnits a * imaginaryUnits c) f| ≤ imaginaryStructureConstantSum := by
  unfold imaginaryStructureConstantSum
  have h1 : |imCoords (imaginaryUnits a * imaginaryUnits c) f| ≤ ∑ c' : Fin 3, |imCoords (imaginaryUnits a * imaginaryUnits c') f| :=
    Finset.single_le_sum (f := fun c' => |imCoords (imaginaryUnits a * imaginaryUnits c') f|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  have h2 : (∑ c' : Fin 3, |imCoords (imaginaryUnits a * imaginaryUnits c') f|) ≤ ∑ a' : Fin 3, ∑ c' : Fin 3, |imCoords (imaginaryUnits a' * imaginaryUnits c') f| :=
    Finset.single_le_sum (f := fun a' => ∑ c' : Fin 3, |imCoords (imaginaryUnits a' * imaginaryUnits c') f|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h3 : (∑ a' : Fin 3, ∑ c' : Fin 3, |imCoords (imaginaryUnits a' * imaginaryUnits c') f|) ≤
      ∑ f' : Fin 3, ∑ a' : Fin 3, ∑ c' : Fin 3, |imCoords (imaginaryUnits a' * imaginaryUnits c') f'| :=
    Finset.single_le_sum (f := fun f' => ∑ a' : Fin 3, ∑ c' : Fin 3, |imCoords (imaginaryUnits a' * imaginaryUnits c') f'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ f)
  linarith

theorem imaginaryStructureConstantSum_nonneg : 0 ≤ imaginaryStructureConstantSum :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_sum_fin_three_le {E' : Type} [NormedAddCommGroup E'] (g : Fin 3 → E') (b : ℝ) (h : ∀ c, ‖g c‖ ≤ b) :
    ‖∑ c, g c‖ ≤ 3 * b := by
  refine (norm_sum_le_of_le _ fun c _ => h c).trans (le_of_eq ?_)
  simp [Finset.sum_const]

theorem norm_le_of_secondOrderIdentity_components (P : QuaternionicRepresentation r s V) (E u : DeformationDomainFiber r s V) (t : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (sc N : ℝ) (rp : Fin 3 → Fin 3 → ℝ)
    (hN : 0 ≤ N) (hsc : |sc| ≤ 16 * N) (hrp : ∀ c f, |rp c f| ≤ ‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace)‖ * N)
    (h1 : E.fst = (sc / 4) • u.fst + P.imQuaternionTensorAction (fun a => t a) u.fst)
    (h2 : E.snd.fst = -∑ a, InfinitesimalGaugeAlgebra.bracket (t a) (u.snd.snd a))
    (h3 : ∀ f, E.snd.snd f = ∑ c, rp c f • u.snd.snd c + (sc / 2) • u.snd.snd f +
      InfinitesimalGaugeAlgebra.bracket (t f) u.snd.fst + ∑ a, ∑ c, imCoords (imaginaryUnits a * imaginaryUnits c) f • InfinitesimalGaugeAlgebra.bracket (t a) (u.snd.snd c)) :
    ‖E‖ ≤ (1 + 28 + 9 * (‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace)‖) + (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ +
      6 * ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ +
      27 * imaginaryStructureConstantSum * ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖) * (‖t‖ + N) * ‖u‖ := by
  set Bk := ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ with hBk
  set Kr := ‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace)‖ with hKr
  set Q0 := ∑ a, ‖P.quaternionMul (imaginaryUnits a)‖ with hQ0
  set R := ‖P.infinitesimalAction‖ with hR
  set n := ‖u‖ with hn
  set T := ‖t‖ with hT
  have hBk0 : 0 ≤ Bk := norm_nonneg _
  have hKr0 : 0 ≤ Kr := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQ00 : 0 ≤ Q0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR0 : 0 ≤ R := norm_nonneg _
  have hn0 : 0 ≤ n := norm_nonneg _
  have hT0 : 0 ≤ T := norm_nonneg _
  have hkc := imaginaryStructureConstantSum_nonneg
  have nφ : ‖u.fst‖ ≤ n := WithLp.norm_fst_le (x := u)
  have nξ : ‖u.snd.fst‖ ≤ n := (WithLp.norm_fst_le (x := _)).trans (WithLp.norm_snd_le (x := u))
  have nw : ∀ c, ‖u.snd.snd c‖ ≤ n := fun c => by
    have h1 := PiLp.norm_apply_le u.snd.snd c
    have h2 := WithLp.norm_snd_le (x := u.snd)
    have h3 := WithLp.norm_snd_le (x := u)
    linarith
  have nt : ∀ a, ‖t a‖ ≤ T := fun a => PiLp.norm_apply_le _ a
  have brb : ∀ a (v : InfinitesimalGaugeAlgebra r s), ‖v‖ ≤ n → ‖InfinitesimalGaugeAlgebra.bracket (t a) v‖ ≤ Bk * T * n := fun a v hv =>
    (norm_bracket_le _ _).trans (by gcongr; exact nt a)
  have a1 : ‖E.fst‖ ≤ 4 * (N * n) + Q0 * R * (T * n) := by
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(sc / 4) • u.fst‖ ≤ 4 * (N * n) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div]
      have : |(4 : ℝ)| = 4 := by norm_num
      rw [this]
      have := mul_le_mul (a := |sc| / 4) (b := 4 * N) (c := ‖u.fst‖) (d := n) (by linarith) nφ
        (norm_nonneg _) (by linarith)
      linarith
    have e2 := norm_imQuaternionTensorAction_le P (fun a => t a) u.fst T nt
    have e3 : Q0 * R * T * ‖u.fst‖ ≤ Q0 * R * T * n := by gcongr
    linarith
  have a2 : ‖E.snd.fst‖ ≤ 3 * (Bk * T * n) := by
    rw [h2, norm_neg]
    exact norm_sum_fin_three_le _ _ fun a => brb a _ (nw a)
  have a3f : ∀ f, ‖E.snd.snd f‖ ≤ 3 * (Kr * N * n) + 8 * (N * n) + Bk * T * n + 3 * (3 * (imaginaryStructureConstantSum * (Bk * T * n))) := by
    intro f
    rw [h3 f]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (brb f _ nξ))) ?_)
    · refine norm_sum_fin_three_le _ _ fun c => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hrp c f) (nw c) (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs, abs_div]
      have : |(2 : ℝ)| = 2 := by norm_num
      rw [this]
      have := mul_le_mul (a := |sc| / 2) (b := 8 * N) (c := ‖u.snd.snd f‖) (d := n) (by linarith) (nw f)
        (norm_nonneg _) (by linarith)
      linarith
    · refine norm_sum_fin_three_le _ _ fun a => norm_sum_fin_three_le _ _ fun c => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_imCoords_imaginaryUnits_mul_le a c f) (brb a _ (nw c)) (norm_nonneg _) hkc
  have a3 : ‖E.snd.snd‖ ≤ 3 * (3 * (Kr * N * n) + 8 * (N * n) + Bk * T * n + 3 * (3 * (imaginaryStructureConstantSum * (Bk * T * n)))) :=
    (CurvatureIdentityBounds.norm_piLp_two_le_sum _).trans ((Finset.sum_le_sum fun f _ => a3f f).trans (le_of_eq (by simp; ring)))
  have hE : ‖E‖ ≤ ‖E.fst‖ + (‖E.snd.fst‖ + ‖E.snd.snd‖) :=
    (norm_orthogonalSum_le E).trans (by have := norm_orthogonalSum_le E.snd; linarith)
  have p1 : 0 ≤ Kr * (T * n) := by positivity
  have p2 : 0 ≤ Q0 * R * (N * n) := by positivity
  have p3 : 0 ≤ Bk * (N * n) := by positivity
  have p4 : 0 ≤ imaginaryStructureConstantSum * Bk * (N * n) := by positivity
  have p5 : 0 ≤ T * n := by positivity
  have p6 : 0 ≤ N * n := by positivity
  nlinarith

def imaginaryUnitNormSum : ℝ := ∑ a : Fin 3, ‖imaginaryUnits a‖

theorem norm_imaginaryUnits_le (a : Fin 3) : ‖imaginaryUnits a‖ ≤ imaginaryUnitNormSum :=
  Finset.single_le_sum (f := fun a => ‖imaginaryUnits a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

theorem imaginaryUnitNormSum_nonneg : 0 ≤ imaginaryUnitNormSum := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem opNorm_le_of_curvatureAction_components (P : QuaternionicRepresentation r s V) (K : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) (F0 : InfinitesimalGaugeAlgebra r s) (ρ : ℍ) (Fn N : ℝ)
    (hN : 0 ≤ N) (hF : ‖F0‖ ≤ Fn) (hρ : ‖ρ‖ ≤ quaternionBasisProductBound * N)
    (h1 : ∀ v, (K v).fst = (P.quaternionMul ρ + P.infinitesimalAction F0) v.fst)
    (h2 : ∀ v, (K v).snd.fst = InfinitesimalGaugeAlgebra.bracket F0 v.snd.fst)
    (h3 : ∀ v a, (K v).snd.snd a = InfinitesimalGaugeAlgebra.bracket F0 (v.snd.snd a) +
      ∑ b, imCoords (ρ * imaginaryUnits b - imaginaryUnits b * ρ) a • v.snd.snd b) :
    ‖K‖ ≤ (1 + ‖P.quaternionMul‖ * quaternionBasisProductBound + 18 * imaginaryUnitNormSum ^ 2 * quaternionBasisProductBound + ‖P.infinitesimalAction‖ +
      4 * ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖) * (Fn + N) := by
  set Bk := ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ with hBk
  have hBk0 : 0 ≤ Bk := norm_nonneg _
  have hkq := quaternionBasisProductBound_nonneg
  have hkI := imaginaryUnitNormSum_nonneg
  have hFn : 0 ≤ Fn := (norm_nonneg _).trans hF
  have hQ := norm_nonneg P.quaternionMul
  have hR := norm_nonneg P.infinitesimalAction
  refine ContinuousLinearMap.opNorm_le_bound K (by positivity) fun v => ?_
  set n := ‖v‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have nφ : ‖v.fst‖ ≤ n := WithLp.norm_fst_le (x := v)
  have nξ : ‖v.snd.fst‖ ≤ n := (WithLp.norm_fst_le (x := _)).trans (WithLp.norm_snd_le (x := v))
  have nw : ∀ c, ‖v.snd.snd c‖ ≤ n := fun c => by
    have h1 := PiLp.norm_apply_le v.snd.snd c
    have h2 := WithLp.norm_snd_le (x := v.snd)
    have h3 := WithLp.norm_snd_le (x := v)
    linarith
  have brb : ∀ w : InfinitesimalGaugeAlgebra r s, ‖w‖ ≤ n → ‖InfinitesimalGaugeAlgebra.bracket F0 w‖ ≤ Bk * Fn * n := fun w hw =>
    (norm_bracket_le _ _).trans (by gcongr)
  have hqρ : ‖P.quaternionMul ρ‖ ≤ ‖P.quaternionMul‖ * (quaternionBasisProductBound * N) := (P.quaternionMul.le_opNorm ρ).trans (by gcongr)
  have a1 : ‖(K v).fst‖ ≤ ‖P.quaternionMul‖ * quaternionBasisProductBound * (N * n) + ‖P.infinitesimalAction‖ * (Fn * n) := by
    rw [h1, ContinuousLinearMap.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖P.quaternionMul ρ v.fst‖ ≤ ‖P.quaternionMul ρ‖ * ‖v.fst‖ := (P.quaternionMul ρ).le_opNorm _
        _ ≤ (‖P.quaternionMul‖ * (quaternionBasisProductBound * N)) * n := by gcongr
        _ = _ := by ring
    · calc ‖P.infinitesimalAction F0 v.fst‖ ≤ ‖P.infinitesimalAction‖ * ‖F0‖ * ‖v.fst‖ := P.infinitesimalAction.le_opNorm₂ _ _
        _ ≤ ‖P.infinitesimalAction‖ * Fn * n := by gcongr
        _ = _ := by ring
  have a2 : ‖(K v).snd.fst‖ ≤ Bk * Fn * n := by rw [h2]; exact brb _ nξ
  have hcm : ∀ a b, |imCoords (ρ * imaginaryUnits b - imaginaryUnits b * ρ) a| ≤ imaginaryUnitNormSum * (2 * (imaginaryUnitNormSum * (quaternionBasisProductBound * N))) := fun a b => by
    refine (abs_imCoords_le _ _).trans (mul_le_mul (norm_imaginaryUnits_le a) ?_ (norm_nonneg _) hkI)
    calc ‖ρ * imaginaryUnits b - imaginaryUnits b * ρ‖ ≤ ‖ρ * imaginaryUnits b‖ + ‖imaginaryUnits b * ρ‖ := norm_sub_le _ _
      _ = 2 * (‖ρ‖ * ‖imaginaryUnits b‖) := by rw [norm_mul, norm_mul]; ring
      _ ≤ 2 * ((quaternionBasisProductBound * N) * imaginaryUnitNormSum) := by gcongr; exact norm_imaginaryUnits_le b
      _ = _ := by ring
  have a3f : ∀ a, ‖(K v).snd.snd a‖ ≤ Bk * Fn * n + 3 * (imaginaryUnitNormSum * (2 * (imaginaryUnitNormSum * (quaternionBasisProductBound * N))) * n) := by
    intro a
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add (brb _ (nw a)) (norm_sum_fin_three_le _ _ fun b => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hcm a b) (nw b) (norm_nonneg _) (by positivity)
  have a3 : ‖(K v).snd.snd‖ ≤ 3 * (Bk * Fn * n + 3 * (imaginaryUnitNormSum * (2 * (imaginaryUnitNormSum * (quaternionBasisProductBound * N))) * n)) :=
    (CurvatureIdentityBounds.norm_piLp_two_le_sum _).trans ((Finset.sum_le_sum fun f _ => a3f f).trans (le_of_eq (by simp; ring)))
  have hE : ‖K v‖ ≤ ‖(K v).fst‖ + (‖(K v).snd.fst‖ + ‖(K v).snd.snd‖) :=
    (norm_orthogonalSum_le _).trans (by have := norm_orthogonalSum_le (K v).snd; linarith)
  have p1 : 0 ≤ ‖P.quaternionMul‖ * quaternionBasisProductBound * (Fn * n) := by positivity
  have p2 : 0 ≤ imaginaryUnitNormSum ^ 2 * quaternionBasisProductBound * (Fn * n) := by positivity
  have p3 : 0 ≤ ‖P.infinitesimalAction‖ * (N * n) := by positivity
  have p4 : 0 ≤ Bk * (N * n) := by positivity
  have p5 : 0 ≤ Fn * n := by positivity
  have p6 : 0 ≤ N * n := by positivity
  nlinarith

end CurvatureIdentityBounds
end MonopoleEquations
