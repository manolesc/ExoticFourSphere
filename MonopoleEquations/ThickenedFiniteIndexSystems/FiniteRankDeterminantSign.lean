import MonopoleEquations.ThickenedFiniteIndexSystems.JoinedToOneInGeneralLinear
import MonopoleEquations.ThickenedFiniteIndexSystems.DeterminantOnRangeSubOne
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace FiniteRankDeterminantSign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem mem_invertibleCompactPerturbations_of_det_restrict_ne_zero {S : E →L[ℝ] E} (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hV : ∀ x, S x - x ∈ V)
    (hd : LinearMap.det ((S : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem hV)) ≠ 0) : S ∈ invertibleCompactPerturbations E := by
  refine ⟨?_, subset_closure (isFiniteRank_sub_one_of_apply_sub_self_mem V hV)⟩
  have hk : LinearMap.ker ((S : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem hV)) = ⊥ := by
    by_contra h
    exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  have hinj := LinearMap.ker_eq_bot.1 hk
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  refine ⟨ContinuousLinearEquiv.ofBijective S ?_ ?_, rfl⟩
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : S x = 0 := hx
    have hxV : x ∈ V := by simpa [hx'] using hV x
    have := LinearMap.ker_eq_bot'.1 hk ⟨x, hxV⟩ (Subtype.ext hx')
    exact congrArg Subtype.val this
  · rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨v, hv⟩ := hsurj ⟨S y - y, hV y⟩
    have hv' : S v = S y - y := congrArg Subtype.val hv
    exact ⟨y - v, by simp [hv']⟩

theorem joinedIn_invertibleCompactPerturbations_of_det_restrict_pos (T : E →L[ℝ] E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (h : ∀ x ∈ V, (T : E →ₗ[ℝ] E) x ∈ V) (hV : ∀ x, T x - x ∈ V)
    (hd : 0 < LinearMap.det ((T : E →ₗ[ℝ] E).restrict h)) : JoinedIn (invertibleCompactPerturbations E) 1 T := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  let b := Module.finBasis ℝ V
  let L : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ →ₗ[ℝ] (V →L[ℝ] V) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := V)).toLinearMap ∘ₗ
      (Matrix.toLin b b).toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  let Φ : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ → (E →L[ℝ] E) :=
    fun A => 1 + V.subtypeL ∘L (L A - 1) ∘L P
  have hΦ : Continuous Φ := by fun_prop
  have hΦa : ∀ A x, Φ A x = x + ((Matrix.toLin b b A (P x) : E) - P x) := fun A x => rfl
  have hΦV : ∀ A x, Φ A x - x ∈ V := fun A x => by
    rw [hΦa, add_sub_cancel_left]
    exact V.sub_mem (Submodule.coe_mem _) (Submodule.coe_mem _)
  have hΦG : ∀ A, A.det ≠ 0 → Φ A ∈ invertibleCompactPerturbations E := fun A hA => by
    refine mem_invertibleCompactPerturbations_of_det_restrict_ne_zero V (hΦV A) ?_
    have : (Φ A : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem (hΦV A)) = Matrix.toLin b b A := by
      ext x
      change Φ A x = _
      rw [hΦa, hP]; simp
    rwa [this, LinearMap.det_toLin]
  set M := LinearMap.toMatrix b b ((T : E →ₗ[ℝ] E).restrict h) with hM
  have h1 : JoinedIn (invertibleCompactPerturbations E) (Φ 1) (Φ M) :=
    (JoinedIn.map (joinedToOneInGL_of_det_pos M (by rwa [hM, LinearMap.det_toMatrix])) hΦ).mono
      (by rintro _ ⟨A, hA, rfl⟩; exact hΦG A hA)
  have e1 : Φ 1 = 1 := by ext x; rw [hΦa]; simp
  have eM : ∀ x, Φ M x = x + (T (P x) - P x) := fun x => by
    rw [hΦa, hM, Matrix.toLin_toMatrix]; rfl
  rw [e1] at h1
  refine h1.trans (JoinedIn.ofLine (f := fun t : ℝ => Φ M + t • (T - Φ M)) (by fun_prop)
    (by simp) (by simp) ?_)
  rintro _ ⟨t, -, rfl⟩
  have vt : ∀ x, (Φ M + t • (T - Φ M)) x - x ∈ V := fun x => by
    have := V.add_mem (hΦV M x) (V.smul_mem t (V.sub_mem (hV x) (hΦV M x)))
    convert this using 1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply]
    module
  refine mem_invertibleCompactPerturbations_of_det_restrict_ne_zero V vt ?_
  have : ((Φ M + t • (T - Φ M) : E →L[ℝ] E) : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem vt) =
      (T : E →ₗ[ℝ] E).restrict h := by
    ext x
    change Φ M x + t • (T x - Φ M x) = T x
    rw [eM, hP]; simp
  rw [this]
  exact hd.ne'

end FiniteRankDeterminantSign
open FiniteRankDeterminantSign

theorem signFiniteRankEqDetSign_holds : SignFiniteRankEqDetSign := by
  intro E _ _ _ T V _ h _ hV
  have : compactPerturbationSign T = 1 ↔ JoinedIn (invertibleCompactPerturbations E) 1 T := by
    unfold compactPerturbationSign
    split_ifs with hj <;> simp [hj]
  rw [this]
  refine ⟨fun hj => ?_, joinedIn_invertibleCompactPerturbations_of_det_restrict_pos T V h hV⟩
  rw [← detOnRangeSubOne_eq_det_restrict T V hV h]
  exact detOnRangeSubOne_pos_of_joinedIn hj (isFiniteRank_sub_one_of_apply_sub_self_mem V hV)

instance instFactSignFiniteRankEqDetSign : Fact SignFiniteRankEqDetSign := ⟨signFiniteRankEqDetSign_holds⟩

end MonopoleEquations
