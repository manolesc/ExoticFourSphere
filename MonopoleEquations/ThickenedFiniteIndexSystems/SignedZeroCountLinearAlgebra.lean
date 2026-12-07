import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCount

theorem eq_zero_of_realCoordinateSpace_zero (x : RealCoordinateSpace 0) : x = 0 := Subsingleton.elim _ _

theorem isInvertible_prod_zero_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (T.prod (0 : E →L[ℝ] RealCoordinateSpace 0)).IsInvertible ↔ T.IsInvertible := by
  let e : F ≃L[ℝ] F × RealCoordinateSpace 0 := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.id ℝ F).prod 0) (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0)) (fun x => rfl)
    (fun p => Prod.ext rfl (eq_zero_of_realCoordinateSpace_zero _).symm)
  have : T.prod (0 : E →L[ℝ] RealCoordinateSpace 0) = (e : F →L[ℝ] F × RealCoordinateSpace 0) ∘L T :=
    ContinuousLinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)
  rw [this, ContinuousLinearMap.isInvertible_equiv_comp]

theorem isInvertible_iff_injective_of_isFiniteRankLimit_sub [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (R' : E →L[ℝ] F × RealCoordinateSpace 0) (hR : R'.IsInvertible)
    (hK : IsFiniteRankLimit (T.prod (0 : E →L[ℝ] RealCoordinateSpace 0) - R')) :
    T.IsInvertible ↔ Function.Injective T := by
  refine ⟨fun h => h.injective, fun h => ?_⟩
  rw [← isInvertible_prod_zero_iff]
  set T' := T.prod (0 : E →L[ℝ] RealCoordinateSpace 0) with hT'
  have hc : IsCompactOperator (T' - R') :=
    ((Fact.out : ApproximableIsClosedIdeal) E (F × RealCoordinateSpace 0) (F × RealCoordinateSpace 0)).2.2.2.2.2.2.2.1 _ hK
  have h1 := ((Fact.out : IndexCalculus) E (F × RealCoordinateSpace 0) R').1 hR
  have h2 := ((Fact.out : IndexStability) E (F × RealCoordinateSpace 0) R' h1.1).2.1 _ hc
  have he : R' + (T' - R') = T' := by abel
  rw [he] at h2
  refine ((Fact.out : IndexCalculus) E (F × RealCoordinateSpace 0) T').2.1 h2.1 (h2.2.trans h1.2) (Or.inl ?_)
  refine (LinearMap.ker_eq_bot (f := (T' : E →ₗ[ℝ] F × RealCoordinateSpace 0))).mpr ?_
  intro x y hxy
  exact h (congrArg Prod.fst hxy)

theorem det_ne_zero_iff_injective {r : ℕ} (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) : A.det ≠ 0 ↔ Function.Injective A := by
  rw [ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.1 h⟩⟩

theorem exists_leftInverse_det_pos_iff {r : ℕ} (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (h : A.det ≠ 0) :
    ∃ B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r, B ∘L A = 1 ∧ B.det ≠ 0 ∧ (0 < B.det ↔ 0 < A.det) := by
  have hinj := (det_ne_zero_iff_injective A).1 h
  let e := LinearEquiv.ofInjectiveEndo (A : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) hinj
  let B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r := LinearMap.toContinuousLinearMap (e.symm : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r)
  have hBA : B ∘L A = 1 := by
    ext1 x
    have : e x = A x := rfl
    show e.symm (A x) = x
    rw [← this, e.symm_apply_apply]
  have hdet : B.det * A.det = 1 := by
    have h3 := LinearMap.det_comp (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) (A : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r)
    have h4 : (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) ∘ₗ (A : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) = 1 := by
      ext1 x; exact DFunLike.congr_fun hBA x
    rw [h4, map_one] at h3
    exact h3.symm
  refine ⟨B, hBA, left_ne_zero_of_mul_eq_one hdet, ?_⟩
  have hp : 0 < B.det * A.det := by rw [hdet]; exact one_pos
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h' => absurd h' (not_lt.2 h1.le), fun h' => absurd h' (not_lt.2 h2.le)⟩

theorem relativeSign_eq_one_or_neg_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := by
  unfold relativeSign compactPerturbationSign; split_ifs <;> simp

theorem sign_eq_of_one_eq_mul_sign {d e : ℝ} {ρ : ℤ} (hd : d ≠ 0) (he : 0 < e ↔ 0 < d) (hρ : ρ = 1 ∨ ρ = -1)
    (h : 1 = ρ * (if 0 < e then 1 else -1)) : (SignType.sign d : ℤ) = ρ := by
  rcases lt_or_gt_of_ne hd with h' | h'
  · have : ¬ 0 < e := fun h'' => absurd (he.1 h'') (not_lt.2 h'.le)
    rw [if_neg this] at h
    rw [sign_neg h']
    rcases hρ with rfl | rfl <;> simp_all
  · rw [if_pos (he.2 h')] at h
    rw [sign_pos h']
    rcases hρ with rfl | rfl <;> simp_all

theorem injective_frameCoordinates_comp_iff_injective_prod {X Λ Y H L L' V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup L'] [NormedSpace ℝ L'] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V →L[ℝ] X × Λ) (d : L →L[ℝ] X) (DF : X →L[ℝ] Y) (δ : X →L[ℝ] L') (ev : Λ →L[ℝ] Y)
    (P : Λ →L[ℝ] H) (co : Λ →L[ℝ] V) (φ : V →L[ℝ] Λ) (M : X × Λ →L[ℝ] Y × H)
    (hM : ∀ w η, M (w, η) = (DF w - ev η, P η))
    (hinj : Function.Injective (u.coprod (d.prod (0 : L →L[ℝ] Λ))))
    (hrange : ∀ p, M p = 0 ↔ ∃ q, u.coprod (d.prod (0 : L →L[ℝ] Λ)) q = p)
    (hlap : (δ ∘L d).IsInvertible) (hDFd : DF ∘L d = 0)
    (hφ : ∀ ξ, P ξ = 0 → φ (co ξ) = ξ) :
    Function.Injective (co ∘L (ContinuousLinearMap.snd ℝ X Λ ∘L u)) ↔
      Function.Injective (DF.prod δ) := by
  have hDFd' : ∀ l, DF (d l) = 0 := fun l => by
    have := DFunLike.congr_fun hDFd l
    simpa using this
  obtain ⟨e, he⟩ := hlap
  have he' : ∀ l, δ (d l) = e l := fun l => (DFunLike.congr_fun he l).symm
  constructor
  · intro hA
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : DF w = 0 := congrArg Prod.fst hw
    have h2 : δ w = 0 := congrArg Prod.snd hw
    obtain ⟨⟨a, l⟩, hq⟩ := (hrange (w, 0)).1 (by rw [hM]; simp [h1])
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply] at hq
    have ha : a = 0 := by
      apply (injective_iff_map_eq_zero _).1 hA
      have h5 := congrArg Prod.snd hq
      simp only [Prod.snd_add, add_zero] at h5
      simp [h5]
    subst ha
    simp only [map_zero, zero_add, Prod.mk.injEq, and_true] at hq
    have hl : l = 0 := by
      apply e.injective
      rw [← he', hq, h2, map_zero]
    rw [← hq, hl, map_zero]
  · intro hT
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hMa : M (u a) = 0 := (hrange (u a)).2 ⟨(a, 0), by simp⟩
    have hco : co (u a).2 = 0 := by simpa using ha
    rw [← Prod.mk.eta (p := u a), hM] at hMa
    have hP : P (u a).2 = 0 := congrArg Prod.snd hMa
    have hη : (u a).2 = 0 := by rw [← hφ _ hP, hco, map_zero]
    have hDF : DF (u a).1 = 0 := by
      have h6 := congrArg Prod.fst hMa
      simpa [hη] using h6
    set l := e.symm (δ (u a).1)
    have hw' : (u a).1 - d l = 0 := by
      apply (injective_iff_map_eq_zero _).1 hT
      ext
      · simp [hDF, hDFd']
      · simp [he', l]
    have hq : u.coprod (d.prod (0 : L →L[ℝ] Λ)) (a, -l) = 0 := by
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply, map_neg,
        ContinuousLinearMap.zero_apply]
      ext
      · simp [sub_eq_zero.1 hw']
      · simp [hη]
    have := hinj (hq.trans (map_zero _).symm)
    exact congrArg Prod.fst this

end SignedZeroCount
end MonopoleEquations
