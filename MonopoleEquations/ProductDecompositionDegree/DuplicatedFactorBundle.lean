import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.ConnectionsAndCurvature.BundleRestrictionConstruction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DuplicatedFactorExtension

def duplicateLastFactor : Fin 3 → Fin 2 := ![0, 1, 1]

def extendTransition (k : SpinGaugeMonoid 2 2) : SpinGaugeMonoid 2 3 := (k.1, k.2.1, (k.2.2.1, k.2.2.2 ∘ duplicateLastFactor))

theorem extendTransition_mul (k l : SpinGaugeMonoid 2 2) : extendTransition (k * l) = extendTransition k * extendTransition l := rfl
theorem extendTransition_star (k : SpinGaugeMonoid 2 2) : extendTransition (star k) = star (extendTransition k) := rfl
theorem extendTransition_one : extendTransition 1 = 1 := rfl

theorem extendTransition_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : extendTransition k ∈ unitary (SpinGaugeMonoid 2 3) := by
  rw [Unitary.mem_iff] at hk ⊢
  rw [← extendTransition_star, ← extendTransition_mul, ← extendTransition_mul, hk.1, hk.2, extendTransition_one]
  exact ⟨rfl, rfl⟩

theorem contDiff_extendTransition : ContDiff ℝ ∞ extendTransition := by
  refine contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk ?_))
  refine contDiff_pi.2 fun i => ?_
  exact (contDiff_apply ℝ ℂ (duplicateLastFactor i)).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

theorem restrict_zero_one_extendTransition (k : SpinGaugeMonoid 2 2) : SpinGaugeMonoid.restrict ![0, 1] (extendTransition k) = k := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext i; fin_cases i <;> rfl

theorem restrict_zero_two_extendTransition (k : SpinGaugeMonoid 2 2) : SpinGaugeMonoid.restrict ![0, 2] (extendTransition k) = k := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext i; fin_cases i <;> rfl

theorem extendTransition_diagonalGaugeElement_neg_one : extendTransition (diagonalGaugeElement (-1) (-1)) = ((-1 : ℍ), (-1 : ℍ), (![-1, -1], (1 : Fin 3 → ℂ))) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext i; rfl

end DuplicatedFactorExtension
end MonopoleEquations

namespace MonopoleEquations
namespace DuplicatedFactorExtension
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem exists_sign_eventually_cocycle_eq_mul {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (hs : B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) (a b c : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) : ∃ z ∈ ({1, diagonalGaugeElement (-1) (-1)} : Set (SpinGaugeMonoid 2 2)),
      ∀ᶠ y in 𝓝 x, B₁.liftedTransition a b y * B₁.liftedTransition b c (𝒜.transition a b y) = z * B₁.liftedTransition a c y := by
  obtain ⟨z, hz, h⟩ := hs a b c x hx
  obtain ⟨z', -, h'⟩ := B₁.exists_isIneffectiveCentral_mul_eq a b c x hx
  have hx' := h'.self_of_nhds
  have : z' = z := BundleRestriction.mul_right_cancel_of_mem_unitary (B₁.liftedTransition_mem_unitary a c x hx.2) (hx'.symm.trans h)
  exact ⟨z, hz, this ▸ h'⟩

def extendedBundle (P : QuaternionicRepresentation 2 3 V) (hV : P.IsQuaternionicUnitary) (hT : leftRightMulCLM 1 1 = 1)
    (hK : P.IsIneffectiveCentral ((-1 : ℍ), (-1 : ℍ), (![-1, -1], (1 : Fin 3 → ℂ))))
    (B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (hs : B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) : LiftedPrincipalBundle P 𝒜 where
  liftedTransition a b x := extendTransition (B₁.liftedTransition a b x)
  contDiffOn_liftedTransition a b := contDiff_extendTransition.comp_contDiffOn (B₁.contDiffOn_liftedTransition a b)
  liftedTransition_mem_unitary a b x hx := extendTransition_mem_unitary (B₁.liftedTransition_mem_unitary a b x hx)
  exists_isIneffectiveCentral_mul_eq a b c x hx := by
    obtain ⟨z, hz, h⟩ := exists_sign_eventually_cocycle_eq_mul hs a b c x hx
    refine ⟨extendTransition z, ?_, h.mono fun y hy => by rw [← extendTransition_mul, ← extendTransition_mul, hy]⟩
    rcases hz with rfl | rfl
    · rw [extendTransition_one]; exact BundleRestriction.isIneffectiveCentral_one hV hT
    · rw [extendTransition_diagonalGaugeElement_neg_one]; exact hK

end DuplicatedFactorExtension

theorem exists_bifundamentalTwoDoubletBundle [Fact JointRepresentationAlgebraThreeBlock] [Fact LeftRightMulIsDoubleCover] : ExistsBifundamentalTwoDoubletBundle := by
  intro X _ _ _ _ _ _ _ 𝒜 _ B₁ B₂ M₁ M₂ c₁ c₂ hS
  obtain ⟨ι₁, ρ₁, ι₂, ρ₂, ι', ρ', hJ, hP, -, -, -, -, -, -, -, -, hK, hKQ⟩ := (Fact.out : JointRepresentationAlgebraThreeBlock)
  have hT : leftRightMulCLM 1 1 = 1 := (Fact.out : LeftRightMulIsDoubleCover).2.1
  refine ⟨DuplicatedFactorExtension.extendedBundle bifundamentalTwoDoubletRep hJ.isQuaternionicUnitary.1 hT hK B₁ hS.cocycleDefect_mem_signs, DuplicatedFactorExtension.extendedBundle jointSecondDoubletRep hP.isQuaternionicUnitary.2.2 hT hKQ B₁ hS.cocycleDefect_mem_signs,
    fun a b x => (DuplicatedFactorExtension.restrict_zero_one_extendTransition _).symm, fun a b x => ?_, rfl, fun a b x hx => ?_, fun a b x hx => ?_,
    fun a b x hx => ?_, fun a b x hx => ?_, fun a b x hx => ?_, fun a b x hx => ?_,
    fun M => ⟨⟨M.frame, M.frame_isSmoothOn, M.isTransition⟩, rfl⟩⟩
  · rw [hS.liftedTransition_eq]; exact (DuplicatedFactorExtension.restrict_zero_two_extendTransition _).symm
  all_goals
    have h := hS.bundle_isDiagonal a b x hx
    show _ = _
    try simp only [DuplicatedFactorExtension.extendedBundle, DuplicatedFactorExtension.extendTransition]
    rw [h]
    try rfl

instance instFactExistsBifundamentalTwoDoubletBundle [Fact JointRepresentationAlgebraThreeBlock] [Fact LeftRightMulIsDoubleCover] : Fact ExistsBifundamentalTwoDoubletBundle := ⟨exists_bifundamentalTwoDoubletBundle⟩

end MonopoleEquations
