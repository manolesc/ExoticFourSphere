import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SeedOrbitConjugation
open PlanarFieldEquations DeckPeriodicTubeSolutions

def prodStarSnd (g : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 := (g.1, star g.2)

def prodStarSndEquiv : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2 :=
  (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℍ)).prodCongr (starL' ℝ : (Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → ℂ))

theorem prodStarSndEquiv_apply (g : GaugeAmbientAlgebra 2 2) : prodStarSndEquiv g = prodStarSnd g := rfl

theorem involution_mul (g h : GaugeAmbientAlgebra 2 2) : prodStarSnd (g * h) = prodStarSnd g * prodStarSnd h := by
  refine Prod.ext rfl (funext fun c => ?_)
  simp [prodStarSnd, star_mul']

theorem involution_star (g : GaugeAmbientAlgebra 2 2) : prodStarSnd (star g) = star (prodStarSnd g) := rfl
theorem involution_one : prodStarSnd 1 = 1 := Prod.ext rfl (star_one _)

theorem involution_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : prodStarSnd g ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · rw [← involution_star, ← involution_mul, hg.1, involution_one]
  · rw [← involution_star, ← involution_mul, hg.2, involution_one]

theorem involution_eq_self_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ DeckPeriodicTubeSolutions.ineffectiveKernel) : prodStarSnd γ = γ := by
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel γ h.1).1 h.2
  refine Prod.ext rfl (funext fun c => ?_)
  fin_cases c <;> simp [prodStarSnd, centralElement]

theorem negLastTwoCoords_baseType : negLastTwoCoords baseType = baseType := by
  funext i; fin_cases i <;> simp [negLastTwoCoords, baseType]

theorem involution_torusExp (y : Fin 4 → ℝ) (θ : ℝ) : prodStarSnd (torusExp y θ) = torusExp (negLastTwoCoords y) θ := by
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp [prodStarSnd, torusExp, negLastTwoCoords]
  · fin_cases c
    · simp only [prodStarSnd, torusExp, negLastTwoCoords, Pi.star_apply]
      simp [← Complex.exp_conj]
    · simp only [prodStarSnd, torusExp, negLastTwoCoords, Pi.star_apply]
      simp [← Complex.exp_conj]

theorem involution_imaginaryUnitGauge : prodStarSnd imaginaryUnitGauge = imaginaryUnitGauge := Prod.ext rfl (star_one _)

theorem involution_typeIsotropy (y : Fin 4 → ℝ) : prodStarSnd (typeIsotropy y) = typeIsotropy (negLastTwoCoords y) := by
  simp only [typeIsotropy, involution_mul, involution_star, involution_torusExp, involution_imaginaryUnitGauge]

theorem involution_screwMotionLift : prodStarSnd DeckPeriodicTubeSolutions.screwMotionLift = DeckPeriodicTubeSolutions.screwMotionLift := by rw [DeckPeriodicTubeSolutions.screwMotionLift, involution_typeIsotropy, negLastTwoCoords_baseType]

theorem prodStarSnd_diagonal_one (p : ℍ) : prodStarSnd ((![p, p], 1) : GaugeAmbientAlgebra 2 2) = (![p, p], 1) := Prod.ext rfl (star_one _)

def infinitesimalInvolution : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 := InfinitesimalGaugeAlgebra.couplingScale (Sum.elim (fun _ => (1 : ℝ)) fun _ => -1)

theorem infinitesimalInvolution_inl (ξ : InfinitesimalGaugeAlgebra 2 2) (a : Fin 2) (k : Fin 3) : infinitesimalInvolution ξ (.inl (a, k)) = ξ (.inl (a, k)) := by
  simp [infinitesimalInvolution, InfinitesimalGaugeAlgebra.couplingScale_apply, GaugeAlgebraBasisIndex.factor, Sum.map]

theorem infinitesimalInvolution_inr (ξ : InfinitesimalGaugeAlgebra 2 2) (b : Fin 2) : infinitesimalInvolution ξ (.inr b) = -ξ (.inr b) := by
  simp [infinitesimalInvolution, InfinitesimalGaugeAlgebra.couplingScale_apply, GaugeAlgebraBasisIndex.factor, Sum.map]

theorem toGaugeAlgebra_infinitesimalInvolution (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (infinitesimalInvolution ξ) = prodStarSnd (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp only [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst, infinitesimalInvolution_inl]; rfl
  · simp only [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd, prodStarSnd, Pi.star_apply, infinitesimalInvolution_inr]
    apply Complex.ext <;> simp [infinitesimalInvolution_inr]

theorem infinitesimalInvolution_ofGaugeAlgebra (g : GaugeAmbientAlgebra 2 2) : infinitesimalInvolution (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (prodStarSnd g) := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [infinitesimalInvolution_inl, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl]; rfl
  · rw [infinitesimalInvolution_inr, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]; simp [prodStarSnd]

theorem infinitesimalInvolution_adjointAction (g : GaugeAmbientAlgebra 2 2) (ξ : InfinitesimalGaugeAlgebra 2 2) : infinitesimalInvolution (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (prodStarSnd g) (infinitesimalInvolution ξ) := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, GaugeAlgebraBracketFormulas.adjointAction_def, infinitesimalInvolution_ofGaugeAlgebra, involution_mul, involution_mul, involution_star, toGaugeAlgebra_infinitesimalInvolution]

theorem infinitesimalInvolution_basisVector_inl (α : Fin 2 × Fin 3) : infinitesimalInvolution (InfinitesimalGaugeAlgebra.basisVector (.inl α)) = InfinitesimalGaugeAlgebra.basisVector (.inl α) := by
  ext β
  rcases β with ⟨a, k⟩ | b
  · rw [infinitesimalInvolution_inl]
  · rw [infinitesimalInvolution_inr]; simp [InfinitesimalGaugeAlgebra.basisVector]

theorem infinitesimalInvolution_basisVector_inr (b : Fin 2) : infinitesimalInvolution (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = -InfinitesimalGaugeAlgebra.basisVector (.inr b) := by
  ext β
  rcases β with ⟨a, k⟩ | c
  · rw [infinitesimalInvolution_inl]; simp [InfinitesimalGaugeAlgebra.basisVector]
  · rw [infinitesimalInvolution_inr]; simp

theorem infinitesimalInvolution_diagonalBasisSum : infinitesimalInvolution diagonalBasisSum = diagonalBasisSum := by simp [diagonalBasisSum, map_add, infinitesimalInvolution_basisVector_inl]
theorem infinitesimalInvolution_diagonalImagUnit : infinitesimalInvolution diagonalImagUnit = diagonalImagUnit := by simp [diagonalImagUnit, map_add, infinitesimalInvolution_basisVector_inl]

theorem infinitesimalInvolution_torusVector (y : Fin 4 → ℝ) : infinitesimalInvolution (torusVector y) = torusVector (negLastTwoCoords y) := by
  simp [torusVector, negLastTwoCoords, map_add, map_smul, infinitesimalInvolution_basisVector_inl, infinitesimalInvolution_basisVector_inr]

theorem star_mul_self_and_mul_star_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  have h : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp, one_mul]
  refine ⟨?_, ?_⟩
  · rw [Quaternion.star_mul_self, h]; rfl
  · rw [Quaternion.self_mul_star, h]; rfl

theorem diagonalQuaternion_mem_unitary {p : ℍ} (hp : ‖p‖ = 1) : ((![p, p], 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have h := star_mul_self_and_mul_star_of_norm_eq_one hp
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext (funext fun i => ?_) (by simp), Prod.ext (funext fun i => ?_) (by simp)⟩ <;>
    fin_cases i <;> simp [h.1, h.2]

theorem quaternionMul_groupAction_comm (g : GaugeAmbientAlgebra 2 2) (p : ℍ) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul p v) :=
  (congrArg (fun L : RepresentationSpace →L[ℝ] RepresentationSpace => L v) (MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_commute_quaternionMul g p)).symm

theorem groupAction_groupAction (g h : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) = bifundamentalDoubletFirstRep.groupAction (g * h) v := by
  rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul]; rfl

theorem groupAction_one (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]; rfl

theorem quaternionMul_one (v : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionMul 1 v = v := by rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl

theorem quaternionMul_basePoint_eq_groupAction_star {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p) :
    bifundamentalDoubletFirstRep.quaternionMul p firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction (star ((![p, p], 1) : GaugeAmbientAlgebra 2 2)) firstRepBasePointAtOne := by
  have h := (hT.diagonal_fixes_seed_and_slice p hp hN).1
  have hd := diagonalQuaternion_mem_unitary hp
  have h2 : bifundamentalDoubletFirstRep.groupAction ((![p, p], 1) : GaugeAmbientAlgebra 2 2) (bifundamentalDoubletFirstRep.quaternionMul p firstRepBasePointAtOne) = firstRepBasePointAtOne := by rw [← quaternionMul_groupAction_comm]; exact h
  conv_lhs => rw [← groupAction_one (bifundamentalDoubletFirstRep.quaternionMul p firstRepBasePointAtOne), ← Unitary.star_mul_self_of_mem hd, ← groupAction_groupAction, h2]

theorem quaternionMul_involution_of_eq_groupAction {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {p : ℍ} (hp : ‖p‖ = 1) (hN : NormalizesImagI p)
    {G₁ G₂ : GaugeAmbientAlgebra 2 2} (h₁ : G₁ ∈ unitary (GaugeAmbientAlgebra 2 2)) (h₂ : G₂ ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h : bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction G₁ firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction G₂ firstRepBasePointAtOne) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (prodStarSnd G₁) firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction (prodStarSnd G₂) firstRepBasePointAtOne := by
  have hd := diagonalQuaternion_mem_unitary hp
  have hq := quaternionMul_basePoint_eq_groupAction_star hT hp hN
  set d : GaugeAmbientAlgebra 2 2 := (![p, p], 1) with hd_def
  have e1 : bifundamentalDoubletFirstRep.groupAction (G₁ * star d) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction G₂ firstRepBasePointAtOne := by rw [← groupAction_groupAction, ← hq, ← quaternionMul_groupAction_comm, h]
  have hγu : star G₂ * (G₁ * star d) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    mul_mem (Unitary.star_mem h₂) (mul_mem h₁ (Unitary.star_mem hd))
  have hγ : bifundamentalDoubletFirstRep.groupAction (star G₂ * (G₁ * star d)) firstRepBasePointAtOne = firstRepBasePointAtOne := by
    rw [← groupAction_groupAction, e1, groupAction_groupAction, Unitary.star_mul_self_of_mem h₂, groupAction_one]
  have hγ1 : bifundamentalDoubletFirstRep.groupAction (star G₂ * (G₁ * star d)) = 1 :=
    MonopoleEquations.QuaternionicRepresentationFacts.firstRepBasePointStabilizerTrivial 1 (Or.inl rfl) _ hγu hγ
  have hio : prodStarSnd (star G₂ * (G₁ * star d)) = star G₂ * (G₁ * star d) := involution_eq_self_of_mem_ineffectiveKernel ⟨hγu, hγ1⟩
  have key : prodStarSnd G₁ * star d = prodStarSnd G₂ * (star G₂ * (G₁ * star d)) := by
    have e2 : prodStarSnd (star G₂ * (G₁ * star d)) = star (prodStarSnd G₂) * (prodStarSnd G₁ * star d) := by
      rw [involution_mul, involution_mul, involution_star, involution_star, hd_def, prodStarSnd_diagonal_one]
    rw [hio] at e2
    rw [e2, ← mul_assoc, Unitary.mul_star_self_of_mem (involution_mem_unitary h₂), one_mul]
  rw [quaternionMul_groupAction_comm, hq, groupAction_groupAction, key, ← groupAction_groupAction, hγ]

open Classical in
def seedOrbitConj (v : RepresentationSpace) : RepresentationSpace :=
  if h : ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne = v then bifundamentalDoubletFirstRep.groupAction (prodStarSnd h.choose) firstRepBasePointAtOne else v

theorem normalizesImagI_one : NormalizesImagI 1 := Or.inl ⟨by simp, by simp⟩

theorem seedOrbitConj_groupAction_basePoint {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    seedOrbitConj (bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction (prodStarSnd g) firstRepBasePointAtOne := by
  have hex : ∃ g' ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g' firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne := ⟨g, hg, rfl⟩
  rw [seedOrbitConj, dif_pos hex]
  obtain ⟨hu, he⟩ := hex.choose_spec
  have := quaternionMul_involution_of_eq_groupAction hT (p := 1) (by simp) normalizesImagI_one hu hg (by rw [quaternionMul_one]; exact he)
  rwa [quaternionMul_one] at this

end MonopoleEquations.SeedOrbitConjugation
