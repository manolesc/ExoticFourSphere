import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleDecompositionData
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.LevelSetOrientation
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ReversedHeightFunction
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function Metric
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

def symmCriticalPointOfIndexEquiv (k l : ℕ) (h : k + l = n + 1) : T.symm.CriticalPointOfIndex k ≃ T.CriticalPointOfIndex l :=
  Equiv.subtypeEquivRight fun z ↦ by
    constructor
    · rintro ⟨hz, e⟩
      refine ⟨T.mem_criticalSet_of_mem_symm hz, ?_⟩
      have := T.symm_index z hz
      have hl := T.index_le z (T.mem_criticalSet_of_mem_symm hz)
      omega
    · rintro ⟨hz, e⟩
      refine ⟨T.mem_symm_criticalSet hz, ?_⟩
      have := T.symm_index z (T.mem_symm_criticalSet hz)
      omega

@[simp] lemma symmCriticalPointOfIndexEquiv_val (k l : ℕ) (h : k + l = n + 1) (z : T.symm.CriticalPointOfIndex k) :
    (T.symmCriticalPointOfIndexEquiv k l h z).1 = z.1 := rfl

@[simp] lemma symmCriticalPointOfIndexEquiv_symm_val (k l : ℕ) (h : k + l = n + 1) (z : T.CriticalPointOfIndex l) :
    ((T.symmCriticalPointOfIndexEquiv k l h).symm z).1 = z.1 := rfl

lemma symmCriticalPointOfIndexEquiv_toInterior (k l : ℕ) (h : k + l = n + 1) (z : T.symm.CriticalPointOfIndex k) :
    ((T.symmCriticalPointOfIndexEquiv k l h z).toInterior : ManifoldInterior n C.total) = z.toInterior := rfl

lemma index_le_of_symm_criticalPointOfIndex {k : ℕ} (z : T.symm.CriticalPointOfIndex k) : k ≤ n + 1 := by
  obtain ⟨hz, e⟩ := z.2
  have := T.symm.index_le z.1 hz
  omega

end NondegenerateHeightFunction

namespace UnitSphereReindex

def homeomorphOfDimEq {a b : ℕ} (h : a = b) : ↥(sphere (0 : EuclideanSpace ℝ (Fin a)) 1) ≃ₜ ↥(sphere (0 : EuclideanSpace ℝ (Fin b)) 1) :=
  h ▸ Homeomorph.refl _

@[simp] lemma homeomorphOfDimEq_rfl {a : ℕ} : homeomorphOfDimEq (rfl : a = a) = Homeomorph.refl _ := rfl

@[simp] lemma homeomorphOfDimEq_self {a : ℕ} (h : a = a) (u : ↥(sphere (0 : EuclideanSpace ℝ (Fin a)) 1)) : homeomorphOfDimEq h u = u := rfl

lemma homeomorphOfDimEq_homeomorphOfDimEq {a b c : ℕ} (h : a = b) (h' : b = c) (u : ↥(sphere (0 : EuclideanSpace ℝ (Fin a)) 1)) :
    homeomorphOfDimEq h' (homeomorphOfDimEq h u) = homeomorphOfDimEq (h.trans h') u := by subst h; subst h'; rfl

@[simp] lemma homeomorphOfDimEq_coe {a b : ℕ} (h : a = b) (u : ↥(sphere (0 : EuclideanSpace ℝ (Fin a)) 1)) (i : Fin b) :
    (homeomorphOfDimEq h u : EuclideanSpace ℝ (Fin b)) i = (u : EuclideanSpace ℝ (Fin a)) (Fin.cast h.symm i) := by subst h; rfl

end UnitSphereReindex

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {F F' : M → ℝ} {b b' : ℝ} [IsRegularValue n F b] [IsRegularValue n F' b']
  {X : Type*} [TopologicalSpace X] {r : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin r)) X]
  {X' : Type*} [TopologicalSpace X'] {r' : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin r')) X']

def mapToLevelSetOfEq (hset : F' ⁻¹' {b'} = F ⁻¹' {b}) (f : X → ↥(F ⁻¹' {b})) : X → ↥(F' ⁻¹' {b'}) :=
  fun x ↦ ⟨(f x).1, by rw [hset]; exact (f x).2⟩

omit [TopologicalSpace M] [TopologicalSpace X] [IsRegularValue n F b] [IsRegularValue n F' b'] in
@[simp] lemma mapToLevelSetOfEq_coe (hset : F' ⁻¹' {b'} = F ⁻¹' {b}) (f : X → ↥(F ⁻¹' {b})) (x : X) :
    ((mapToLevelSetOfEq hset f x : ↥(F' ⁻¹' {b'})) : M) = (f x).1 := rfl

lemma contMDiff_mapToLevelSetOfEq (hset : F' ⁻¹' {b'} = F ⁻¹' {b}) {f : X → ↥(F ⁻¹' {b})} (hf : ContMDiff (𝓡 r) (𝓡 n) ∞ f) :
    ContMDiff (𝓡 r) (𝓡 n) ∞ (mapToLevelSetOfEq hset f) :=
  (contMDiff_iff_comp_subtype_val (F := F') (b := b') le_rfl).2 ((contMDiff_iff_comp_subtype_val (F := F) (b := b) le_rfl).1 hf)

theorem isTransverse_mapToLevelSetOfEq (hset : F' ⁻¹' {b'} = F ⁻¹' {b})
    (hd : ∀ z : M, F z = b → LinearMap.ker (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F' z).toLinearMap = LinearMap.ker (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F z).toLinearMap)
    [IsManifold (𝓡 r) ∞ X] [IsManifold (𝓡 r') ∞ X']
    {f : X → ↥(F ⁻¹' {b})} {g : X' → ↥(F ⁻¹' {b})} (hf : ContMDiff (𝓡 r) (𝓡 n) ∞ f) (hg : ContMDiff (𝓡 r') (𝓡 n) ∞ g)
    (h : IsTransverse (𝓡 r) (𝓡 r') (𝓡 n) f g) : IsTransverse (𝓡 r) (𝓡 r') (𝓡 n) (mapToLevelSetOfEq hset f) (mapToLevelSetOfEq hset g) := by
  intro x x' hxx'
  have hxx'0 : f x = g x' := Subtype.ext (congrArg Subtype.val hxx' :)
  have htop := h x x' hxx'0
  set ι' := mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F' ⁻¹' {b'}) → M) (mapToLevelSetOfEq hset f x) with hι'
  have hinj : Injective ι'.toLinearMap := fun v₁ v₂ hv ↦ mfderiv_subtype_val_injective (F := F') (b := b') _ hv
  apply Submodule.map_injective_of_injective (f := ι'.toLinearMap) hinj
  rw [Submodule.map_sup, Submodule.map_top]
  have hf' := contMDiff_mapToLevelSetOfEq hset hf
  have hg' := contMDiff_mapToLevelSetOfEq hset hg
  have e1 : (LinearMap.range (mfderiv (𝓡 r) (𝓡 n) (mapToLevelSetOfEq hset f) x).toLinearMap).map ι'.toLinearMap =
      LinearMap.range (mfderiv (𝓡 r) (𝓡 (n + 1)) (Subtype.val ∘ f) x).toLinearMap := by
    rw [hι', ← ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.range_mfderiv_val_comp hf' x]; rfl
  have e2 : (LinearMap.range (mfderiv (𝓡 r') (𝓡 n) (mapToLevelSetOfEq hset g) x').toLinearMap).map ι'.toLinearMap =
      LinearMap.range (mfderiv (𝓡 r') (𝓡 (n + 1)) (Subtype.val ∘ g) x').toLinearMap := by
    rw [hι', hxx', ← ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.range_mfderiv_val_comp hg' x']; rfl
  rw [e1, e2]
  set ι := mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) (f x) with hι
  have e3 := congrArg (Submodule.map ι.toLinearMap) htop
  rw [Submodule.map_sup, Submodule.map_top, hι, ← ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.range_mfderiv_val_comp hf x, hxx'0,
    ← ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.range_mfderiv_val_comp hg x', ← hxx'0] at e3
  rw [e3]
  rw [LinearMap.range_eq_map, LinearMap.range_eq_map]
  change Submodule.map ι.toLinearMap ⊤ = Submodule.map ι'.toLinearMap ⊤
  rw [← LinearMap.range_eq_map, ← LinearMap.range_eq_map]
  have r1 := range_mfderiv_subtype_val (F := F) (b := b) (f x)
  have r2 := range_mfderiv_subtype_val (F := F') (b := b') (mapToLevelSetOfEq hset f x)
  change LinearMap.range ι.toLinearMap = _ at r1
  change LinearMap.range ι'.toLinearMap = _ at r2
  rw [r1, r2]
  show LinearMap.ker (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F (f x).1).toLinearMap = LinearMap.ker (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F' (f x).1).toLinearMap
  rw [hd _ (f x).2]

variable (ξ : (x : M) → TangentSpace (𝓡 (n + 1)) x) (hξ : Continuous (fun x ↦ (⟨x, ξ x⟩ : TangentBundle (𝓡 (n + 1)) M)))
  (hpos : ∀ x, F x = b → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F x (ξ x) ≠ 0) (hpos' : ∀ x, F' x = b' → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F' x (ξ x) ≠ 0)
  (oW : ContinuousTangentOrientation (n + 1) M) (hset : F' ⁻¹' {b'} = F ⁻¹' {b})
  {s : ℕ} {P Q : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]

lemma mfderiv_val_mapToLevelSetOfEq {Y : Type*} [TopologicalSpace Y] {k : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y] [IsManifold (𝓡 k) ∞ Y]
    {f : Y → ↥(F ⁻¹' {b})} (hf : ContMDiff (𝓡 k) (𝓡 n) ∞ f) (x : Y) (v : TangentSpace (𝓡 k) x) :
    mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F' ⁻¹' {b'}) → M) (mapToLevelSetOfEq hset f x) (mfderiv (𝓡 k) (𝓡 n) (mapToLevelSetOfEq hset f) x v) =
      mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) (f x) (mfderiv (𝓡 k) (𝓡 n) f x v) := by
  have h1 := mfderiv_comp x ((contMDiff_levelSet_inclusion (F := F') (b := b')).mdifferentiableAt (by simp))
    ((contMDiff_mapToLevelSetOfEq hset hf).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x ((contMDiff_levelSet_inclusion (F := F) (b := b)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hfun : (Subtype.val ∘ mapToLevelSetOfEq hset f : Y → M) = Subtype.val ∘ f := funext fun _ ↦ rfl
  rw [hfun, h2] at h1
  exact (DFunLike.congr_fun h1 v).symm

lemma levelPairFrame_mapToLevelSetOfEq {φ : P → ↥(F ⁻¹' {b})} {ψ : Q → ↥(F ⁻¹' {b})} (hφ : ContMDiff (𝓡 r) (𝓡 n) ∞ φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ)
    (hn : r + s = n) {p : P} {q : Q} (hpq : φ p = ψ q) :
    levelPairFrame F' b' ξ (mapToLevelSetOfEq hset φ) (mapToLevelSetOfEq hset ψ) hn p q = levelPairFrame F b ξ φ ψ hn p q := by
  have e1 : mapToLevelSetOfEq hset ψ q = mapToLevelSetOfEq hset φ p := Subtype.ext (congrArg Subtype.val hpq :).symm
  have e2 : ψ q = φ p := hpq.symm
  have H : ∀ k' : Fin (r + s),
      mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F' ⁻¹' {b'}) → M) (mapToLevelSetOfEq hset φ p)
        (Fin.append (fun i ↦ mfderiv (𝓡 r) (𝓡 n) (mapToLevelSetOfEq hset φ) p (tangentBasis p i))
          (fun j ↦ mfderiv (𝓡 s) (𝓡 n) (mapToLevelSetOfEq hset ψ) q (tangentBasis q j)) k') =
      mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) (φ p)
        (Fin.append (fun i ↦ mfderiv (𝓡 r) (𝓡 n) φ p (tangentBasis p i)) (fun j ↦ mfderiv (𝓡 s) (𝓡 n) ψ q (tangentBasis q j)) k') := by
    intro k'
    induction k' using Fin.addCases with
    | left i' =>
      erw [Fin.append_left, Fin.append_left]
      exact mfderiv_val_mapToLevelSetOfEq hset hφ _ _
    | right j' =>
      erw [Fin.append_right, Fin.append_right]
      have key := mfderiv_val_mapToLevelSetOfEq hset hψ q (tangentBasis q j')
      rw [e1, e2] at key
      exact key
  unfold levelPairFrame transverseFrame
  congr 1
  funext k
  exact H _

lemma intersectionSign_mapToLevelSetOfEq (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q)
    {φ : P → ↥(F ⁻¹' {b})} {ψ : Q → ↥(F ⁻¹' {b})} (hφ : ContMDiff (𝓡 r) (𝓡 n) ∞ φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) (hn : r + s = n)
    {p : P} {q : Q} (hpq : φ p = ψ q) :
    intersectionSign oP oQ (levelOrientation F' b' ξ hξ hpos' oW) (mapToLevelSetOfEq hset φ) (mapToLevelSetOfEq hset ψ) hn p q =
      intersectionSign oP oQ (levelOrientation F b ξ hξ hpos oW) φ ψ hn p q := by
  rw [intersectionSign_levelOrientation, intersectionSign_levelOrientation, levelPairFrame_mapToLevelSetOfEq ξ hset hφ hψ hn hpq]
  rfl

theorem intersectionNumber_mapToLevelSetOfEq (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q)
    {φ : P → ↥(F ⁻¹' {b})} {ψ : Q → ↥(F ⁻¹' {b})} (hφ : ContMDiff (𝓡 r) (𝓡 n) ∞ φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) (hn : r + s = n) :
    intersectionNumber oP oQ (levelOrientation F' b' ξ hξ hpos' oW) (mapToLevelSetOfEq hset φ) (mapToLevelSetOfEq hset ψ) hn =
      intersectionNumber oP oQ (levelOrientation F b ξ hξ hpos oW) φ ψ hn := by
  unfold intersectionNumber
  have hiff : ∀ c : P × Q, mapToLevelSetOfEq hset φ c.1 = mapToLevelSetOfEq hset ψ c.2 ↔ φ c.1 = ψ c.2 := fun c ↦
    ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h :), fun h ↦ Subtype.ext (congrArg Subtype.val h :)⟩
  rw [← finsum_comp_equiv (Equiv.subtypeEquivRight hiff).symm]
  exact finsum_congr fun c ↦ intersectionSign_mapToLevelSetOfEq ξ hξ hpos hpos' oW hset oP oQ hφ hψ hn c.2

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  (S : GradientSlabData (𝓡 (n + 1)) M) (c : ℝ) (hM : HasNondegenerateCriticalPoints (𝓡 (n + 1)) S.heightFunction) (oW : ContinuousTangentOrientation (n + 1) M)
  {b b' : ℝ} [IsRegularValue n S.heightFunction b] [IsRegularValue n (S.constSub c hM).heightFunction b']
  {r s : ℕ} {P Q : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]

omit [IsRegularValue n S.heightFunction b] [IsRegularValue n (S.constSub c hM).heightFunction b'] in
lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.constSub_heightFunction_preimage_sub (b : ℝ) : (S.constSub c hM).heightFunction ⁻¹' {c - b} = S.heightFunction ⁻¹' {b} :=
  preimage_const_sub_singleton S.heightFunction b c

theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.intersectionNumber_constSub (hset : (S.constSub c hM).heightFunction ⁻¹' {b'} = S.heightFunction ⁻¹' {b})
    (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q)
    {φ : P → ↥(S.heightFunction ⁻¹' {b})} {ψ : Q → ↥(S.heightFunction ⁻¹' {b})} (hφ : ContMDiff (𝓡 r) (𝓡 n) ∞ φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) (hn : r + s = n) :
    intersectionNumber oP oQ ((S.constSub c hM).gradientLevelOrientation oW b') (mapToLevelSetOfEq hset φ) (mapToLevelSetOfEq hset ψ) hn =
      -intersectionNumber oP oQ (S.gradientLevelOrientation oW b) φ ψ hn := by
  have hpos' : ∀ x, (S.constSub c hM).heightFunction x = b' → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (S.constSub c hM).heightFunction x (S.vectorField x) ≠ 0 := by
    intro x hx h0
    have hb : S.heightFunction x = b := by
      have : x ∈ S.heightFunction ⁻¹' {b} := hset ▸ (show x ∈ (S.constSub c hM).heightFunction ⁻¹' {b'} from hx)
      exact this
    have hreg : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) S.heightFunction x ≠ 0 := RegularValuePreimage.IsRegularValue.mfderiv_ne_zero x hb
    have hpos := S.isGradientLike.directionalDeriv_pos x hreg
    have e : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (S.constSub c hM).heightFunction x = -mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) S.heightFunction x :=
      mfderiv_const_sub (S.mdifferentiable_heightFunction x) c
    rw [e] at h0
    exact (ne_of_gt hpos) (neg_eq_zero.1 h0)
  have h1 : (S.constSub c hM).gradientLevelOrientation oW b' =
      -levelOrientation (S.constSub c hM).heightFunction b' S.vectorField S.contMDiff_vectorField.continuous hpos' oW := by
    unfold GradientSlabData.gradientLevelOrientation
    exact levelOrientation_neg_field _ _ _ S.contMDiff_vectorField.continuous hpos' oW _ _
  rw [h1, intersectionNumber_neg_ambient, intersectionNumber_mapToLevelSetOfEq S.vectorField S.contMDiff_vectorField.continuous _ hpos' oW hset oP oQ hφ hψ hn]
  rfl

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma frameSign_comp_perm (B : Module.Basis (Fin m) ℝ V) (o : Orientation ℝ V (Fin m)) (f : Fin m → V) (σ : Equiv.Perm (Fin m)) :
    frameSign B o (f ∘ σ) = (Equiv.Perm.sign σ : ℤ) * frameSign B o f := by
  unfold frameSign
  rw [B.det.map_perm f σ, Units.smul_def, zsmul_eq_mul, realSign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, realSign_of_pos, realSign_of_neg]

lemma cyclicShiftPerm_eq_finRotate_pow {d lam : ℕ} (h : lam ≤ d) : cyclicShiftPerm d lam h = (finRotate d) ^ lam := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i; exact i.elim0
  · have : NeZero d := ⟨hd.ne'⟩
    ext i
    rw [cyclicShiftPerm_val, Fin.val_finRotate_pow_apply]
    split_ifs with hi
    · rw [Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_sub_mod (not_lt.1 hi), Nat.mod_eq_of_lt (by omega)]

lemma sign_cyclicShiftPerm {d lam : ℕ} (h : lam ≤ d) : Equiv.Perm.sign (cyclicShiftPerm d lam h) = (-1) ^ (lam * (d - lam)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = lam + k := ⟨d - lam, by omega⟩
  rw [cyclicShiftPerm_eq_finRotate_pow, Fin.sign_finRotate_pow_eq_neg_one_pow, Nat.add_sub_cancel_left]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {S : GradientSlabData (𝓡 (n + 1)) M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (c : ℝ) (hM : HasNondegenerateCriticalPoints (𝓡 (n + 1)) S.heightFunction)

lemma permuteCoordsCLE_symm_single {d lam : ℕ} (h : lam ≤ d) (j : Fin d) :
    (permuteCoordsCLE d lam h).symm (Pi.single j (1 : ℝ)) = Pi.single (cyclicShiftPerm d lam h j) 1 := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext i
  rw [permuteCoordsCLE_apply, Pi.single_apply, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, eq_comm]

lemma permuteCoordsCLE_single {d lam : ℕ} (h : lam ≤ d) (j : Fin d) :
    permuteCoordsCLE d lam h (Pi.single (cyclicShiftPerm d lam h j) (1 : ℝ)) = Pi.single j 1 := by
  rw [← permuteCoordsCLE_symm_single h j, ContinuousLinearEquiv.apply_symm_apply]

lemma coordinateFrame_constSub (h : lam ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1)) :
    (Ψ.constSub c hM h).coordinateFrame i =
      Ψ.coordinateFrame ((finCongr finrank_euclideanSpace_fin) (cyclicShiftPerm _ lam h (Fin.cast finrank_euclideanSpace_fin.symm i))) := by
  set L' := ((Ψ.constSub c hM h).isInvertible_mfderiv_chart (Ψ.constSub c hM h).mem_source).choose with hL'def
  set L := (Ψ.isInvertible_mfderiv_chart Ψ.mem_source).choose with hLdef
  have h1 : ∀ v, (L' v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) =
      permuteCoordsCLE _ lam h (L v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) := fun v ↦ by
    have a := DFunLike.congr_fun ((Ψ.constSub c hM h).isInvertible_mfderiv_chart (Ψ.constSub c hM h).mem_source).choose_spec v
    have b := DFunLike.congr_fun (Ψ.isInvertible_mfderiv_chart Ψ.mem_source).choose_spec v
    exact (a.trans (Ψ.toQuadraticFormChart.mfderiv_constSub_chart c h Ψ.mem_source v)).trans (congrArg (permuteCoordsCLE _ lam h) b.symm)
  unfold GradientSlabData.AdaptedChart.coordinateFrame
  rw [← hL'def, ← hLdef]
  apply L'.injective
  refine (L'.apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (h1 _).symm
  refine Eq.trans ?_ (congrArg (permuteCoordsCLE _ lam h) (L.apply_symm_apply _)).symm
  exact (permuteCoordsCLE_single h _).symm

theorem orientationSign_constSub (h : lam ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (oW : ContinuousTangentOrientation (n + 1) M) :
    (Ψ.constSub c hM h).orientationSign oW = (-1) ^ (lam * (n + 1 - lam)) * Ψ.orientationSign oW := by
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  apply Units.val_injective
  have hσ : (Ψ.constSub c hM h).coordinateFrame = Ψ.coordinateFrame ∘ ((finCongr hfr).permCongr (cyclicShiftPerm _ lam h)) := by
    funext i
    rw [coordinateFrame_constSub]
    rfl
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, GradientSlabData.AdaptedChart.orientationSign_eq_frameSign, GradientSlabData.AdaptedChart.orientationSign_eq_frameSign,
    hσ, frameSign_comp_perm, Equiv.Perm.sign_permCongr, sign_cyclicShiftPerm, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hfr]

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.AdaptedChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {S : GradientSlabData I M} {p : M} {lam lam' : ℕ}

def castIndex (h : lam = lam') (Ψ : S.AdaptedChart p lam) : S.AdaptedChart p lam' := h ▸ Ψ

@[simp] lemma castIndex_rfl (Ψ : S.AdaptedChart p lam) : castIndex rfl Ψ = Ψ := rfl

lemma unstableSphereRadii_castIndex_iff [T2Space M] (h : lam = lam') (Ψ : S.AdaptedChart p lam) {b R ε : ℝ} :
    (castIndex h Ψ).UnstableSphereRadii b R ε ↔ Ψ.UnstableSphereRadii b R ε := by cases h; rfl

lemma stableSphereRadii_castIndex_iff [T2Space M] (h : lam = lam') (Ψ : S.AdaptedChart p lam) {b R ε : ℝ} :
    (castIndex h Ψ).StableSphereRadii b R ε ↔ Ψ.StableSphereRadii b R ε := by cases h; rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

lemma stableSphereToLevel_complDim_congr [T2Space M] (Ψ : S.AdaptedChart p lam) (b : ℝ) {k k' : ℕ} (hk : lam + k = Module.finrank ℝ E)
    (hk' : lam + k' = Module.finrank ℝ E) (ε : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    Ψ.stableSphereToLevel b hk ε u = Ψ.stableSphereToLevel b hk' ε u := by
  obtain rfl : k = k' := by omega
  rfl

lemma unstableSphereToLevel_homeomorphOfDimEq [T2Space M] (Ψ : S.AdaptedChart p lam) (b : ℝ) {k k' : ℕ} (h : k = k') (hk : lam + k = Module.finrank ℝ E)
    (hk' : lam + k' = Module.finrank ℝ E) (ε : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Ψ.unstableSphereToLevel b hk ε u = Ψ.unstableSphereToLevel b hk' ε (ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.UnitSphereReindex.homeomorphOfDimEq h u) := by subst h; rfl

lemma unstableSphereToLevel_castIndex [T2Space M] (h : lam = lam') (Ψ : S.AdaptedChart p lam) (b : ℝ) {k : ℕ} (hk : lam' + k = Module.finrank ℝ E) (ε : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (castIndex h Ψ).unstableSphereToLevel b hk ε u = Ψ.unstableSphereToLevel b (by rw [h]; exact hk) ε u := by cases h; rfl

lemma stableSphereToLevel_castIndex [T2Space M] (h : lam = lam') (Ψ : S.AdaptedChart p lam) (b : ℝ) {k : ℕ} (hk : lam' + k = Module.finrank ℝ E) (ε : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin lam')) 1) :
    (castIndex h Ψ).stableSphereToLevel b hk ε u = Ψ.stableSphereToLevel b (by rw [h]; exact hk) ε (ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.UnitSphereReindex.homeomorphOfDimEq h.symm u) := by
  cases h; rfl

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData.AdaptedChart

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

namespace HandleDecompositionData

variable {n : ℕ} {C : ManifoldTriad.{u} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}
  {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)} (D : HandleDecompositionData T ξ oW)

lemma hasNondegenerateCriticalPoints_heightFunction : HasNondegenerateCriticalPoints (𝓡 (n + 1)) D.gradientSlabData.heightFunction := by
  rw [D.heightFunction_eq]; exact T.hasNondegenerateCriticalPoints

abbrev symmGradientSlabData : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total) := D.gradientSlabData.constSub 1 D.hasNondegenerateCriticalPoints_heightFunction

def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.ofSymmCriticalPoint (T : C.NondegenerateHeightFunction) {k : ℕ} (p' : T.symm.CriticalPointOfIndex k) :
    T.CriticalPointOfIndex (n + 1 - k) :=
  T.symmCriticalPointOfIndexEquiv k (n + 1 - k) (by have := T.index_le_of_symm_criticalPointOfIndex p'; omega) p'

@[simp] lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.ofSymmCriticalPoint_toInterior (T : C.NondegenerateHeightFunction) {k : ℕ} (p' : T.symm.CriticalPointOfIndex k) :
    (T.ofSymmCriticalPoint p').toInterior = p'.toInterior := rfl

def symmAdaptedChart {k : ℕ} (p' : T.symm.CriticalPointOfIndex k) : D.symmGradientSlabData.AdaptedChart p'.toInterior k :=
  GradientSlabData.AdaptedChart.castIndex (lam := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - (n + 1 - k)) (lam' := k)
    (by have := T.index_le_of_symm_criticalPointOfIndex p'; rw [finrank_euclideanSpace_fin]; omega)
    ((D.adaptedChart (T.ofSymmCriticalPoint p')).constSub 1 D.hasNondegenerateCriticalPoints_heightFunction (by have := T.index_le_of_symm_criticalPointOfIndex p'; rw [finrank_euclideanSpace_fin]; omega))

lemma isRegularValue_symmGradientSlabData_one_sub (k : ℕ) (hk : k ≤ n + 2) : RegularValuePreimage.IsRegularValue n D.symmGradientSlabData.heightFunction (1 - D.regularLevel (n + 2 - k)) :=
  (D.isRegularValue_regularLevel (n + 2 - k) (by omega)).const_sub 1

lemma adaptedChart_unstableSphereToLevel_congr {a b : ℕ} (h : a = b) (p : T.CriticalPointOfIndex a) (q : T.CriticalPointOfIndex b) (hpq : p.1 = q.1) {m : ℕ}
    (ha : a + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hb : b + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (lvl ε : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (D.adaptedChart p).unstableSphereToLevel lvl ha ε u = (D.adaptedChart q).unstableSphereToLevel lvl hb ε u := by
  subst h; obtain rfl : p = q := Subtype.ext hpq; rfl

lemma adaptedChart_stableSphereToLevel_congr {a b : ℕ} (h : a = b) (p : T.CriticalPointOfIndex a) (q : T.CriticalPointOfIndex b) (hpq : p.1 = q.1) {m : ℕ}
    (ha : a + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hb : b + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (lvl ε : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    (D.adaptedChart p).stableSphereToLevel lvl ha ε u = (D.adaptedChart q).stableSphereToLevel lvl hb ε (UnitSphereReindex.homeomorphOfDimEq h u) := by
  subst h; obtain rfl : p = q := Subtype.ext hpq; rfl

lemma adaptedChart_orientationSign_congr {a b : ℕ} (h : a = b) (p : T.CriticalPointOfIndex a) (q : T.CriticalPointOfIndex b) (hpq : p.1 = q.1) :
    (D.adaptedChart p).orientationSign oW = (D.adaptedChart q).orientationSign oW := by
  subst h; obtain rfl : p = q := Subtype.ext hpq; rfl

omit D in
lemma orientationSign_castIndex {S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)} {x : ManifoldInterior n C.total} {a b : ℕ} (h : a = b) (Ψ : S.AdaptedChart x a)
    (o : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)) : (GradientSlabData.AdaptedChart.castIndex h Ψ).orientationSign o = Ψ.orientationSign o := by
  cases h; rfl

lemma radiusTolerance_congr {a b : ℕ} (h : a = b) (p : T.CriticalPointOfIndex a) (q : T.CriticalPointOfIndex b) (hpq : p.1 = q.1) : D.radiusTolerance p = D.radiusTolerance q := by
  subst h; obtain rfl : p = q := Subtype.ext hpq; rfl

lemma adaptedChart_unstableSphereToLevel_homeomorphOfDimEq {a : ℕ} (p : T.CriticalPointOfIndex a) {m m' : ℕ} (h : m = m')
    (ha : a + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (ha' : a + m' = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (lvl ε : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (D.adaptedChart p).unstableSphereToLevel lvl ha ε u = (D.adaptedChart p).unstableSphereToLevel lvl ha' ε (UnitSphereReindex.homeomorphOfDimEq h u) := by
  subst h; rfl

omit D in
lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.UnitSphereReindex.isTransverse_comp_homeomorphOfDimEq_iff {s s' r : ℕ} (H : s = s')
    {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P]
    (f : P → V) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (s' + 1))) 1 → V) :
    IsTransverse (𝓡 r) (𝓡 s) (𝓡 n) f (g ∘ UnitSphereReindex.homeomorphOfDimEq (congrArg (· + 1) H)) ↔ IsTransverse (𝓡 r) (𝓡 s') (𝓡 n) f g := by
  subst H; rfl

omit D in
lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.UnitSphereReindex.intersectionNumber_comp_homeomorphOfDimEq {s s' r : ℕ} (H : s = s')
    {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V]
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
    (oP : ContinuousTangentOrientation r P) (oV : ContinuousTangentOrientation n V)
    (f : P → V) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (s' + 1))) 1 → V) (hn : r + s = n) (hn' : r + s' = n) :
    intersectionNumber oP (standardSphereOrientation s) oV f (g ∘ UnitSphereReindex.homeomorphOfDimEq (congrArg (· + 1) H)) hn =
      intersectionNumber oP (standardSphereOrientation s') oV f g hn' := by
  subst H; rfl

section

def columnCriticalPoint (k : ℕ) (hkn : k ≤ n) (p' : T.symm.CriticalPointOfIndex k) : T.CriticalPointOfIndex (n - k + 1) :=
  T.symmCriticalPointOfIndexEquiv k (n - k + 1) (by omega) p'

def rowCriticalPoint (k : ℕ) (hkn : k ≤ n) (q' : T.symm.CriticalPointOfIndex (k + 1)) : T.CriticalPointOfIndex (n - k) := T.symmCriticalPointOfIndexEquiv (k + 1) (n - k) (by omega) q'

lemma symmGradientSlabData_levelSet_eq (k : ℕ) (hkn : k ≤ n) : D.symmGradientSlabData.heightFunction ⁻¹' {1 - D.regularLevel (n + 2 - (k + 1))} = D.gradientSlabData.heightFunction ⁻¹' {D.regularLevel (n - k + 1)} := by
  rw [show n + 2 - (k + 1) = n - k + 1 by omega]; exact D.gradientSlabData.constSub_heightFunction_preimage_sub 1 D.hasNondegenerateCriticalPoints_heightFunction (D.regularLevel (n - k + 1))

lemma symm_unstableSphere_eq (k : ℕ) (hkn : k ≤ n) (p' : T.symm.CriticalPointOfIndex k) (C₁ : D.symmGradientSlabData.CriticalPointBelowLevel p'.toInterior (1 - D.regularLevel (n + 2 - (k + 1))))
    (h₁ : (D.symmAdaptedChart p').UnstableSphereRadii (1 - D.regularLevel (n + 2 - (k + 1))) (D.chartRadius (T.ofSymmCriticalPoint p')) (D.radiusTolerance (T.ofSymmCriticalPoint p'))) :
    haveI := D.isRegularValue_symmGradientSlabData_one_sub (k + 1) (by omega); haveI := D.isRegularValue_regularLevel_succ (show n - k ≤ n by omega)
    C₁.unstableSphere (D.symmAdaptedChart p') (show k + (n - k + 1) = _ by rw [finrank_euclideanSpace_fin]; omega) h₁ =
      mapToLevelSetOfEq (D.symmGradientSlabData_levelSet_eq k hkn) ((D.criticalPointAboveLevel (columnCriticalPoint k hkn p')).stableSphere (D.adaptedChart (columnCriticalPoint k hkn p')) (D.index_succ_add_rightSphereDim_eq_finrank (n - k) (by omega)) (D.stableSphereRadii (columnCriticalPoint k hkn p'))) := by
  have hkp := T.index_le_of_symm_criticalPointOfIndex p'
  have hln : n - k ≤ n := by omega
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have enat : n + 2 - (k + 1) = n - k + 1 := by omega
  funext u
  apply Subtype.ext
  rw [GradientSlabData.CriticalPointBelowLevel.unstableSphere_coe, mapToLevelSetOfEq_coe, GradientSlabData.CriticalPointAboveLevel.coe_stableSphere]
  have e2 : n + 1 - k = n + 2 - (k + 1) := by omega
  have A : D.gradientSlabData.CriticalPointAboveLevel (T.ofSymmCriticalPoint p').toInterior (D.regularLevel (n + 2 - (k + 1))) := e2 ▸ D.criticalPointAboveLevel (T.ofSymmCriticalPoint p')
  have hR : (D.adaptedChart (T.ofSymmCriticalPoint p')).StableSphereRadii (D.regularLevel (n + 2 - (k + 1))) (D.chartRadius (T.ofSymmCriticalPoint p')) (D.radiusTolerance (T.ofSymmCriticalPoint p')) :=
    e2 ▸ D.stableSphereRadii (T.ofSymmCriticalPoint p')
  rw [symmAdaptedChart, GradientSlabData.AdaptedChart.unstableSphereToLevel_castIndex,
    GradientSlabData.AdaptedChart.unstableSphereToLevel_homeomorphOfDimEq _ _ (show n - k + 1 = n + 1 - k by omega) _ (by rw [hfr]; omega),
    GradientSlabData.AdaptedChart.constSub_unstableSphereToLevel (D.adaptedChart (T.ofSymmCriticalPoint p')) 1 D.hasNondegenerateCriticalPoints_heightFunction _ (k := k) (by rw [hfr]; omega) A hR,
    D.adaptedChart_stableSphereToLevel_congr (show n + 1 - k = n - k + 1 by omega) (T.ofSymmCriticalPoint p') (columnCriticalPoint k hkn p') rfl (hb := by rw [hfr]; omega),
    D.radiusTolerance_congr (show n + 1 - k = n - k + 1 by omega) (T.ofSymmCriticalPoint p') (columnCriticalPoint k hkn p') rfl, UnitSphereReindex.homeomorphOfDimEq_homeomorphOfDimEq,
    UnitSphereReindex.homeomorphOfDimEq_self, GradientSlabData.AdaptedChart.stableSphereToLevel_complDim_congr _ _ _ (D.index_succ_add_rightSphereDim_eq_finrank (n - k) hln), enat]

lemma self_eq_rightSphereDim_sub (k : ℕ) (hkn : k ≤ n) : k = D.rightSphereDim (n - k) := by have := D.rightSphereDim_add_index (n - k) (by omega); omega

lemma symm_stableSphere_eq (k : ℕ) (hkn : k ≤ n) (q' : T.symm.CriticalPointOfIndex (k + 1)) (A₂ : D.symmGradientSlabData.CriticalPointAboveLevel q'.toInterior (1 - D.regularLevel (n + 2 - (k + 1))))
    (h₂ : (D.symmAdaptedChart q').StableSphereRadii (1 - D.regularLevel (n + 2 - (k + 1))) (D.chartRadius (T.ofSymmCriticalPoint q')) (D.radiusTolerance (T.ofSymmCriticalPoint q'))) :
    haveI := D.isRegularValue_symmGradientSlabData_one_sub (k + 1) (by omega); haveI := D.isRegularValue_regularLevel_succ (show n - k ≤ n by omega)
    A₂.stableSphere (D.symmAdaptedChart q') (show (k + 1) + (n - k) = _ by rw [finrank_euclideanSpace_fin]; omega) h₂ =
      mapToLevelSetOfEq (D.symmGradientSlabData_levelSet_eq k hkn) ((D.criticalPointBelowLevel_succ (rowCriticalPoint k hkn q')).unstableSphere (D.adaptedChart (rowCriticalPoint k hkn q')) (D.index_add_rightSphereDim_succ_eq_finrank (n - k) (by omega)) (D.unstableSphereRadii_succ (rowCriticalPoint k hkn q'))) ∘
        UnitSphereReindex.homeomorphOfDimEq (congrArg (· + 1) (D.self_eq_rightSphereDim_sub k hkn)) := by
  have hln : n - k ≤ n := by omega
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have enat : n + 2 - (k + 1) = n - k + 1 := by omega
  funext v
  apply Subtype.ext
  rw [GradientSlabData.CriticalPointAboveLevel.coe_stableSphere, Function.comp_apply, mapToLevelSetOfEq_coe, GradientSlabData.CriticalPointBelowLevel.unstableSphere_coe]
  have e3 : n + 1 - (k + 1) + 1 = n + 2 - (k + 1) := by omega
  have Cq : D.gradientSlabData.CriticalPointBelowLevel (T.ofSymmCriticalPoint q').toInterior (D.regularLevel (n + 2 - (k + 1))) := e3 ▸ D.criticalPointBelowLevel_succ (T.ofSymmCriticalPoint q')
  have hRq : (D.adaptedChart (T.ofSymmCriticalPoint q')).UnstableSphereRadii (D.regularLevel (n + 2 - (k + 1))) (D.chartRadius (T.ofSymmCriticalPoint q')) (D.radiusTolerance (T.ofSymmCriticalPoint q')) :=
    e3 ▸ D.unstableSphereRadii_succ (T.ofSymmCriticalPoint q')
  rw [symmAdaptedChart, GradientSlabData.AdaptedChart.stableSphereToLevel_castIndex,
    GradientSlabData.AdaptedChart.stableSphereToLevel_complDim_congr _ _ _ (show Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - (n + 1 - (k + 1)) + (n + 1 - (k + 1)) = _ by rw [hfr]; omega),
    GradientSlabData.AdaptedChart.constSub_stableSphereToLevel (D.adaptedChart (T.ofSymmCriticalPoint q')) 1 D.hasNondegenerateCriticalPoints_heightFunction _ Cq hRq,
    D.adaptedChart_unstableSphereToLevel_congr (show n + 1 - (k + 1) = n - k by omega) (T.ofSymmCriticalPoint q') (rowCriticalPoint k hkn q') rfl (hb := by rw [hfr]; omega),
    D.adaptedChart_unstableSphereToLevel_homeomorphOfDimEq (rowCriticalPoint k hkn q') (show Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - (n + 1 - (k + 1)) = D.rightSphereDim (n - k) + 1 by
      have := D.self_eq_rightSphereDim_sub k hkn; rw [hfr]; omega) _ (D.index_add_rightSphereDim_succ_eq_finrank (n - k) hln),
    D.radiusTolerance_congr (show n + 1 - (k + 1) = n - k by omega) (T.ofSymmCriticalPoint q') (rowCriticalPoint k hkn q') rfl, UnitSphereReindex.homeomorphOfDimEq_homeomorphOfDimEq, enat]

lemma ker_mfderiv_symmGradientSlabData (z : ManifoldInterior n C.total) :
    LinearMap.ker (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) D.symmGradientSlabData.heightFunction z).toLinearMap = LinearMap.ker (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) D.gradientSlabData.heightFunction z).toLinearMap := by
  rw [show D.symmGradientSlabData.heightFunction = fun x ↦ 1 - D.gradientSlabData.heightFunction x from rfl, mfderiv_const_sub (D.gradientSlabData.mdifferentiable_heightFunction z) 1, ContinuousLinearMap.toLinearMap_neg]
  exact LinearMap.ker_neg _

lemma isTransverse_symm_unstableSphere_stableSphere (k : ℕ) (hkn : k ≤ n) (p' : T.symm.CriticalPointOfIndex k) (q' : T.symm.CriticalPointOfIndex (k + 1))
    (C₁ : D.symmGradientSlabData.CriticalPointBelowLevel p'.toInterior (1 - D.regularLevel (n + 2 - (k + 1)))) (h₁ : (D.symmAdaptedChart p').UnstableSphereRadii (1 - D.regularLevel (n + 2 - (k + 1))) (D.chartRadius (T.ofSymmCriticalPoint p')) (D.radiusTolerance (T.ofSymmCriticalPoint p')))
    (A₂ : D.symmGradientSlabData.CriticalPointAboveLevel q'.toInterior (1 - D.regularLevel (n + 2 - (k + 1)))) (h₂ : (D.symmAdaptedChart q').StableSphereRadii (1 - D.regularLevel (n + 2 - (k + 1))) (D.chartRadius (T.ofSymmCriticalPoint q')) (D.radiusTolerance (T.ofSymmCriticalPoint q'))) :
    haveI := D.isRegularValue_symmGradientSlabData_one_sub (k + 1) (by omega)
    IsTransverse (𝓡 (n - k)) (𝓡 k) (𝓡 n)
      (C₁.unstableSphere (D.symmAdaptedChart p') (show k + (n - k + 1) = _ by rw [finrank_euclideanSpace_fin]; omega) h₁)
      (A₂.stableSphere (D.symmAdaptedChart q') (show (k + 1) + (n - k) = _ by rw [finrank_euclideanSpace_fin]; omega) h₂) := by
  have := D.isRegularValue_symmGradientSlabData_one_sub (k + 1) (by omega)
  have hln : n - k ≤ n := by omega
  have := D.isRegularValue_regularLevel_succ hln
  rw [D.symm_unstableSphere_eq k hkn p' C₁ h₁, D.symm_stableSphere_eq k hkn q' A₂ h₂]
  refine (UnitSphereReindex.isTransverse_comp_homeomorphOfDimEq_iff (D.self_eq_rightSphereDim_sub k hkn) _ _).2 ?_
  exact isTransverse_mapToLevelSetOfEq _ (fun z _ ↦ D.ker_mfderiv_symmGradientSlabData z) (GradientSlabData.CriticalPointAboveLevel.contMDiff_stableSphere _ _ _)
    (GradientSlabData.CriticalPointBelowLevel.contMDiff_unstableSphere _ _ _) (D.isTransverse_unstableSphere_stableSphere (n - k) hln (rowCriticalPoint k hkn q') (columnCriticalPoint k hkn p')).swap_maps

end

def symm : HandleDecompositionData T.symm ξ.symm oW where
  gradientSlabData := D.symmGradientSlabData
  heightFunction_eq := by funext x; rw [GradientSlabData.constSub_heightFunction, D.heightFunction_eq]; rfl
  vectorField_eq := by funext x; rw [GradientSlabData.constSub_vectorField, D.vectorField_eq]; rfl
  regularLevel k := 1 - D.regularLevel (n + 2 - k)
  regularLevel_strictMonoOn := by
    intro k₁ hk₁ k₂ hk₂ hlt
    simp only [Set.mem_Iic] at hk₁ hk₂
    have := D.regularLevel_lt_regularLevel (show n + 2 - k₂ < n + 2 - k₁ by omega) (by omega)
    show 1 - D.regularLevel (n + 2 - k₁) < 1 - D.regularLevel (n + 2 - k₂)
    linarith
  regularLevel_pos k hk := by have := D.regularLevel_lt_one (n + 2 - k) (by omega); linarith
  regularLevel_lt_one k hk := by have := D.regularLevel_pos (n + 2 - k) (by omega); linarith
  isRegularValue_regularLevel k hk := D.isRegularValue_symmGradientSlabData_one_sub k hk
  regularLevel_mem_Icc k hk := by
    have h := D.regularLevel_mem_Icc (n + 2 - k) (by omega)
    simp only [Set.mem_Icc] at h ⊢
    show 1 - D.gradientSlabData.upper + 2 * D.gradientSlabData.margin ≤ 1 - D.regularLevel (n + 2 - k) ∧ 1 - D.regularLevel (n + 2 - k) ≤ 1 - D.gradientSlabData.lower - 2 * D.gradientSlabData.margin
    constructor <;> linarith [h.1, h.2]
  criticalValue_between_regularLevels z hz := by
    have hz0 := T.mem_criticalSet_of_mem_symm hz
    have hi := T.symm_index z hz
    have hle := T.index_le z hz0
    obtain ⟨h1, h2⟩ := D.criticalValue_between_regularLevels z hz0
    have e1 : n + 2 - T.symm.index z hz = T.index z hz0 + 1 := by omega
    have e2 : n + 2 - (T.symm.index z hz + 1) = T.index z hz0 := by omega
    simp only [NondegenerateHeightFunction.symm_toFun, e1, e2]
    constructor <;> linarith
  criticalValue_lt_of_index_lt z hz z' hz' hlt := by
    have hz0 := T.mem_criticalSet_of_mem_symm hz
    have hz0' := T.mem_criticalSet_of_mem_symm hz'
    have hi := T.symm_index z hz
    have hi' := T.symm_index z' hz'
    have hle := T.index_le z hz0
    have hle' := T.index_le z' hz0'
    have := D.criticalValue_lt_of_index_lt z' hz0' z hz0 (by omega)
    simp only [NondegenerateHeightFunction.symm_toFun]; linarith
  rightSphereDim k := n - k
  index_add_rightSphereDim_succ_eq_finrank k hk := by rw [finrank_euclideanSpace_fin]; omega
  index_succ_add_rightSphereDim_eq_finrank k hk := by rw [finrank_euclideanSpace_fin]; omega
  rightSphereDim_add_index k hk := by omega
  adaptedChart p' := D.symmAdaptedChart p'
  chartRadius p' := D.chartRadius (T.ofSymmCriticalPoint p')
  radiusTolerance p' := D.radiusTolerance (T.ofSymmCriticalPoint p')
  criticalPointBelowLevel_succ {k} p' := by
    have h := (D.criticalPointAboveLevel (T.ofSymmCriticalPoint p')).constSub 1 D.hasNondegenerateCriticalPoints_heightFunction
    have hk := T.index_le_of_symm_criticalPointOfIndex p'
    have e : n + 2 - (k + 1) = n + 1 - k := by omega
    rw [e]; exact h
  criticalPointAboveLevel {k} p' := by
    have h := (D.criticalPointBelowLevel_succ (T.ofSymmCriticalPoint p')).constSub 1 D.hasNondegenerateCriticalPoints_heightFunction
    have hk := T.index_le_of_symm_criticalPointOfIndex p'
    have e : n + 2 - k = n + 1 - k + 1 := by omega
    rw [e]; exact h
  unstableSphereRadii_succ {k} p' := by
    have hk := T.index_le_of_symm_criticalPointOfIndex p'
    have h := (D.stableSphereRadii (T.ofSymmCriticalPoint p')).constSub (Ψ := D.adaptedChart (T.ofSymmCriticalPoint p')) 1 D.hasNondegenerateCriticalPoints_heightFunction
      (by rw [finrank_euclideanSpace_fin]; omega)
    have e : n + 2 - (k + 1) = n + 1 - k := by omega
    rw [e]
    exact (GradientSlabData.AdaptedChart.unstableSphereRadii_castIndex_iff _ _).2 h
  stableSphereRadii {k} p' := by
    have hk := T.index_le_of_symm_criticalPointOfIndex p'
    have h := (D.unstableSphereRadii_succ (T.ofSymmCriticalPoint p')).constSub (Ψ := D.adaptedChart (T.ofSymmCriticalPoint p')) 1 D.hasNondegenerateCriticalPoints_heightFunction
      (by rw [finrank_euclideanSpace_fin]; omega)
    have e : n + 2 - k = n + 1 - k + 1 := by omega
    rw [e]
    exact (GradientSlabData.AdaptedChart.stableSphereRadii_castIndex_iff _ _).2 h
  isTransverse_unstableSphere_stableSphere k hkn p' q' := D.isTransverse_symm_unstableSphere_stableSphere k hkn p' q' _ _ _ _

@[simp] lemma symm_regularLevel (k : ℕ) : D.symm.regularLevel k = 1 - D.regularLevel (n + 2 - k) := rfl
@[simp] lemma symm_rightSphereDim (k : ℕ) : D.symm.rightSphereDim k = n - k := rfl

theorem symm_intersectionMatrix (k : ℕ) (hkn : k ≤ n) (p' : T.symm.CriticalPointOfIndex k) (q' : T.symm.CriticalPointOfIndex (k + 1)) :
    D.symm.intersectionMatrix k hkn p' q' =
      -((-1) ^ (k * (n - k))) * D.intersectionMatrix (n - k) (by omega) (rowCriticalPoint k hkn q') (columnCriticalPoint k hkn p') := by
  have hln : n - k ≤ n := by omega
  have := D.isRegularValue_symmGradientSlabData_one_sub (k + 1) (by omega)
  have := D.isRegularValue_regularLevel_succ hln
  have H := D.self_eq_rightSphereDim_sub k hkn
  change intersectionNumber (standardSphereOrientation (n - k)) (standardSphereOrientation k) (D.symmGradientSlabData.gradientLevelOrientation oW (1 - D.regularLevel (n + 2 - (k + 1))))
      (D.symm.unstableSphere hkn p') (D.symm.stableSphere hkn q') _ = _
  rw [show D.symm.unstableSphere hkn p' = _ from D.symm_unstableSphere_eq k hkn p' _ _,
    show D.symm.stableSphere hkn q' = _ from D.symm_stableSphere_eq k hkn q' _ _,
    UnitSphereReindex.intersectionNumber_comp_homeomorphOfDimEq H _ _ _ _ _ (by omega),
    D.gradientSlabData.intersectionNumber_constSub 1 D.hasNondegenerateCriticalPoints_heightFunction oW (D.symmGradientSlabData_levelSet_eq k hkn) _ _
      (GradientSlabData.CriticalPointAboveLevel.contMDiff_stableSphere _ _ _) (GradientSlabData.CriticalPointBelowLevel.contMDiff_unstableSphere _ _ _),
    intersectionNumber_swap (standardSphereOrientation (D.rightSphereDim (n - k))) (standardSphereOrientation (n - k)) _ _ _ (D.rightSphereDim_add_index (n - k) hln)]
  rw [show D.rightSphereDim (n - k) * (n - k) = k * (n - k) by rw [← H], ← neg_mul]
  rfl

lemma symm_adaptedChart_orientationSign {k : ℕ} (p' : T.symm.CriticalPointOfIndex k) :
    (D.symm.adaptedChart p').orientationSign oW = (-1) ^ ((n + 1 - k) * k) * (D.adaptedChart (T.ofSymmCriticalPoint p')).orientationSign oW := by
  have hk := T.index_le_of_symm_criticalPointOfIndex p'
  change (D.symmAdaptedChart p').orientationSign oW = _
  rw [symmAdaptedChart, orientationSign_castIndex, orientationSign_constSub]
  have e : n + 1 - (n + 1 - k) = k := by omega
  rw [e]

theorem boundaryMatrix_symm (k : ℕ) (hkn : k ≤ n) (p' : T.symm.CriticalPointOfIndex k) (q' : T.symm.CriticalPointOfIndex (k + 1)) :
    D.symm.boundaryMatrix k p' q' =
      ((-1 : ℤˣ) ^ (n - k + 1) : ℤˣ) * ((D.adaptedChart (T.ofSymmCriticalPoint p')).orientationSign oW : ℤ) *
        D.boundaryMatrix (n - k) (rowCriticalPoint k hkn q') (columnCriticalPoint k hkn p') * ((D.adaptedChart (T.ofSymmCriticalPoint q')).orientationSign oW : ℤ) := by
  have hln : n - k ≤ n := by omega
  rw [boundaryMatrix, dif_pos hkn, boundaryMatrix, dif_pos hln, D.symm_intersectionMatrix k hkn p' q', D.symm_adaptedChart_orientationSign,
    D.adaptedChart_orientationSign_congr (show n + 1 - (k + 1) = n - k by omega) (T.ofSymmCriticalPoint q') (rowCriticalPoint k hkn q') rfl]
  have hsq : ((D.adaptedChart (rowCriticalPoint k hkn q')).orientationSign oW : ℤ) * ((D.adaptedChart (rowCriticalPoint k hkn q')).orientationSign oW : ℤ) = 1 := by
    rw [← Units.val_mul, ← sq, Int.units_sq, Units.val_one]
  have e1 : n + 1 - k = n - k + 1 := by omega
  have e2 : n + 1 - (n - k) = k + 1 := by omega
  simp only [degreeSign, e1, e2, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  set m := n - k
  set cP : ℤ := ((D.adaptedChart (T.ofSymmCriticalPoint p')).orientationSign oW : ℤ)
  set cQ : ℤ := ((D.adaptedChart (rowCriticalPoint k hkn q')).orientationSign oW : ℤ)
  set M := D.intersectionMatrix m hln (rowCriticalPoint k hkn q') (columnCriticalPoint k hkn p')
  have hAB : (-1 : ℤ) ^ (k * (m + 1)) * (-1) ^ ((m + 1) * k) = 1 := by
    rw [mul_comm (m + 1) k, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hεL : (-1 : ℤ) ^ (m + 1) * (-1) ^ (m * (k + 1)) = -(-1) ^ (k * m) := by
    have h2 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [← pow_add, show m + 1 + m * (k + 1) = k * m + (2 * m + 1) by ring, pow_add (-1 : ℤ) (k * m) (2 * m + 1), h2, mul_neg_one]
  calc (-1 : ℤ) ^ (k * (m + 1)) * ((-1) ^ ((m + 1) * k) * cP) * (-(-1) ^ (k * m) * M)
      = -((-1 : ℤ) ^ (k * (m + 1)) * (-1) ^ ((m + 1) * k)) * (-1) ^ (k * m) * cP * M := by ring
    _ = ((-1 : ℤ) ^ (m + 1) * (-1) ^ (m * (k + 1))) * cP * M * (cQ * cQ) := by rw [hAB, hεL, hsq]; ring
    _ = (-1) ^ (m + 1) * cP * ((-1) ^ (m * (k + 1)) * cQ * M) * cQ := by ring

theorem boundaryMatrix_symm_of_add_eq (k l : ℕ) (h : k + 1 + l = n + 1) (p' : T.symm.CriticalPointOfIndex k) (q' : T.symm.CriticalPointOfIndex (k + 1)) :
    D.symm.boundaryMatrix k p' q' =
      ((-1 : ℤˣ) ^ (l + 1) : ℤˣ) * ((D.adaptedChart (T.ofSymmCriticalPoint p')).orientationSign oW : ℤ) *
        D.boundaryMatrix l (T.symmCriticalPointOfIndexEquiv (k + 1) l h q') (T.symmCriticalPointOfIndexEquiv k (l + 1) (by omega) p') *
          ((D.adaptedChart (T.ofSymmCriticalPoint q')).orientationSign oW : ℤ) := by
  obtain rfl : l = n - k := by omega
  exact D.boundaryMatrix_symm k (by omega) p' q'

end HandleDecompositionData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
