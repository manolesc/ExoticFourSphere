import FourManifoldQuotient.CellHolonomy.Holonomy
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UnitInterval

open Set unitInterval

namespace FourManifoldQuotient

namespace Holonomy
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] (H : Holonomy X G)

theorem toFun_eq_of_coe_eq {a b a' b' : X} (γ : Path a b) (γ' : Path a' b') (h : (γ : I → X) = γ') :
    H.toFun γ = H.toFun γ' := by
  have ha : a = a' := by rw [← γ.source, ← γ'.source, h]
  have hb : b = b' := by rw [← γ.target, ← γ'.target, h]
  subst ha hb
  have : γ = γ' := Path.ext h
  rw [this]

theorem toFun_cast {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    H.toFun (γ.cast ha hb) = H.toFun γ := H.toFun_eq_of_coe_eq _ _ rfl

theorem toFun_refl (a : X) : H.toFun (Path.refl a) = 1 := by
  have h1 : H.toFun ((Path.refl a).trans (Path.refl a)) = H.toFun (Path.refl a) :=
    H.eq_of_homotopic ⟨Path.Homotopy.reflTrans _⟩
  rw [H.map_trans] at h1
  simpa using h1

theorem toFun_symm {a b : X} (γ : Path a b) : H.toFun γ.symm = (H.toFun γ)⁻¹ := by
  have h1 : H.toFun (Path.refl a) = H.toFun (γ.trans γ.symm) :=
    H.eq_of_homotopic ⟨Path.Homotopy.reflTransSymm _⟩
  rw [H.map_trans, H.toFun_refl] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem toFun_subpath_eq_mul {a b : X} (γ : Path a b) (s t u : I) :
    H.toFun (γ.subpath s u) = H.toFun (γ.subpath s t) * H.toFun (γ.subpath t u) := by
  rw [← H.map_trans, H.eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ s t u⟩]

theorem toFun_eq_of_factor_homotopic (f : C(Z, X)) {z w : Z} (α β : Path z w) (hαβ : α.Homotopic β)
    {a b : X} (γ δ : Path a b) (hγ : ∀ t, γ t = f (α t)) (hδ : ∀ t, δ t = f (β t)) :
    H.toFun γ = H.toFun δ := by
  rw [H.toFun_eq_of_coe_eq γ (α.map f.continuous) (funext hγ), H.toFun_eq_of_coe_eq δ (β.map f.continuous) (funext hδ)]
  exact H.eq_of_homotopic (hαβ.map f)

theorem toFun_eq_of_factor_simplyConnected [SimplyConnectedSpace Z] (f : C(Z, X)) (α β : C(I, Z))
    (h0 : α 0 = β 0) (h1 : α 1 = β 1) {a b : X} (γ δ : Path a b)
    (hγ : ∀ t, γ t = f (α t)) (hδ : ∀ t, δ t = f (β t)) : H.toFun γ = H.toFun δ := by
  let α' : Path (α 0) (α 1) := ⟨α, rfl, rfl⟩
  let β' : Path (α 0) (α 1) := ⟨β, h0.symm, h1.symm⟩
  exact H.toFun_eq_of_factor_homotopic f α' β' (SimplyConnectedSpace.paths_homotopic _ _) γ δ hγ hδ

theorem toFun_eq_of_factor_starConvex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {x : E} (hS : StarConvex ℝ x S) (f : C(S, X)) (α β : C(I, S))
    (h0 : α 0 = β 0) (h1 : α 1 = β 1) {a b : X} (γ δ : Path a b)
    (hγ : ∀ t, γ t = f (α t)) (hδ : ∀ t, δ t = f (β t)) : H.toFun γ = H.toFun δ := by
  have : ContractibleSpace S := hS.contractibleSpace ⟨_, (α 0).2⟩
  exact H.toFun_eq_of_factor_simplyConnected f α β h0 h1 γ δ hγ hδ

theorem toFun_eq_of_factor_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) (f : C(S, X)) (α β : C(I, S))
    (h0 : α 0 = β 0) (h1 : α 1 = β 1) {a b : X} (γ δ : Path a b)
    (hγ : ∀ t, γ t = f (α t)) (hδ : ∀ t, δ t = f (β t)) : H.toFun γ = H.toFun δ :=
  H.toFun_eq_of_factor_starConvex (hS.starConvex (α 0).2) f α β h0 h1 γ δ hγ hδ

instance instContractibleSpaceUnitInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

def horizontalPath (y : I) : Path ((0 : I), y) (1, y) where
  toFun x := (x, y)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

def verticalPath (x : I) : Path (x, (0 : I)) (x, 1) where
  toFun y := (x, y)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

theorem toFun_mul_eq_of_square (F : C(I × I, X)) {p q r s : X} (bottom : Path p q) (right : Path q s)
    (left : Path p r) (top : Path r s) (hbot : ∀ x, bottom x = F (x, 0)) (hright : ∀ t, right t = F (1, t))
    (hleft : ∀ t, left t = F (0, t)) (htop : ∀ x, top x = F (x, 1)) :
    H.toFun bottom * H.toFun right = H.toFun left * H.toFun top := by
  calc H.toFun bottom * H.toFun right
      = H.toFun ((horizontalPath 0).map F.continuous) * H.toFun ((verticalPath 1).map F.continuous) := by
        rw [H.toFun_eq_of_coe_eq bottom ((horizontalPath 0).map F.continuous) (funext hbot),
          H.toFun_eq_of_coe_eq right ((verticalPath 1).map F.continuous) (funext hright)]
    _ = H.toFun (((horizontalPath 0).trans (verticalPath 1)).map F.continuous) := by rw [Path.map_trans, H.map_trans]
    _ = H.toFun (((verticalPath 0).trans (horizontalPath 1)).map F.continuous) :=
        H.eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map F)
    _ = H.toFun ((verticalPath 0).map F.continuous) * H.toFun ((horizontalPath 1).map F.continuous) := by
        rw [Path.map_trans, H.map_trans]
    _ = H.toFun left * H.toFun top := by
        rw [H.toFun_eq_of_coe_eq left ((verticalPath 0).map F.continuous) (funext hleft),
          H.toFun_eq_of_coe_eq top ((horizontalPath 1).map F.continuous) (funext htop)]

theorem toFun_mem_of_isOpen_cover {ι : Type*} (W : ι → Set X) (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ x, ∃ i, x ∈ W i)
    (K : Submonoid G) (hK : ∀ i {p q : X} (γ : Path p q), (∀ t, γ t ∈ W i) → H.toFun γ ∈ K)
    {a b : X} (γ : Path a b) : H.toFun γ ∈ K := by
  obtain ⟨t, ht0, ht, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' W i) (fun i => (hWo i).preimage γ.continuous)
    (fun x _ => mem_iUnion.mpr (hcov (γ x)))
  have key : ∀ k, H.toFun (γ.subpath 0 (t k)) ∈ K := by
    intro k
    induction k with
    | zero => rw [ht0, Path.subpath_self, H.toFun_refl]; exact K.one_mem
    | succ k ih =>
      rw [H.toFun_subpath_eq_mul γ 0 (t k) (t (k + 1))]
      refine K.mul_mem ih ?_
      obtain ⟨i, hi⟩ := hsub k
      refine hK i _ fun s => ?_
      have hs : (γ.subpath (t k) (t (k + 1))) s ∈ range (γ.subpath (t k) (t (k + 1))) :=
        mem_range_self s
      rw [Path.range_subpath_of_le _ _ _ (ht (Nat.le_succ k))] at hs
      obtain ⟨u, hu, hu'⟩ := hs
      rw [← hu']
      exact hi hu
  have := key n
  rw [hn n le_rfl, Path.subpath_zero_one, H.toFun_cast] at this
  exact this

end Holonomy

end FourManifoldQuotient
