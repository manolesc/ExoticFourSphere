import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyCompression

open scoped unitInterval Topology Topology.Homotopy
open Set

noncomputable section

universe u v w

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

section

variable {Z : Type u} [TopologicalSpace Z] {C : Set Z}

def RelativeGenLoop.ofPath {c₀ c₁ : Z} (γ : Path c₀ c₁) (h₀ : c₀ ∈ C) : RelativeGenLoop 0 Z C c₁ :=
  ⟨⟨fun y => γ (y 0), γ.continuous.comp (continuous_apply 0)⟩,
    fun y hy => by
      change γ (y 0) ∈ C
      rw [show y 0 = 0 from hy, γ.source]; exact h₀,
    fun y hy => by
      change γ (y 0) = c₁
      rcases hy with hy | ⟨i, _⟩
      · rw [show y 0 = 1 from hy, γ.target]
      · exact i.elim0⟩

theorem isWeakHomotopyEquiv_subsetInclusion_of_relativeHomotopyGroup_trivial (hj : ∀ z : Z, ∃ c ∈ C, Joined z c)
    (ht : ∀ (n : ℕ) (c : Z) (hc : c ∈ C) (b : RelativeHomotopyGroup n Z C c hc), b = ⟦GenLoop.const⟧) :
    IsWeakHomotopyEquiv (subsetInclusion C) := by
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    intro hab
    obtain ⟨γ⟩ : Joined (a : Z) b := Quotient.exact hab
    obtain ⟨g, hgC, ⟨H⟩⟩ := (RelativeHomotopyGroup.mk_eq_const_iff_exists_homotopicRel (hx := b.2)
      (RelativeGenLoop.ofPath γ a.2)).1 (ht 0 b b.2 _)
    have h0 : g (fun _ => 0) = a := by
      have := H.eq_snd 0 (show (fun _ : Fin 1 => (0 : I)) ∈ Cube.boundary (Fin 1) from ⟨0, Or.inl rfl⟩)
      rw [← this, H.eq_fst 0 (show (fun _ : Fin 1 => (0 : I)) ∈ Cube.boundary (Fin 1) from ⟨0, Or.inl rfl⟩)]
      exact γ.source
    have h1 : g (fun _ => 1) = b := by
      have := H.eq_snd 0 (show (fun _ : Fin 1 => (1 : I)) ∈ Cube.boundary (Fin 1) from ⟨0, Or.inr rfl⟩)
      rw [← this, H.eq_fst 0 (show (fun _ : Fin 1 => (1 : I)) ∈ Cube.boundary (Fin 1) from ⟨0, Or.inr rfl⟩)]
      exact γ.target
    apply Quotient.sound
    exact ⟨{ toFun := fun t => ⟨g (fun _ => t), hgC _⟩, continuous_toFun := (by fun_prop),
             source' := Subtype.ext h0, target' := Subtype.ext h1 }⟩
  · exact fun q => by
      induction q using Quotient.inductionOn with | h z => ?_
      obtain ⟨c, hc, hj⟩ := hj z
      exact ⟨Quotient.mk _ ⟨c, hc⟩, Quotient.sound hj.symm⟩
  · have hx : (x : Z) ∈ C := x.2
    have hker := RelativeHomotopyGroup.ker_inclusionHom_eq_range_boundaryHom (n := n) (hx := hx)
    change Function.Injective (RelativeHomotopyGroup.inclusionHom (n := n) hx)
    rw [injective_iff_map_eq_one]
    intro a ha
    have : a ∈ (RelativeHomotopyGroup.inclusionHom (n := n) hx).ker := ha
    rw [hker] at this
    obtain ⟨b, rfl⟩ := this
    rw [ht (n + 1) x hx b, ← RelativeHomotopyGroup.mk_const, ← RelativeHomotopyGroup.one_def]
    exact map_one (RelativeHomotopyGroup.boundaryHom : RelativeHomotopyGroup (n + 1) Z C x hx →* _)
  · intro a
    have hx : (x : Z) ∈ C := x.2
    obtain ⟨c, hc⟩ := (RelativeHomotopyGroup.absoluteToRelative_eq_const_iff_exists_inclusionMap_eq (hx := hx) a).1 (ht n x hx _)
    exact ⟨c, hc⟩

end

section

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

theorem IsWeakHomotopyEquiv.of_homotopic {f g : C(X, Y)} (hf : IsWeakHomotopyEquiv f) (h : f.Homotopic g) :
    IsWeakHomotopyEquiv g :=
  IsWeakHomotopyEquiv.of_homotopy h.some hf

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
