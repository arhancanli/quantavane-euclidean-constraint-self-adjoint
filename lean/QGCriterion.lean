import Mathlib
/-! The basic criterion for essential self-adjointness, in terms of Mathlib's partially defined operators.
T is densely defined and symmetric on a complex Hilbert space. If (T x, phi) = z (x, phi) for all x in the
domain, z = i or z = -i, has only the solution phi = 0, then the closure of T is self-adjoint. -/
namespace QGCarleman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Densely defined, closable, and the closure is self-adjoint. -/
def EssentiallySelfAdjoint (T : E →ₗ.[ℂ] E) : Prop :=
  Dense (T.domain : Set E) ∧ T.IsClosable ∧ IsSelfAdjoint T.closure

/-- A graph and its closure have the same adjoint. -/
theorem adjoint_topologicalClosure (g : Submodule ℂ (E × E)) :
    g.topologicalClosure.adjoint = g.adjoint := by
  ext x
  rw [Submodule.mem_adjoint_iff, Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    exact h a b (g.le_topologicalClosure hab)
  · intro h a b hab
    have hcl : IsClosed {p : E × E | inner ℂ p.2 x.1 - inner ℂ p.1 x.2 = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub : (g : Set (E × E)) ⊆ {p : E × E | inner ℂ p.2 x.1 - inner ℂ p.1 x.2 = 0} :=
      fun p hp => h p.1 p.2 hp
    exact closure_minimal hsub hcl hab

/-- Main step: without solutions of the two equations the adjoint graph is the closure of the graph. -/
theorem adjoint_le_closure {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T)
    (hp : ∀ φ : E, (∀ x : T.domain, inner ℂ (T x) φ = Complex.I * inner ℂ (x : E) φ) → φ = 0)
    (hm : ∀ φ : E, (∀ x : T.domain, inner ℂ (T x) φ = -Complex.I * inner ℂ (x : E) φ) → φ = 0) :
    T.graph.adjoint ≤ T.graph.topologicalClosure := by
  have hadj : IsClosed (T.graph.adjoint : Set (E × E)) := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hT]
    exact LinearPMap.adjoint_isClosed hT
  have hle : T.graph ≤ T.graph.adjoint := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hT]
    exact LinearPMap.le_graph_of_le (hs.le_adjoint hT)
  -- both graphs as subspaces of the Hilbert space E ⊕ E
  let L : WithLp 2 (E × E) →ₗ[ℂ] E × E := (WithLp.linearEquiv 2 ℂ (E × E)).toLinearMap
  let K : Submodule ℂ (WithLp 2 (E × E)) := T.graph.comap L
  let M : Submodule ℂ (WithLp 2 (E × E)) := T.graph.adjoint.comap L
  have hKM : K.topologicalClosure ≤ M :=
    K.topologicalClosure_minimal (fun u hu => hle hu)
      (hadj.preimage (WithLp.prod_continuous_ofLp 2 E E))
  intro p hpadj
  have hpM : WithLp.toLp 2 p ∈ K.topologicalClosure ⊔ K.topologicalClosureᗮ ⊓ M := by
    rw [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKM]
    exact hpadj
  obtain ⟨k, hk, q, hq, hkq⟩ := Submodule.mem_sup.1 hpM
  have hq1 : q ∈ K.topologicalClosureᗮ := hq.1
  have hq2 : WithLp.ofLp q ∈ T.graph.adjoint := hq.2
  have orth : ∀ x : T.domain, inner ℂ (x : E) (WithLp.ofLp q).1
      + inner ℂ (T x) (WithLp.ofLp q).2 = 0 := fun x => by
    have hu : WithLp.toLp 2 ((x : E), T x) ∈ K.topologicalClosure :=
      K.le_topologicalClosure (show WithLp.toLp 2 ((x : E), T x) ∈ K from T.mem_graph x)
    have h := (Submodule.mem_orthogonal _ _).1 hq1 _ hu
    rw [WithLp.prod_inner_apply] at h
    exact h
  have adj : ∀ x : T.domain, inner ℂ (T x) (WithLp.ofLp q).1
      = inner ℂ (x : E) (WithLp.ofLp q).2 := fun x =>
    sub_eq_zero.1 ((Submodule.mem_adjoint_iff _ _).1 hq2 (x : E) (T x) (T.mem_graph x))
  generalize hy : (WithLp.ofLp q).1 = y at orth adj
  generalize hw : (WithLp.ofLp q).2 = w at orth adj
  have h1 : w - Complex.I • y = 0 := hm _ fun x => by
    simp only [inner_sub_right, inner_smul_right, adj x]
    linear_combination orth x - inner ℂ (x : E) y * Complex.I_mul_I
  have h2 : w = Complex.I • y := sub_eq_zero.1 h1
  have h3 : y = 0 := hp _ fun x => by rw [adj x, h2, inner_smul_right]
  have h4 : w = 0 := by rw [h2, h3, smul_zero]
  have h5 : WithLp.ofLp q = 0 := Prod.ext (hy.trans h3) (hw.trans h4)
  have h6 : WithLp.ofLp k + WithLp.ofLp q = p := congrArg WithLp.ofLp hkq
  have h7 : p = WithLp.ofLp k := by rw [← h6, h5, add_zero]
  rw [h7]
  exact map_mem_closure (s := (K : Set (WithLp 2 (E × E)))) (t := (T.graph : Set (E × E)))
    (WithLp.prod_continuous_ofLp 2 E E) hk (fun u hu => hu)

/-- Basic criterion for essential self-adjointness. -/
theorem criterion {T : E →ₗ.[ℂ] E} (hT : Dense (T.domain : Set E)) (hs : T.IsFormalAdjoint T)
    (hp : ∀ φ : E, (∀ x : T.domain, inner ℂ (T x) φ = Complex.I * inner ℂ (x : E) φ) → φ = 0)
    (hm : ∀ φ : E, (∀ x : T.domain, inner ℂ (T x) φ = -Complex.I * inner ℂ (x : E) φ) → φ = 0) :
    EssentiallySelfAdjoint T := by
  have hle : T ≤ T.adjoint := hs.le_adjoint hT
  have hcl : T.IsClosable := (LinearPMap.adjoint_isClosed hT).isClosable.leIsClosable hle
  have hle' : T.graph.topologicalClosure ≤ T.graph.adjoint := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hT]
    exact T.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hle)
      (LinearPMap.adjoint_isClosed hT)
  have hd : Dense (T.closure.domain : Set E) := hT.mono T.le_closure.1
  refine ⟨hT, hcl, ?_⟩
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, ← hcl.graph_closure_eq_closure_graph,
    adjoint_topologicalClosure]
  exact le_antisymm (adjoint_le_closure hT hs hp hm) hle'

end QGCarleman
