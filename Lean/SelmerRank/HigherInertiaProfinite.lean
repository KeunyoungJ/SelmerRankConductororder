import Mathlib.RingTheory.Invariant.Profinite

/-! Profinite variant of the inertia restriction argument of
Mathlib.RingTheory.Invariant.Basic, using the profinite transitivity and
residue automorphism theorems. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Ideal MulAction
open scoped Classical Pointwise
namespace SelmerRank.HigherRecord
variable {R S G G' : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
  (f : G →* G') (H : Subgroup G) [Algebra.IsInvariant R S H]
  (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]
  [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [IsTopologicalGroup H] [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul H S]

theorem inertia_stabilizer_lift (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    stabilizer G' p ≤ (stabilizer G q).map f := by
  replace hf_ker (h : H) : f h = 1 := hf_ker h.2
  have : SMulCommClass H R S := ⟨fun h x y ↦ by simp [Algebra.smul_def, H.smul_def, ← hf, hf_ker]⟩
  intro g hg
  obtain ⟨g,rfl⟩ := hf_surj g
  have h : (g • q).under R = q.under R := by
    ext x
    rw [mem_under,mem_pointwise_smul_iff_inv_smul_mem,←hf,←mem_under,←over_def q p,
      map_inv,←mem_pointwise_smul_iff_inv_smul_mem,hg]
  obtain ⟨g',hg'⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G:=H) (g • q) q h
  exact ⟨g' * g, by simpa [mul_smul,eq_comm], by simp [hf_ker]⟩

theorem inertia_lift_profinite (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    p.inertia G' ≤ (q.inertia G).map f := by
  have h_stab := inertia_stabilizer_lift f H p q hf_surj hf_ker hf
  replace hf_ker (h : H) : f h = 1 := hf_ker h.2
  have : SMulCommClass H R S := ⟨fun h x y ↦ by simp [Algebra.smul_def,H.smul_def,←hf,hf_ker]⟩
  intro g hg
  obtain ⟨g,rfl⟩ : ∃ g' : stabilizer G q, f g' = g := by
    simpa using h_stab (p.inertia_le_stabilizer hg)
  let φ : (S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q) :=
    { __ := Ideal.Quotient.stabilizerHom q (q.under ℤ) G g
      commutes' x := by
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
        specialize hg x
        rw [Submodule.mem_toAddSubgroup,over_def q p,mem_under,map_sub,hf,←Ideal.Quotient.eq] at hg
        simpa }
  obtain ⟨g',hg'⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G:=H) p q φ
  let v : stabilizer G q := ⟨g',g'.2⟩⁻¹ * g
  refine ⟨v,?_,by simp [v,hf_ker]⟩
  rw [SetLike.mem_coe,coe_mem_inertia,←Ideal.Quotient.ker_stabilizerHom q (q.under ℤ) G,
    MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  rw [AlgEquiv.ext_iff] at hg' ⊢
  assumption

end SelmerRank.HigherRecord
