import SelmerRank.HigherPfaffianNodeAdjugate

/-! Transfer the adjugate identities to the entire discriminant hypersurface, including residue characteristic five. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

open MvPolynomial
abbrev NodeRing := Polynomial (SliceRing ℤ)
abbrev NodeField := FractionRing NodeRing

def nodeEmbedding : NodeRing →+* NodeField := algebraMap _ _

theorem node_embedding_injective : Function.Injective nodeEmbedding :=
  IsFractionRing.injective NodeRing NodeField

theorem node_generic_model :
    ∃ (x : Fin 50 → NodeField) (g h : Matrix N N NodeField),
      (∀ i ∈ nodeForbidden, x i = 0) ∧ g.det ≠ 0 ∧
      nodeEmbedding ∘ nodeFamily = pfaffianVectorTransform x g h := by
  refine ⟨nodeEmbedding ∘ nodeSource,(slicePerturbation (nodeLeft nodeDelta)).map nodeEmbedding,
    (slicePerturbation (nodeRight nodeDelta)).map nodeEmbedding,?_,?_,?_⟩
  · intro i hi
    rw [Function.comp_apply,node_source_zero i hi,map_zero]
  · rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact (map_ne_zero_iff nodeEmbedding node_embedding_injective).mpr (slice_perturbation_det _)
  · exact (pfaffianActionVector_map _ _ _ _).trans (pfaffianActionMatrix_field _ _ _)

theorem node_family_disc : pfaffianDiscriminant (nodeEmbedding ∘ nodeFamily) = 0 := by
  obtain ⟨x,g,h,hx,hg,he⟩ := node_generic_model
  rw [he]
  let u := g⁻¹ *ᵥ Pi.single 0 1
  have hu : g *ᵥ u = Pi.single 0 1 := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),one_mulVec]
  have hn : quadraticVec u ≠ 0 := by
    intro hz
    have h0 : u = 0 := by
      funext i
      have hi := congrFun hz (nodeIndex i i)
      rw [node_index] at hi
      exact (mul_self_eq_zero.mp hi)
    rw [h0,mulVec_zero] at hu
    exact (one_ne_zero : (1:NodeField) ≠ 0) (by simpa using (congrFun hu 0).symm)
  have hk := node_source_kernel x hx g h u 1 (by rw [one_smul,hu])
  by_contra hd
  exact hn (eq_zero_of_mulVec_eq_zero hd hk)


theorem node_transfer (x : Fin 50 → F) (hx : pfaffianDiscriminant x = 0)
    (h₂ : (2:F) ≠ 0) (P : SliceRing ℤ)
    (hp : (nodeEmbedding.comp (sliceEval nodeFamily)) P = 0) :
    eval₂Hom (Int.castRingHom F) x P = 0 := by
  obtain ⟨a,b,Δ,ha,hb,hΔ,he⟩ := trace_integral_invariants
  let f := nodeEmbedding.comp (sliceEval nodeFamily)
  have h0 : f Δ = 0 := by
    have hd : f pfaffianDiscriminantPolynomial = 0 := by
      have hg := node_family_disc
      rw [←pfaffianDiscriminantPolynomial_eval,eval_map] at hg
      have he' : f = eval₂Hom (Int.castRingHom NodeField) (nodeEmbedding ∘ nodeFamily) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
        intro i
        simp [f,sliceEval]
      rw [he']
      exact hg
    rw [hΔ,map_mul,show f (C (32:ℤ)) = (32:NodeField) by norm_num [f,sliceEval]] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by norm_num)
  have hd := node_family_dvd P (node_embedding_injective (hp.trans (map_zero _).symm)) Δ hΔ
    (node_embedding_injective (h0.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := hd
  rw [hz,map_mul]
  have h := trace_disc_eval Δ hΔ x
  rw [hx,pfaffianInvariantEval,eval_map] at h
  have hd' : (32:F) ≠ 0 := by
    rw [show (32:F) = 2^5 by norm_num]
    exact pow_ne_zero _ h₂
  have hv : eval₂Hom (Int.castRingHom F) x Δ = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left hd'
  rw [hv,zero_mul]


theorem node_transfer_parameters {ι : Type} (x : Fin 50 → F) (hx : pfaffianDiscriminant x = 0)
    (h₂ : (2:F) ≠ 0) (P : MvPolynomial ι (SliceRing ℤ))
    (hp : ∀ v : ι → NodeField, eval₂Hom (nodeEmbedding.comp (sliceEval nodeFamily)) v P = 0)
    (w : ι → F) : eval₂Hom (eval₂Hom (Int.castRingHom F) x) w P = 0 := by
  let f := nodeEmbedding.comp (sliceEval nodeFamily)
  let g := eval₂Hom (Int.castRingHom F) x
  have he : MvPolynomial.map f P = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [eval_map,map_zero]
    exact hp v
  have hg : MvPolynomial.map g P = 0 := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_map]
    change g (P.coeff m) = 0
    apply node_transfer x hx h₂
    change f (P.coeff m) = 0
    rw [← coeff_map,he]
    rfl
  rw [← show eval w (MvPolynomial.map g P) = eval₂Hom g w P from eval_map _ _ _,hg,map_zero]

abbrev NodeParameters := (N × N) ⊕ (N × N)

theorem node_expression_field (x : Fin 50 → F) (G H : M) (k : Fin 15) (r : N) :
    nodeExpression x G H k r =
      pfaffianDiscriminantMatrix (pfaffianVectorTransform x G H) *ᵥ
        quadraticVec (G.adjugate *ᵥ nodeColumn x k r) := by
  unfold nodeExpression
  rw [pfaffianActionMatrix_field]
  rfl

theorem node_generic_expression (G H : Matrix N N NodeField) (k : Fin 15) (r : N) :
    nodeExpression (nodeEmbedding ∘ nodeFamily) G H k r = 0 := by
  obtain ⟨a,g,b,ha,hg,hy⟩ := node_generic_model
  rw [hy,node_expression_field]
  exact node_column_kernel a ha g b G H hg k r

theorem node_expression_zero (x : Fin 50 → F) (hx : pfaffianDiscriminant x = 0)
    (h₂ : (2:F) ≠ 0) (G H : M) (k : Fin 15) (r : N) :
    nodeExpression x G H k r = 0 := by
  let A := MvPolynomial NodeParameters (SliceRing ℤ)
  let z : Fin 50 → A := fun i => C (MvPolynomial.X i)
  let U : Matrix N N A := Matrix.of fun i j => MvPolynomial.X (.inl (i,j))
  let V : Matrix N N A := Matrix.of fun i j => MvPolynomial.X (.inr (i,j))
  let f := nodeEmbedding.comp (sliceEval nodeFamily)
  let w : NodeParameters → F := Sum.elim (fun p => G p.1 p.2) (fun p => H p.1 p.2)
  funext j
  have hp : ∀ v : NodeParameters → NodeField, eval₂Hom f v (nodeExpression z U V k r j) = 0 := by
    intro v
    have he : eval₂Hom f v ∘ z = nodeEmbedding ∘ nodeFamily := by
      funext i
      simp [z,f,sliceEval]
    have hmap := node_expression_map (eval₂Hom f v) z U V k r
    rw [he, node_generic_expression] at hmap
    exact congrFun hmap j
  have hp' := node_transfer_parameters x hx h₂ (nodeExpression z U V k r j) hp w
  let β := eval₂Hom (eval₂Hom (Int.castRingHom F) x) w
  have he : β ∘ z = x := by funext i; simp [β,z]
  have hU : U.map β = G := by ext a b; simp [U,β,w]
  have hV : V.map β = H := by ext a b; simp [V,β,w]
  have h' := node_expression_map β z U V k r
  rw [he,hU,hV] at h'
  exact (congrFun h' j).symm.trans hp'

end SelmerRank.HigherRecord
