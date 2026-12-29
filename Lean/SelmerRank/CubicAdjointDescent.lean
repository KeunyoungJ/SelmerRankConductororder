import SelmerRank.CubicAbsoluteDescent
import SelmerRank.CubicSplit

/-! Adjoint descent for a locally constant PGL₃ cocycle. An absolute
fixed basis descends to a matrix basis at every place where the
cocycle splits. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section

open Matrix Filter Module
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.CubicAdjointDescent
open CubicRational (gal)
open CubicAbsoluteDescent

abbrev Mat (F : Type) := Matrix (Fin 3) (Fin 3) F

section Adjoint
variable {F E : Type} [Field F] [Field E]

def conjMat (g : GL (Fin 3) F) (X : Mat F) : Mat F := g.val * X * (g⁻¹).val

def adj (g : PGL(Fin 3,F)) (X : Mat F) : Mat F :=
  conjMat (ProjGenLinGroup.mk_surjective g).choose X

theorem conjMat_mul (g h : GL (Fin 3) F) (X : Mat F) :
    conjMat (g*h) X = conjMat g (conjMat h X) := by
  simp only [conjMat,_root_.mul_inv_rev,Units.val_mul,mul_assoc]

theorem adj_mk (g : GL (Fin 3) F) (X : Mat F) :
    adj (ProjGenLinGroup.mk g) X = conjMat g X := by
  let h := (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk g)).choose
  have he : ProjGenLinGroup.mk h = ProjGenLinGroup.mk g :=
    (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk g)).choose_spec
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have hs (v : Fˣ) : (GeneralLinearGroup.scalar (Fin 3) v).val = (v:F) • (1:Mat F) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  change conjMat h X = conjMat g X
  rw [←hu,conjMat_mul]
  congr 1
  rw [conjMat,←map_inv,hs,hs,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_smul,Units.inv_mul,one_smul]

theorem adj_mul (g h : PGL(Fin 3,F)) (X : Mat F) :
    adj (g*h) X = adj g (adj h X) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨h,rfl⟩ := ProjGenLinGroup.mk_surjective h
  rw [←map_mul,adj_mk,adj_mk,adj_mk,conjMat_mul]

@[simp] theorem adj_one (X : Mat F) : adj 1 X = X := by
  rw [←map_one (ProjGenLinGroup.mk (n:=Fin 3) (R:=F)),adj_mk]
  simp [conjMat]

theorem adj_injective (g : PGL(Fin 3,F)) : Function.Injective (adj g) := by
  apply Function.LeftInverse.injective (g:=adj g⁻¹)
  intro X
  rw [←adj_mul,inv_mul_cancel,adj_one]

theorem adj_add (g : PGL(Fin 3,F)) (X Y : Mat F) : adj g (X+Y) = adj g X + adj g Y := by
  simp only [adj,conjMat,mul_add,add_mul]

theorem adj_smul (g : PGL(Fin 3,F)) (r : F) (X : Mat F) : adj g (r • X) = r • adj g X := by
  simp only [adj,conjMat,mul_smul_comm,smul_mul_assoc]

theorem adj_prod (g : PGL(Fin 3,F)) (X Y : Mat F) : adj g (X*Y) = adj g X * adj g Y := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [adj_mk,adj_mk,adj_mk]
  simp only [conjMat,mul_assoc,Units.inv_mul_cancel_left]

@[simp] theorem adj_zero (g : PGL(Fin 3,F)) : adj g 0 = 0 := by simp [adj,conjMat]

@[simp] theorem adj_id (g : PGL(Fin 3,F)) : adj g 1 = 1 := by simp [adj,conjMat]

def adjLinear (g : PGL(Fin 3,F)) : Mat F →ₗ[F] Mat F where
  toFun := adj g
  map_add' := adj_add g
  map_smul' := adj_smul g

theorem adj_map (φ : F →+* E) (g : PGL(Fin 3,F)) (X : Mat F) :
    (adj g X).map φ = adj (ProjGenLinGroup.map φ g) (X.map φ) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [ProjGenLinGroup.map_mk,adj_mk,adj_mk,conjMat,conjMat,←map_inv,
    Matrix.map_mul,Matrix.map_mul]
  rfl

theorem map_smul (φ : F →+* E) (r : F) (X : Mat F) :
    (r • X).map φ = φ r • X.map φ := by
  ext i j
  exact map_mul φ r (X i j)

end Adjoint

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)

def Fixed (a : Γ → G) (X : Mat Ω) : Prop :=
  ∀ σ : Γ, adj (a σ) (X.map σ.toRingHom) = X

theorem map_lc (X : Mat Ω) :
    IsLocallyConstant (fun σ : Γ => X.map σ.toRingHom) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ i j, τ (X i j) = σ (X i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (galoisEval_locallyConstant (X i j)).eventually_eq σ
  exact h.mono fun _ ht => Matrix.ext ht

def adjAction (a : Γ → G) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) : Action K (Mat Ω) where
  act σ X := adj (a σ) (X.map σ.toRingHom)
  one X := by
    have h1 : a 1 = 1 := by
      have h := ha 1 1
      rw [one_mul,CubicRational.gal_one] at h
      exact mul_left_cancel (h.symm.trans (mul_one (a 1)).symm)
    rw [h1,adj_one]
    rfl
  mul σ τ X := by
    rw [ha,adj_mul,adj_map]
    rfl
  add σ X Y := by
    rw [Matrix.map_add _ (map_add σ.toRingHom),adj_add]
  smul σ r X := by
    rw [map_smul,adj_smul]
    rfl
  lc X := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hl.eventually_eq σ,(map_lc X).eventually_eq σ] with τ h h'
    rw [h,h']

theorem fixed_span [CharZero K] (a : Γ → G) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) :
    Submodule.span Ω {X | Fixed a X} = ⊤ := (adjAction a hl ha).fixed_span

theorem dim (F : Type) [Field F] : Module.finrank F (Mat F) = 9 := by
  simp [Mat,Module.finrank_matrix]

theorem fixed_basis [CharZero K] (a : Γ → G) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) :
    ∃ B : Basis (Fin 9) Ω (Mat Ω), ∀ j, Fixed a (B j) := by
  let S := {X | Fixed a X}
  have hs : Submodule.span Ω S = ⊤ := fixed_span a hl ha
  let b := Basis.ofSpan hs.ge
  let : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card (linearIndepOn_empty Ω id |>.extend (Set.empty_subset S)) = 9 := by
    rw [← Module.finrank_eq_card_basis b,dim]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex e,?_⟩
  intro j
  have hb : b (e.symm j) ∈ S := Basis.ofSpan_subset hs.ge ⟨_,rfl⟩
  simpa [S] using hb

section BaseChange
variable {F E : Type} [Field F] [Field E]

def ij : Fin 9 ≃ Fin 3 × Fin 3 := Fintype.equivOfCardEq (by simp)

def columns (B : Fin 9 → Mat F) : Matrix (Fin 9) (Fin 9) F :=
  Matrix.of fun i j => B j (ij i).1 (ij i).2

theorem columns_mulVec (B : Fin 9 → Mat F) (c : Fin 9 → F) (i : Fin 9) :
    (columns B *ᵥ c) i = (∑ j, c j • B j) (ij i).1 (ij i).2 := by
  simp [columns,Matrix.mulVec,dotProduct,Matrix.sum_apply,mul_comm]

theorem independent_iff (B : Fin 9 → Mat F) :
    LinearIndependent F B ↔ (columns B).det ≠ 0 := by
  rw [Fintype.linearIndependent_iff,ne_eq,← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h
    rintro ⟨c,hc,he⟩
    have hz : (∑ j, c j • B j) = 0 := by
      ext i k
      have h' := congrFun he (ij.symm (i,k))
      simpa [columns_mulVec] using h'
    exact hc (funext (h c hz))
  · intro h c hc
    have hz : c = 0 := by
      by_contra hn
      refine h ⟨c,hn,?_⟩
      funext i
      rw [columns_mulVec,hc]
      rfl
    exact fun i => congrFun hz i

theorem independent_map_iff (φ : F →+* E) (B : Fin 9 → Mat F) :
    LinearIndependent E (fun j => (B j).map φ) ↔ LinearIndependent F B := by
  rw [independent_iff,independent_iff]
  change (φ.mapMatrix (columns B)).det ≠ 0 ↔ _
  rw [←φ.map_det,map_ne_zero]

theorem independent_adj (φ : F →+* E) (g : PGL(Fin 3,E)) (B : Basis (Fin 9) F (Mat F)) :
    LinearIndependent E (fun j => adj g ((B j).map φ)) :=
  ((independent_map_iff φ B).mpr B.linearIndependent).map' (adjLinear g)
    (LinearMap.ker_eq_bot.mpr (adj_injective g))

end BaseChange

section Local
variable {M : Type} [Field M] [Algebra K M] [CharZero M]
local notation "Λ" => AlgebraicClosure M
local notation "Δ" => GaloisAut M

omit [CharZero M] in
theorem map_restrict (i : Ω →ₐ[K] Λ) (σ : Δ) (X : Mat Ω) :
    (X.map i.toRingHom).map σ.toRingHom = (X.map (restriction i σ).toRingHom).map i.toRingHom := by
  ext j k
  exact (restriction_commutes i σ _).symm

omit [CharZero M] in
theorem map_fixed (i : Ω →ₐ[K] Λ) (a : Γ → G) (g : PGL(Fin 3,Λ))
    (hg : ∀ σ : Δ, g⁻¹ * gal σ g = ProjGenLinGroup.map i.toRingHom (a (restriction i σ)))
    {X : Mat Ω} (hX : Fixed a X) (σ : Δ) :
    (adj g (X.map i.toRingHom)).map σ.toRingHom = adj g (X.map i.toRingHom) := by
  rw [adj_map,map_restrict]
  have he : gal σ g = g * ProjGenLinGroup.map i.toRingHom (a (restriction i σ)) :=
    inv_mul_eq_iff_eq_mul.mp (hg σ)
  rw [←show gal σ g = ProjGenLinGroup.map σ.toRingHom g from rfl,he,adj_mul,
    ←adj_map,hX]

theorem local_matrix (i : Ω →ₐ[K] Λ) (a : Γ → G) (g : PGL(Fin 3,Λ))
    (hg : ∀ σ : Δ, g⁻¹ * gal σ g = ProjGenLinGroup.map i.toRingHom (a (restriction i σ)))
    {X : Mat Ω} (hX : Fixed a X) :
    ∃ Y : Mat M, Y.map (algebraMap M Λ) = adj g (X.map i.toRingHom) := by
  let Z := adj g (X.map i.toRingHom)
  have hz (j k : Fin 3) : ∃ y : M, algebraMap M Λ y = Z j k := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact congrArg (fun P : Mat Λ => P j k) (map_fixed i a g hg hX σ)
  choose y hy using hz
  exact ⟨Matrix.of y,Matrix.ext hy⟩

theorem local_basis (i : Ω →ₐ[K] Λ) (a : Γ → G) (g : PGL(Fin 3,Λ))
    (hg : ∀ σ : Δ, g⁻¹ * gal σ g = ProjGenLinGroup.map i.toRingHom (a (restriction i σ)))
    (B : Basis (Fin 9) Ω (Mat Ω)) (hB : ∀ j, Fixed a (B j)) :
    ∃ Y : Basis (Fin 9) M (Mat M),
      ∀ j, (Y j).map (algebraMap M Λ) = adj g ((B j).map i.toRingHom) := by
  choose Y hY using fun j => local_matrix i a g hg (hB j)
  have hi : LinearIndependent M Y := by
    rw [←independent_map_iff (algebraMap M Λ)]
    simp_rw [hY]
    exact independent_adj i.toRingHom g B
  have hc : Fintype.card (Fin 9) = Module.finrank M (Mat M) := by rw [dim,Fintype.card_fin]
  refine ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank hc).ge,?_⟩
  intro j
  simpa using hY j

end Local

section Coordinates
variable {F E : Type} [Field F] [Field E]

def combine (B : Fin 9 → Mat E) (φ : F →+* E) (c : Fin 9 → F) : Mat E :=
  ∑ j, φ (c j) • B j

theorem combine_map (B : Fin 9 → Mat F) (φ : F →+* E) (c : Fin 9 → F) :
    (∑ j, c j • B j : Mat F).map φ = combine (fun j => (B j).map φ) φ c := by
  ext i k
  simp [combine, Matrix.sum_apply]

theorem adj_combine (B : Fin 9 → Mat E) (φ : F →+* E) (c : Fin 9 → F) (g : PGL(Fin 3,E)) :
    adj g (combine B φ c) = combine (fun j => adj g (B j)) φ c := by
  change adjLinear g (∑ j, φ (c j) • B j) = _
  rw [map_sum]
  simp only [LinearMap.map_smul,combine]
  rfl

theorem fixed_combine (a : Γ → G) (B : Fin 9 → Mat Ω) (hB : ∀ j, Fixed a (B j))
    (c : Fin 9 → K) : Fixed a (combine B (algebraMap K Ω) c) := by
  intro σ
  rw [combine,combine_map,adj_combine]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [hB j σ]
  exact congrArg (fun r : Ω => r • B j) (σ.commutes (c j))

variable {M : Type} [Field M] [Algebra K M]
local notation "Λ" => AlgebraicClosure M

theorem local_combine (i : Ω →ₐ[K] Λ) (g : PGL(Fin 3,Λ))
    (B : Fin 9 → Mat Ω) (Y : Fin 9 → Mat M)
    (hY : ∀ j, (Y j).map (algebraMap M Λ) = adj g ((B j).map i.toRingHom)) (c : Fin 9 → K) :
    (combine Y (algebraMap K M) c).map (algebraMap M Λ) =
      adj g ((combine B (algebraMap K Ω) c).map i.toRingHom) := by
  rw [combine,combine,combine_map,combine_map,adj_combine]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [hY j]
  apply congrArg (fun r : Λ => r • adj g ((B j).map i.toRingHom))
  exact (IsScalarTower.algebraMap_apply K M Λ (c j)).symm.trans (i.commutes (c j)).symm

end Coordinates

section Characteristic

theorem charpoly_adj {F : Type} [Field F] (g : PGL(Fin 3,F)) (X : Mat F) :
    (adj g X).charpoly = X.charpoly := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [adj_mk,conjMat,Matrix.charpoly_mul_comm,←mul_assoc,Units.inv_mul,one_mul]

theorem fixed_charpoly [CharZero K] {a : Γ → G} {X : Mat Ω} (hX : Fixed a X) :
    ∃ p : Polynomial K, p.Monic ∧ p.natDegree = 3 ∧
      p.map (algebraMap K Ω) = X.charpoly := by
  have hm : X.charpoly ∈ Polynomial.lifts (algebraMap K Ω) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he := congrArg Matrix.charpoly (hX σ)
    rw [charpoly_adj,Matrix.charpoly_map] at he
    exact (Polynomial.coeff_map σ.toRingHom n).symm.trans
      (congrArg (fun f : Polynomial Ω => f.coeff n) he)
  obtain ⟨p,hp⟩ := hm
  change p.map (algebraMap K Ω) = X.charpoly at hp
  refine ⟨p,?_,?_,hp⟩
  · apply Polynomial.monic_of_injective (algebraMap K Ω).injective
    rw [hp]
    exact Matrix.charpoly_monic _
  · rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap K Ω).injective p,
      hp, Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]

theorem local_charpoly {M : Type} [Field M] [Algebra K M]
    (i : Ω →ₐ[K] AlgebraicClosure M) (g : PGL(Fin 3,AlgebraicClosure M))
    {X : Mat Ω} {Y : Mat M} {p : Polynomial K}
    (hp : p.map (algebraMap K Ω) = X.charpoly)
    (he : Y.map (algebraMap M (AlgebraicClosure M)) = adj g (X.map i.toRingHom)) :
    p.map (algebraMap K M) = Y.charpoly := by
  have hm := congrArg Matrix.charpoly he
  rw [Matrix.charpoly_map,charpoly_adj,Matrix.charpoly_map,←hp,
    Polynomial.map_map] at hm
  have hi : i.toRingHom.comp (algebraMap K Ω) =
      (algebraMap M (AlgebraicClosure M)).comp (algebraMap K M) := by
    ext r
    exact (i.commutes r).trans (IsScalarTower.algebraMap_apply K M (AlgebraicClosure M) r)
  rw [hi,←Polynomial.map_map] at hm
  exact Polynomial.map_injective _ (algebraMap M (AlgebraicClosure M)).injective hm.symm

end Characteristic

end SelmerRank.CubicAdjointDescent
