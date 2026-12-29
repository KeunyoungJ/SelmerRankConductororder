import SelmerRank.CubicShiftLine
import SelmerRank.CubicLocalNorm
import SelmerRank.CubicPlaceExtend
import SelmerRank.CubicThreeUnramified
import SelmerRank.CubicEigenplaces
import SelmerRank.CubicLevelThreeWeil

/-! From the local splitting of the projective cocycle to the cyclic norm
equation at every finite prime of the even fixed field. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix NumberField
open scoped Classical MatrixGroups NumberField SelmerRank.CubicPermutation
namespace SelmerRank.CubicSplitNorm
open CubicPermutation CubicShift CubicEigenframe CubicAdjointDescent
open CubicDescent CubicCoordinate
open CubicRational (gal)

variable {K M : Type} [Field K] [Field M] [Algebra K M]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)
local notation "Λ" => AlgebraicClosure M
local notation "Δ" => GaloisAut M
local notation "D" => GL (Fin 3) Λ

variable {a : GaloisAut K → PGL(Fin 3,AlgebraicClosure K)}
    {X : Mat (AlgebraicClosure K)} {p : Polynomial K}
    (F : Frame a X p) (S : Shift F)

theorem map_conj (i : Ω →ₐ[K] Λ) (A : GL (Fin 3) Ω) (B : Mat Ω) :
    (conjMat A B).map i.toRingHom =
      conjMat (GeneralLinearGroup.map i.toRingHom A) (B.map i.toRingHom) := by
  simp only [conjMat,Matrix.map_mul,← map_inv]
  rfl

theorem map_shift (i : Ω →ₐ[K] Λ) (w : Fin 3 → Ω) :
    (weightedShift w).map i.toRingHom = weightedShift (fun j => i (w j)) := by
  rw [weightedShift_explicit,weightedShift_explicit]
  ext j k
  fin_cases j <;> fin_cases k <;> simp

theorem project (i : Ω →ₐ[K] Λ) (g : PGL(Fin 3,Λ))
    (hg : ∀ τ : Δ, g⁻¹ * gal τ g = ProjGenLinGroup.map i.toRingHom (a (restriction i τ)))
    (τ : Δ) (B : Mat Ω) :
    (adj g (B.map i.toRingHom)).map τ.toRingHom =
      adj g ((adj (a (restriction i τ)) (B.map (restriction i τ).toRingHom)).map i.toRingHom) := by
  rw [adj_map,map_restrict]
  have he : gal τ g = g * ProjGenLinGroup.map i.toRingHom (a (restriction i τ)) :=
    inv_mul_eq_iff_eq_mul.mp (hg τ)
  rw [←show gal τ g = ProjGenLinGroup.map τ.toRingHom g from rfl,he,adj_mul,←adj_map]

theorem local_coordinates [Infinite M] (i : Ω →ₐ[K] Λ) (hs : SplitAt i a)
    (h : ∀ τ : Δ, restriction i τ ∈ H F.ρ) :
    ∃ u : Fin 3 → Λ, (∏ j, u j) = i S.t.val ∧
      ∀ (τ : Δ) (r : Fin 3), F.ρ (restriction i τ) = rot ^ r.val →
        ∀ j, τ (u j) = u (j+r) := by
  obtain ⟨g,hg⟩ := hs
  obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective g
  let A := B * GeneralLinearGroup.map i.toRingHom F.U
  let P (j : Fin 3) := adj (ProjGenLinGroup.mk B) ((F.E j).map i.toRingHom)
  let Z := adj (ProjGenLinGroup.mk B) (S.Y.map i.toRingHom)
  have hp (j : Fin 3) : P j = conjMat A (Matrix.single j j 1) := by
    unfold P Frame.E A
    rw [adj_mk,map_conj,conjMat_mul,Matrix.map_single,map_one]
  have hy : S.Y = conjMat F.U (weightedShift fun j => (S.w j : Ω)) := by
    rw [weightedShift,←S.matrix]
    simp [conjMat,mul_assoc]
  have hZ : Z = conjMat A (weightedShift fun j => i (S.w j)) := by
    unfold Z A
    rw [adj_mk,hy,map_conj,conjMat_mul,map_shift]
  obtain ⟨x,hx⟩ := nonzero_coordinates (algebraMap M Λ) A⁻¹
  let z := fun j => algebraMap M Λ (x j)
  obtain ⟨u,hu,hr⟩ := ratio A (fun j => i (S.w j)) z hx
  refine ⟨u,?_,?_⟩
  · rw [hu,← map_prod,S.prod]
  · intro τ r he
    apply equivariance τ.toRingHom r P Z z u
    · intro j
      exact τ.commutes _
    · unfold Z
      rw [project i _ hg τ,S.fixed _ (h τ)]
    · intro j
      unfold P
      rw [project i _ hg τ,F.E_perm,he,CubicShiftLine.rot_pow]
    · simpa only [hp,hZ] using hr

section Finite
variable [NumberField K] [NumberField ↥(E F.ρ)] [Normal K (L F.ρ)]
    [IsGalois ↥(E F.ρ) ↥(L F.ρ)]

theorem local_norm (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ))
    (hl : LocallySplit a) (s : Γ) (hr : F.ρ s = rot)
    (b : Module.Basis (Fin 3) ↥(E F.ρ) ↥(L F.ρ)) (v : FinitePrime ↥(E F.ρ)) :
    ∃ u, CubicTameNorm.normAt b (algebraMap ↥(E F.ρ) (LocalField v)) u =
      algebraMap ↥(E F.ρ) (LocalField v) S.t.val := by
  obtain ⟨i,hi,hs⟩ := CubicPlaceExtend.split_at (E F.ρ) v a ha hl
  have h (τ : GaloisAut (LocalField v)) : restriction i τ ∈ H F.ρ := by
    rw [←(E_data F.ρ F.ρ_lc).1,IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => CubicPlaceExtend.restriction_fixed (E F.ρ) v i hi τ ⟨x,hx⟩
  obtain ⟨u,hu,he⟩ := local_coordinates F S i hs h
  let j : L F.ρ →ₐ[↥(E F.ρ)] AlgebraicClosure (LocalField v) :=
    { toRingHom := i.toRingHom.comp (L F.ρ).val
      commutes' := fun x => by
        change i ((algebraMap ↥(E F.ρ) ↥(L F.ρ) x : L F.ρ) : Ω) = _
        rw [algebraMap_coe,hi] }
  apply CubicLocalNorm.descent (auto F.ρ s (H_rot F.ρ hr))
    (auto_ne_one F.ρ F.ρ_lc s _ hr) b j u S.t.val (hu.trans (hi _))
  intro τ
  obtain ⟨r,hρ,hm⟩ := restrict_eq_auto_pow F.ρ s (H_rot F.ρ hr) hr _ (h τ)
  refine ⟨r,?_,he τ r hρ⟩
  intro y
  exact (restriction_commutes i τ y.val).symm.trans (congrArg i (hm y))

end Finite

variable [NumberField K]

theorem global_split (hBW : BarroeroWidmerInput) (a : Γ → G)
    (hl : IsLocallyConstant a) (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ))
    (hs : LocallySplit a) : CubicProjectiveDescent.Trivial a := by
  obtain ⟨X,p,⟨F⟩,hk⟩ := CubicEigenplaces.exists_frame a hl ha (fun v _ => hs.1 v)
  rcases stable_or_shift F hl ha with h | ⟨⟨s,hr⟩,⟨S⟩⟩
  · exact CubicProjectiveDescent.trivial_of_line a hl ha h
  let : FiniteDimensional K ↥(E F.ρ) := (E_data F.ρ F.ρ_lc).2.1
  let : NumberField ↥(E F.ρ) := NumberField.of_module_finite K ↥(E F.ρ)
  let : FiniteDimensional K ↥(L F.ρ) := (L_data F.ρ F.ρ_lc).2.1
  let : NumberField ↥(L F.ρ) := NumberField.of_module_finite K ↥(L F.ρ)
  let : IsGalois K ↥(L F.ρ) := (L_data F.ρ F.ρ_lc).2.2.1
  let : IsGalois ↥(E F.ρ) ↥(L F.ρ) := galois_L F.ρ F.ρ_lc
  let b : Module.Basis (Fin 3) ↥(E F.ρ) ↥(L F.ρ) :=
    (Module.finBasis ↥(E F.ρ) ↥(L F.ρ)).reindex
      (finCongr (degree_L F.ρ F.ρ_lc hr))
  obtain ⟨x,hx⟩ := CubicThreeUnramified.norm_of_kernel F.ρ F.ρ_lc s hr
    (fun v hv => F.local_ker _ (hk v hv)) hBW b S.t
    (local_norm F S ha hs s hr b)
  exact CubicShiftLine.from_norm F S hl ha s hr x hx

theorem selmer_split (hBW : BarroeroWidmerInput) (q : Pair K) : CubicPoint.CubicSelmerSplit q := by
  intro c _ hs
  exact global_split hBW _ (projectiveCocycle_lc _ c) (projectiveCocycle_mul _ c) hs

end SelmerRank.CubicSplitNorm
