import SelmerRank.CubicWindowPlace

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open scoped Classical NumberField MatrixGroups Topology Pointwise

namespace SelmerRank.CubicPoint
open CubicSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K]

def cubicSmallWindow (K : Type) [Field K] [NumberField K] (d : ℝ) : Set (CubicArchGroup K) :=
  Set.pi Set.univ (fun v : InfinitePlace K => cubicWindowPlace v.Completion d)

theorem cubicSmallWindow_inv (d : ℝ) : (cubicSmallWindow K d)⁻¹ = cubicSmallWindow K d := by
  have h (g : CubicArchGroup K) (hg : g ∈ cubicSmallWindow K d) : g⁻¹ ∈ cubicSmallWindow K d :=
    fun v hv => cubicWindowPlace_inv (hg v hv)
  ext g
  exact ⟨fun hg => inv_inv g ▸ h g⁻¹ hg,fun hg => h g hg⟩

theorem cubicSmallWindow_mem_nhds (d : ℝ) (hd : 0 < d) :
    cubicSmallWindow K d ∈ 𝓝 (1 : CubicArchGroup K) :=
  set_pi_mem_nhds Set.finite_univ (fun _ _ => cubicWindowPlace_nhds d hd)

theorem cubicSmallWindow_compact (d : ℝ)
    (hd : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    IsCompact (cubicSmallWindow K d) := by
  apply isCompact_univ_pi
  intro v
  let : NontriviallyNormedField v.Completion := {
    toNormedField := inferInstance
    non_trivial := ⟨2,by rw [quarticArchWindow_norm_two]; norm_num⟩ }
  let : ProperSpace v.Completion := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  exact cubicWindowPlace_compact d (hd v)

abbrev CubicWindowWitness (K : Type) [Field K] := CubicWindowMatrix K × CubicWindowMatrix K

def cubicWindowGraph (d : ℝ) (r f : InfinitePlace K → Fin 10 → ℂ)
    (w : CubicWindowWitness K) : Prop :=
  ∀ v : InfinitePlace K,
    let M := w.1 v
    let N := w.2 v
    cubicWindowPair d M N ∧ M.det ≠ 0 ∧ N.det ≠ 0 ∧
    (v.IsReal → ∀ i j, (M i j).im = 0 ∧ (N i j).im = 0) ∧
    ∀ i, M.det * f v i = ∑ j, cubicActionMatrix M i j * r v j

theorem cubicWindowPair_map {F : Type} [NormedField F] (φ : F →+* ℂ) (hφ : Isometry φ)
    (d : ℝ) (M N : Mat3 F) :
    cubicWindowPair d (M.map φ) (N.map φ) ↔ cubicWindowPair d M N := by
  have hb (A : Mat3 F) : cubicWindowBox d (A.map φ) ↔ cubicWindowBox d A := by
    have he (i j : Fin 3) : (1 : Mat3 ℂ) i j = φ ((1 : Mat3 F) i j) := by simp [Matrix.one_apply]
    simp only [cubicWindowBox,Matrix.map_apply,he,←map_one φ,φ.injective.eq_iff,←map_sub,
      hφ.norm_map_of_map_zero (map_zero φ)]
  have he (A B : Mat3 F) : A.map φ * B.map φ = (A.map φ * B.map φ) 2 2 • (1 : Mat3 ℂ) ↔
      A*B = (A*B) 2 2 • (1 : Mat3 F) := by
    rw [←Matrix.map_mul]
    have he' : ((A*B) 2 2 • (1 : Mat3 F)).map φ = φ ((A*B) 2 2) • (1 : Mat3 ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [Matrix.map_apply,←he']
    exact ⟨fun h => Matrix.ext fun i j => φ.injective (congrFun (congrFun h i) j),congrArg (fun X : Mat3 F => X.map φ)⟩
  simp only [cubicWindowPair,hb,he]

theorem cubicWindowGraph_iff (d : ℝ) (r f : ArchSpace K) :
    (∃ w, cubicWindowGraph d (cubicArchCoeffs r) (cubicArchCoeffs f) w) ↔
      ∃ g ∈ cubicSmallWindow K d, f = archAct g r := by
  constructor
  · rintro ⟨w,hw⟩
    have h (v : InfinitePlace K) : ∃ g ∈ cubicWindowPlace v.Completion d, f v = act g (r v) := by
      let φ := Completion.extensionEmbedding v
      obtain ⟨hp,hM,hN,hR,he⟩ := hw v
      choose m hM' using fun i j => (archWindow_extensionEmbedding_range v (w.1 v i j)).mpr
        (fun hv => (hR hv i j).1)
      choose n hN' using fun i j => (archWindow_extensionEmbedding_range v (w.2 v i j)).mpr
        (fun hv => (hR hv i j).2)
      let M := Matrix.of m
      let N := Matrix.of n
      have h₁ : M.map φ = w.1 v := Matrix.ext hM'
      have h₂ : N.map φ = w.2 v := Matrix.ext hN'
      rw [←h₁,←h₂] at hp
      rw [←h₁] at hM
      rw [←h₂] at hN
      rw [←h₁] at he
      have hdet (A : Mat3 v.Completion) : (A.map φ).det = φ A.det := (RingHom.map_det φ A).symm
      have hA : (M : Mat3 v.Completion).det ≠ 0 := fun h => hM (by rw [hdet,h,map_zero])
      have hB : (N : Mat3 v.Completion).det ≠ 0 := fun h => hN (by rw [hdet,h,map_zero])
      let G := GeneralLinearGroup.mkOfDetNeZero M hA
      refine ⟨op (ProjGenLinGroup.mk G),⟨G,GeneralLinearGroup.mkOfDetNeZero N hB,
        (cubicWindowPair_map φ (Completion.isometry_extensionEmbedding v) d M N).mp hp,rfl⟩,?_⟩
      rw [act_mk]
      apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
      funext i
      rw [transform_coordinates]
      symm
      apply (inv_mul_eq_iff_eq_mul₀ hA).mpr
      apply φ.injective
      rw [map_mul,←hdet]
      simp only [Matrix.mulVec,dotProduct,map_sum,map_mul]
      rw [←cubicActionMatrix_map] at he
      exact (he i).symm
    choose g hg he using h
    exact ⟨g,fun v _ => hg v,funext he⟩
  · rintro ⟨g,hg,rfl⟩
    choose M N hp he using fun v => hg v (Set.mem_univ v)
    refine ⟨(fun v => (M v).val.map (Completion.extensionEmbedding v),
      fun v => (N v).val.map (Completion.extensionEmbedding v)),?_⟩
    intro v
    let φ := Completion.extensionEmbedding v
    refine ⟨(cubicWindowPair_map φ (Completion.isometry_extensionEmbedding v) _ _ _).mpr (hp v),
      ?_,?_,?_,?_⟩
    · exact (RingHom.map_det φ (M v).val).symm ▸ (map_ne_zero φ).mpr (M v).det_ne_zero
    · exact (RingHom.map_det φ (N v).val).symm ▸ (map_ne_zero φ).mpr (N v).det_ne_zero
    · exact fun hv i j => ⟨(archWindow_extensionEmbedding_range v _).mp ⟨_,rfl⟩ hv,
        (archWindow_extensionEmbedding_range v _).mp ⟨_,rfl⟩ hv⟩
    · intro i
      rw [cubicArchCoeffs,archAct,he,act_mk,transform_coordinates]
      dsimp only
      rw [show ((M v).val.map (Completion.extensionEmbedding v)).det = (Completion.extensionEmbedding v) (M v).val.det from (RingHom.map_det _ _).symm]
      simp only [map_mul,←cubicActionMatrix_map,Matrix.map_apply,cubicArchCoeffs,
        Matrix.mulVec,dotProduct,map_sum]
      rw [←mul_assoc,←map_mul,mul_inv_cancel₀ (M v).det_ne_zero,map_one,one_mul]

end SelmerRank.CubicPoint
