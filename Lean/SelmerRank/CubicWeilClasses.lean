import SelmerRank.CubicWeilScalar
import SelmerRank.CubicClassFinite
import SelmerRank.CubicIntegralGroup
import SelmerRank.QuarticArchTopology

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open Matrix NumberField Filter MulOpposite
open scoped Classical MatrixGroups NumberField nonZeroDivisors

namespace SelmerRank.CubicWeilFinite

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def project {F : Type} [Field F] (g : GL (Fin m) F) : (PGL(Fin m,F))ᵐᵒᵖ :=
  op (ProjGenLinGroup.mk g)

omit [NumberField K] in
theorem project_surjective : Function.Surjective (project (m:=m) (F:=K)) := by
  intro g
  obtain ⟨γ,hγ⟩ := ProjGenLinGroup.mk_surjective g.unop
  exact ⟨γ,congrArg op hγ⟩

section Rank2

def base₂ (q : QuarticAdelicClass K) : Ideals 2 K :=
  ![rep (quarticAdelicChosenClass q),1]

def tuple₂ (q : QuarticAdelicClass K) (c : Cl K) : Ideals 2 K :=
  dilate (base₂ q) c

def data₂ (q : QuarticAdelicClass K) : Data 2 K := fun v =>
  ![quarticClassLocalDiagonal (quarticAdelicChosenClass q) v,1]

theorem frame₂ (q : QuarticAdelicClass K) : Frame (base₂ q) (data₂ q) := by
  constructor
  · intro v i
    fin_cases i
    · exact quarticClassLocalDiagonal_value (quarticAdelicChosenClass q) v
    · change localValuation v 1 = WithZero.exp (-FractionalIdeal.count K v 1)
      simp [FractionalIdeal.count_one]
  · filter_upwards [quarticClassLocalDiagonal_cofinite (quarticAdelicChosenClass q)]
      with v h0
    funext i
    fin_cases i <;> simp [data₂,h0.1]

def adelic₂ {A : Ideals 2 K} {s : Data 2 K} (hs : Frame A s) : QuarticFiniteAdeles K :=
  RestrictedProduct.mk (fun v => project (diag (s v))) (by
    filter_upwards [hs.finite] with v hv
    change project (diag (s v)) ∈ localQuarticU v
    rw [hv,show diag (1 : Fin 2 → (LocalField v)ˣ) = 1 from diag_one,project,map_one,op_one]
    exact (localQuarticU v).one_mem)

theorem adelic₂_eq (q : QuarticAdelicClass K) :
    adelic₂ (frame₂ q) = quarticAdelicNormalizedBeta q := by
  apply Subtype.ext
  funext v
  change project (diag (data₂ q v)) =
    project (quarticUpperGL (quarticClassLocalDiagonal (quarticAdelicChosenClass q) v) 0)
  apply congrArg project
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem project_iff₂ {A B : Ideals 2 K} {s t : Data 2 K}
    (hs : Frame A s) (ht : Frame B t) (γ : GL (Fin 2) K) :
    Projective s t γ ↔
      adelic₂ ht * quarticAdelicDiagonal (project γ) * (adelic₂ hs)⁻¹ ∈ quarticAdelicU := by
  change (∀ v, localProjectiveMatrixRel v 1 (relative s t γ v).val) ↔
    ∀ v, project (diag (t v)) * rationalQuarticLocalMap v (project γ) *
      (project (diag (s v)))⁻¹ ∈ localQuarticU v
  refine forall_congr' fun v => ?_
  rw [project,project,project,rationalQuarticLocalMap_mk,← op_inv,← op_mul,← op_mul,
    ← map_inv,← map_mul,← map_mul,← mul_assoc,localQuarticU_mem_mk]
  rfl

/-- Coverage by the normalized projective classes together with scalar ideal classes. -/
theorem cover₂ (A : Ideals 2 K) :
    ∃ (q : QuarticAdelicClass K) (c : Cl K) (g : GL (Fin 2) K), Arrow A (tuple₂ q c) g := by
  obtain ⟨q,u,p,hp⟩ := quarticAdelicNormalizedBeta_cover (adelic₂ (canonical_frame A))
  obtain ⟨γ,rfl⟩ := project_surjective p
  have hh : Projective (canonical A) (data₂ q) γ := by
    rw [project_iff₂ (canonical_frame A) (frame₂ q) γ,adelic₂_eq,hp]
    convert quarticAdelicU.inv_mem u.property using 1
    group
  obtain ⟨c,g,hg,_⟩ := project_lift_plain (canonical_frame A) (frame₂ q) hh
  exact ⟨q,c,g,hg⟩

theorem project₂ {q q' : QuarticAdelicClass K} {c d : Cl K} {γ : GL (Fin 2) K}
    (h : Arrow (tuple₂ q c) (tuple₂ q' d) γ) : q = q' ∧ project γ ∈ quarticBetaGroup q := by
  have hu := (project_iff₂ (frame₂ q) (frame₂ q') γ).mp
    (project_of_arrow (frame₂ q) (frame₂ q') h)
  rw [adelic₂_eq,adelic₂_eq] at hu
  have he : q = q' := by
    symm
    refine quarticAdelicNormalizedBeta_unique _ _ ⟨⟨_,quarticAdelicU.inv_mem hu⟩,project γ,?_⟩
    change quarticAdelicNormalizedBeta q =
      (quarticAdelicNormalizedBeta q' * quarticAdelicDiagonal (project γ) *
        (quarticAdelicNormalizedBeta q)⁻¹)⁻¹ * quarticAdelicNormalizedBeta q' *
          quarticAdelicDiagonal (project γ)
    group
  subst q'
  exact ⟨rfl,hu⟩

theorem lift₂ (q : QuarticAdelicClass K) (c : Cl K)
    (p : (PGL(Fin 2,K))ᵐᵒᵖ) (hp : p ∈ quarticBetaGroup q) :
    ∃ (d : Cl K) (g : GL (Fin 2) K), Arrow (tuple₂ q c) (tuple₂ q d) g ∧
      project g = p := by
  obtain ⟨γ,rfl⟩ := project_surjective p
  have hh : Projective (data₂ q) (data₂ q) γ := by
    rw [project_iff₂ (frame₂ q) (frame₂ q) γ,adelic₂_eq]
    exact hp
  obtain ⟨d,a,ha⟩ := project_lift (frame₂ q) (frame₂ q) hh c
  exact ⟨d,_,ha,by simp [project,ProjGenLinGroup.mk_scalar]⟩

end Rank2

section Rank3

def base₃ (q : CubicAdelicClass K) : Ideals 3 K :=
  ![rep (cubicAdelicChosenClass q).1,rep (cubicAdelicChosenClass q).2,1]

def tuple₃ (q : CubicAdelicClass K) (c : Cl K) : Ideals 3 K :=
  dilate (base₃ q) c

def data₃ (q : CubicAdelicClass K) : Data 3 K := fun v =>
  ![quarticClassLocalDiagonal (cubicAdelicChosenClass q).1 v,quarticClassLocalDiagonal (cubicAdelicChosenClass q).2 v,1]

theorem frame₃ (q : CubicAdelicClass K) : Frame (base₃ q) (data₃ q) := by
  constructor
  · intro v i
    fin_cases i
    · exact quarticClassLocalDiagonal_value (cubicAdelicChosenClass q).1 v
    · exact quarticClassLocalDiagonal_value (cubicAdelicChosenClass q).2 v
    · change localValuation v 1 = WithZero.exp (-FractionalIdeal.count K v 1)
      simp [FractionalIdeal.count_one]
  · filter_upwards [quarticClassLocalDiagonal_cofinite (cubicAdelicChosenClass q).1,
      quarticClassLocalDiagonal_cofinite (cubicAdelicChosenClass q).2]
      with v h0 h1
    funext i
    fin_cases i <;> simp [data₃,h0.1,h1.1]

def adelic₃ {A : Ideals 3 K} {s : Data 3 K} (hs : Frame A s) : CubicFiniteAdeles K :=
  RestrictedProduct.mk (fun v => project (diag (s v))) (by
    filter_upwards [hs.finite] with v hv
    change project (diag (s v)) ∈ localCubicU v
    rw [hv,show diag (1 : Fin 3 → (LocalField v)ˣ) = 1 from diag_one,project,map_one,op_one]
    exact (localCubicU v).one_mem)

theorem adelic₃_eq (q : CubicAdelicClass K) :
    adelic₃ (frame₃ q) = cubicAdelicNormalizedBeta q := by
  apply Subtype.ext
  funext v
  change project (diag (data₃ q v)) =
    project (cubicUpperGL (quarticClassLocalDiagonal (cubicAdelicChosenClass q).1 v) (quarticClassLocalDiagonal (cubicAdelicChosenClass q).2 v) 0 0 0)
  apply congrArg project
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem project_iff₃ {A B : Ideals 3 K} {s t : Data 3 K}
    (hs : Frame A s) (ht : Frame B t) (γ : GL (Fin 3) K) :
    Projective s t γ ↔
      adelic₃ ht * cubicAdelicDiagonal (project γ) * (adelic₃ hs)⁻¹ ∈ cubicAdelicU := by
  change (∀ v, localProjectiveMatrixRel v 1 (relative s t γ v).val) ↔
    ∀ v, project (diag (t v)) * rationalCubicLocalMap v (project γ) *
      (project (diag (s v)))⁻¹ ∈ localCubicU v
  refine forall_congr' fun v => ?_
  rw [project,project,project,rationalCubicLocalMap_mk,← op_inv,← op_mul,← op_mul,
    ← map_inv,← map_mul,← map_mul,← mul_assoc,localCubicU_rel_one]
  rfl

/-- Coverage by the normalized projective classes together with scalar ideal classes. -/
theorem cover₃ (A : Ideals 3 K) :
    ∃ (q : CubicAdelicClass K) (c : Cl K) (g : GL (Fin 3) K), Arrow A (tuple₃ q c) g := by
  obtain ⟨q,u,p,hp⟩ := cubicAdelicNormalizedBeta_cover (adelic₃ (canonical_frame A))
  obtain ⟨γ,rfl⟩ := project_surjective p
  have hh : Projective (canonical A) (data₃ q) γ := by
    rw [project_iff₃ (canonical_frame A) (frame₃ q) γ,adelic₃_eq,hp]
    convert cubicAdelicU.inv_mem u.property using 1
    group
  obtain ⟨c,g,hg,_⟩ := project_lift_plain (canonical_frame A) (frame₃ q) hh
  exact ⟨q,c,g,hg⟩

theorem project₃ {q q' : CubicAdelicClass K} {c d : Cl K} {γ : GL (Fin 3) K}
    (h : Arrow (tuple₃ q c) (tuple₃ q' d) γ) : q = q' ∧ project γ ∈ cubicBetaGroup (cubicAdelicNormalizedBeta q) := by
  have hu := (project_iff₃ (frame₃ q) (frame₃ q') γ).mp
    (project_of_arrow (frame₃ q) (frame₃ q') h)
  rw [adelic₃_eq,adelic₃_eq] at hu
  have he : q = q' := by
    symm
    refine cubicAdelicNormalizedBeta_unique _ _ ⟨⟨_,cubicAdelicU.inv_mem hu⟩,project γ,?_⟩
    change cubicAdelicNormalizedBeta q =
      (cubicAdelicNormalizedBeta q' * cubicAdelicDiagonal (project γ) *
        (cubicAdelicNormalizedBeta q)⁻¹)⁻¹ * cubicAdelicNormalizedBeta q' *
          cubicAdelicDiagonal (project γ)
    group
  subst q'
  exact ⟨rfl,hu⟩

theorem lift₃ (q : CubicAdelicClass K) (c : Cl K)
    (p : (PGL(Fin 3,K))ᵐᵒᵖ) (hp : p ∈ cubicBetaGroup (cubicAdelicNormalizedBeta q)) :
    ∃ (d : Cl K) (g : GL (Fin 3) K), Arrow (tuple₃ q c) (tuple₃ q d) g ∧
      project g = p := by
  obtain ⟨γ,rfl⟩ := project_surjective p
  have hh : Projective (data₃ q) (data₃ q) γ := by
    rw [project_iff₃ (frame₃ q) (frame₃ q) γ,adelic₃_eq]
    exact hp
  obtain ⟨d,a,ha⟩ := project_lift (frame₃ q) (frame₃ q) hh c
  exact ⟨d,_,ha,by simp [project,ProjGenLinGroup.mk_scalar]⟩

end Rank3

end SelmerRank.CubicWeilFinite
