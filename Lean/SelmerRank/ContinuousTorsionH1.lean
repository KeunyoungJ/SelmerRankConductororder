import SelmerRank.ContinuousQuadraticTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
variable (ρ : G →* AddMonoid.End M) (m : ℕ)

/-- Continuous crossed homomorphisms valued in the m-torsion of a discrete module. -/
def continuousTorsionCocycles : AddSubgroup (G → M) where
  carrier := {c | IsLocallyConstant c ∧ (∀ g, m • c g = 0) ∧
    ∀ g h, c (g*h) = c g + ρ g (c h)}
  zero_mem' := by
    refine ⟨IsLocallyConstant.const _,?_,?_⟩ <;> simp
  add_mem' := by
    rintro a b ⟨ha,hat,hac⟩ ⟨hb,hbt,hbc⟩
    refine ⟨ha.comp₂ hb (· + ·),fun g => ?_,fun g h => ?_⟩
    · simp [hat,hbt]
    · simp only [Pi.add_apply,hac,hbc,map_add]
      abel
  neg_mem' := by
    rintro a ⟨ha,hat,hac⟩
    refine ⟨ha.comp Neg.neg,fun g => ?_,fun g h => ?_⟩
    · simp [hat]
    · simp [hac,add_comm]

variable (hρ : ∀ x : M, IsLocallyConstant (fun g => ρ g x))

/-- The coboundary of an m-torsion point, as a continuous cocycle. -/
def continuousTorsionCoboundary :
    (nsmulAddMonoidHom (α:=M) m).ker →+ continuousTorsionCocycles ρ m where
  toFun P := ⟨fun g => ρ g P-P,by
    have hP : m • (P:M)=0 := P.property
    refine ⟨(hρ P).comp (· - (P:M)),fun g => ?_,fun g h => ?_⟩
    · rw [nsmul_sub,← map_nsmul,hP,map_zero,sub_zero]
    · change ρ (g*h) P - P = _
      rw [map_mul]
      change ρ g (ρ h P) - P = _
      rw [map_sub]
      change ρ g (ρ h (P:M)) - (P:M) = (ρ g (P:M) - (P:M)) +
        (ρ g (ρ h (P:M)) - ρ g (P:M))
      abel⟩
  map_zero' := by ext g; simp
  map_add' P Q := by
    ext g
    change ρ g ((P:M)+Q) - (P+Q:M) = (ρ g P-P)+(ρ g Q-Q)
    rw [map_add]
    abel

def continuousTorsionH1 :=
  continuousTorsionCocycles ρ m ⧸ (continuousTorsionCoboundary ρ m hρ).range

instance : AddCommGroup (continuousTorsionH1 ρ m hρ) :=
  inferInstanceAs (AddCommGroup (continuousTorsionCocycles ρ m ⧸ _))

def continuousTorsionClass : continuousTorsionCocycles ρ m →+ continuousTorsionH1 ρ m hρ :=
  QuotientAddGroup.mk' _

theorem continuousTorsionClass_surjective :
    Function.Surjective (continuousTorsionClass ρ m hρ) :=
  QuotientAddGroup.mk'_surjective _

theorem continuousTorsionClass_coboundary (P : (nsmulAddMonoidHom (α:=M) m).ker) :
    continuousTorsionClass ρ m hρ (continuousTorsionCoboundary ρ m hρ P) = 0 :=
  QuotientAddGroup.eq_zero_iff _ |>.mpr ⟨P,rfl⟩

theorem continuousTorsionClass_eq (a b : continuousTorsionCocycles ρ m)
    (P : (nsmulAddMonoidHom (α:=M) m).ker)
    (h : ∀ g, (a:G→M) g = (b:G→M) g + ρ g P - P) :
    continuousTorsionClass ρ m hρ a = continuousTorsionClass ρ m hρ b := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨P,?_⟩
  ext g
  change ρ g P-P = (a:G→M) g - (b:G→M) g
  rw [h]
  abel

end SelmerRank
