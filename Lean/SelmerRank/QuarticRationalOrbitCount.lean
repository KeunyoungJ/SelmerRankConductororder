import SelmerRank.QuarticGeometricTransport

set_option autoImplicit false
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L

theorem BinaryQuartic.transform_eq_of_projective_eq (f : BinaryQuartic K) (g h : GL (Fin 2) K)
    (he : ProjGenLinGroup.mk g=ProjGenLinGroup.mk h) :
    f.transform g.val=f.transform h.val := by
  obtain ⟨t,ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have he' : (GeneralLinearGroup.scalar (Fin 2) t).val=(t:K)•(1:Matrix (Fin 2) (Fin 2) K) := by
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
    ext i k
    simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply]
  rw [← ht]
  change f.transform g.val=f.transform (g.val*(GeneralLinearGroup.scalar (Fin 2) t).val)
  rw [← BinaryQuartic.transform_mul,he',BinaryQuartic.transform_scalar _ _ t.ne_zero]

theorem quarticTransportPerm_eq_rational_orbit {A B : K} (hn : (trivialQuartic A B).nonsingular)
    (f h : quarticInvariantFiber A B) (he : quarticTransportPerm f=quarticTransportPerm h) :
    ∃ g : GL (Fin 2) K, h.val.transform g.val=f.val := by
  let T := quarticTransport h*(quarticTransport f)⁻¹
  obtain ⟨q,hq⟩ := (projectiveLinear_fixed_iff_range (ProjGenLinGroup.mk T)).mp
    (quarticTransport_transition_fixed hn f h he)
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective q
  rw [ProjGenLinGroup.map_mk] at hq
  refine ⟨g, BinaryQuartic.map_injective j ?_⟩
  change ((h.val.transform g.val).map j)=(f.val.map j)
  rw [BinaryQuartic.map_transform]
  change (h.val.map j).transform (GeneralLinearGroup.map j g).val=f.val.map j
  rw [BinaryQuartic.transform_eq_of_projective_eq _ _ _ hq]
  change (h.val.map j).transform ((quarticTransport h).val*((quarticTransport f)⁻¹).val)=_
  rw [← BinaryQuartic.transform_mul,quarticTransport_spec h,← quarticTransport_spec f,
    BinaryQuartic.transform_mul]
  change (f.val.map j).transform (quarticTransport f*(quarticTransport f)⁻¹).val=_
  rw [mul_inv_cancel]
  exact BinaryQuartic.transform_one _

def quarticRationalOrbitSetoid {A B : K} (P : BinaryQuartic K→Prop) :
    Setoid {f : quarticInvariantFiber A B // P f.val} where
  r f h := ∃ g : GL (Fin 2) K, f.val.val.transform g.val=h.val.val
  iseqv :=
    ⟨fun f=>⟨1,BinaryQuartic.transform_one f.val.val⟩,
      by
        intro f h he
        obtain ⟨g,hg⟩ := he
        refine ⟨g⁻¹,?_⟩
        rw [← hg,BinaryQuartic.transform_mul]
        change f.val.val.transform (g*g⁻¹).val=f.val.val
        rw [mul_inv_cancel]
        exact BinaryQuartic.transform_one _,
      by
        intro f h z hf hh
        obtain ⟨g,hg⟩ := hf
        obtain ⟨t,ht⟩ := hh
        refine ⟨g*t,?_⟩
        change f.val.val.transform (g.val*t.val)=z.val.val
        rw [← BinaryQuartic.transform_mul,hg,ht]⟩

abbrev QuarticRationalOrbitQuotient (A B : K) (P : BinaryQuartic K→Prop) :=
  Quotient (quarticRationalOrbitSetoid (A:=A) (B:=B) P)

theorem quarticRationalOrbit_action_injective {A B : K} (hn : (trivialQuartic A B).nonsingular)
    (P : BinaryQuartic K→Prop) :
    Function.Injective (fun q : QuarticRationalOrbitQuotient A B P=>quarticTransportAction q.out.val) := by
  intro q q' h
  have he : quarticTransportPerm q'.out.val=quarticTransportPerm q.out.val := congrArg Subtype.val h.symm
  obtain ⟨g,hg⟩ := quarticTransportPerm_eq_rational_orbit hn q'.out.val q.out.val he
  rw [← Quotient.out_eq q,← Quotient.out_eq q']
  exact Quotient.sound ⟨g,hg⟩

variable [NumberField K]

/-- Count actual rational orbits of a fixed invariant pair. The remaining
arithmetic assertion is precisely the discriminant support of the finite
Galois action fields for integral quartics. -/
theorem quarticRationalOrbit_count (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (ε : ℝ) (he : 0<ε) :
    ∃ c : ℝ, 0≤c ∧ ∀ (A B : K) (_hn : (trivialQuartic A B).nonsingular)
      (P : BinaryQuartic K→Prop) (M : ℕ), 0<M →
      (∀ f : quarticInvariantFiber A B, P f.val →
        supportedDiscriminant M (quarticTransportAction f).absoluteField) →
      Finite (QuarticRationalOrbitQuotient A B P) ∧
        (Nat.card (QuarticRationalOrbitQuotient A B P):ℝ)≤c*(M:ℝ)^ε := by
  obtain ⟨c,hc,hcount⟩ := bounded_field_count_epsilon C hf (Module.finrank ℚ K*24) ε he
  refine ⟨c*(24^24:ℕ),by positivity,?_⟩
  intro A B hn P M hM hRam
  obtain ⟨hfin,hcard⟩ := canonicalQuarticRoots_card hn
  let : Finite (CanonicalQuarticRoots A B) := hfin
  have hB : Nat.card (Equiv.Perm (CanonicalQuarticRoots A B))≤24 := by rw [Nat.card_perm,hcard]; decide
  obtain ⟨encode,hencode⟩ := finiteGaloisAction_code _ (quarticRationalOrbit_action_injective hn P)
    M 24 hB (fun q=>hRam q.out.val q.out.property)
  obtain ⟨hfields,hbound⟩ := hcount M hM
  obtain ⟨hfq,hcq⟩ := finite_encoded_classes hfields encode hencode
  refine ⟨hfq,?_⟩
  have hcq' : (Nat.card (QuarticRationalOrbitQuotient A B P):ℝ)≤
      ((boundedSupport (Module.finrank ℚ K*24) M).ncard:ℝ)*(24^24:ℕ) := by exact_mod_cast hcq
  exact hcq'.trans ((mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq (by ring))

end SelmerRank
