import SelmerRank.QuarticLocalOrbitArrival
import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.QuarticCoefficientTopology

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Set Filter
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

/-- Close integral nonsingular quartics have precisely the same
admissible subset of the actual local PGL group. -/
theorem quarticLocalIntegralArrival_congruent (f h : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (hn : f.nonsingular) (j : ℕ)
    (hj : 2*localNatOrder v (f.integralLift v hf).discInvariant+1≤j)
    (he : f.LocalCongruent v h j) :
    ∀ g : LocalQuarticPGL v,(g • f).IsLocalIntegral v↔(g • h).IsLocalIntegral v := by
  obtain ⟨hnh,hν,_,_⟩ := admissibleQuarticCosets_eq_of_congruent v f h hf hh hn j hj he
  have hj' : 2*localNatOrder v (h.integralLift v hh).discInvariant+1≤j := by rwa [hν]
  have hf' := quarticPrecision_one_way v f h hf hn j hj he
  have hh' := quarticPrecision_one_way v h f hh hnh j hj' (BinaryQuartic.localCongruent_symm v he)
  intro g
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have hga : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←hga,quarticProjective_smul_mk,quarticProjective_smul_mk]
  exact ⟨fun h=> (hf' a.val a.det_ne_zero h).1,fun h=>(hh' a.val a.det_ne_zero h).1⟩

/-- The admissible cosets are canonically identified by retaining the
same projective group element. -/
def quarticLocalAdmissibleCongruentEquiv (f h : BinaryQuartic (LocalField v))
    (H : ∀ g : LocalQuarticPGL v,(g • f).IsLocalIntegral v↔(g • h).IsLocalIntegral v) :
    LocalQuarticAdmissible v f≃LocalQuarticAdmissible v h where
  toFun := Quotient.map (fun g=>⟨g.val,(H g.val).mp g.property⟩) (fun _ _ he=>he)
  invFun := Quotient.map (fun g=>⟨g.val,(H g.val).mpr g.property⟩) (fun _ _ he=>he)
  left_inv := by intro q; induction q using Quotient.inductionOn; rfl
  right_inv := by intro q; induction q using Quotient.inductionOn; rfl

theorem quarticLocalAdmissibleCongruentEquiv_mk (f h : BinaryQuartic (LocalField v))
    (H : ∀ g : LocalQuarticPGL v,(g • f).IsLocalIntegral v↔(g • h).IsLocalIntegral v)
    (g : LocalQuarticPGL v) (hg : (g • f).IsLocalIntegral v) :
    quarticLocalAdmissibleCongruentEquiv v f h H
      (admissibleCosetMk (localQuarticU v) f id (fun x=>x.IsLocalIntegral v) g hg)=
      admissibleCosetMk (localQuarticU v) h id (fun x=>x.IsLocalIntegral v) g ((H g).mp hg) := rfl

/-- For any continuous local coefficient section through an integral
nonsingular model, all admissible PGL elements and coset classes
persist on an open neighborhood of the parameter. -/
theorem quarticLocalAdmissible_persist {Y : Type} [TopologicalSpace Y]
    (q : Y→Fin 5→LocalField v) (hq : Continuous q) (y : Y)
    (hf : (BinaryQuartic.ofCoeffs (q y)).IsLocalIntegral v)
    (hn : (BinaryQuartic.ofCoeffs (q y)).nonsingular) :
    ∃ V : Set Y, IsOpen V ∧ y∈V ∧
      ∀ z∈V,(BinaryQuartic.ofCoeffs (q z)).IsLocalIntegral v ∧
        (BinaryQuartic.ofCoeffs (q z)).nonsingular ∧
        ∀ g : LocalQuarticPGL v,
          (g • BinaryQuartic.ofCoeffs (q y)).IsLocalIntegral v↔
          (g • BinaryQuartic.ofCoeffs (q z)).IsLocalIntegral v := by
  let f := BinaryQuartic.ofCoeffs (q y)
  let j := 2*localNatOrder v (f.integralLift v hf).discInvariant+1
  let V : Set Y := ⋂ i : Fin 5,(fun z=>q z i) ⁻¹'
    {w | localValuation v (w-q y i)≤residueThreshold j}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i=>
    (localValuation_ball_open v j (q y i)).preimage ((continuous_apply i).comp hq)
  have hy : y∈V := by simp [V,residueThreshold]
  refine ⟨V,hV,hy,?_⟩
  intro z hz
  let h := BinaryQuartic.ofCoeffs (q z)
  have hc : f.LocalCongruent v h j := by
    intro i
    have he : localValuation v (q z i-q y i)≤residueThreshold j :=
      Set.mem_iInter.mp hz i
    change localValuation v (f.coeffs i-h.coeffs i)≤_
    rw [show f.coeffs=q y from BinaryQuartic.coeffs_ofCoeffs _,
      show h.coeffs=q z from BinaryQuartic.coeffs_ofCoeffs _,←neg_sub,(localValuation v).map_neg]
    exact he
  have hh : h.IsLocalIntegral v := by
    apply (quarticIntegral_iff_coeffs v _).mpr
    intro i
    have he := (localValuation v).map_sub (f.coeffs i) (f.coeffs i-h.coeffs i)
    rw [sub_sub_cancel] at he
    exact he.trans (max_le ((quarticIntegral_iff_coeffs v _).mp hf i)
      ((hc i).trans (by simp [residueThreshold])))
  obtain ⟨hnh,_,_,_⟩ := admissibleQuarticCosets_eq_of_congruent v f h hf hh hn j le_rfl hc
  exact ⟨hh,hnh,quarticLocalIntegralArrival_congruent v f h hf hh hn j le_rfl hc⟩

end SelmerRank
