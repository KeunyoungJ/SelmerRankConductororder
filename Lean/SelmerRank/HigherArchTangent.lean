import SelmerRank.HigherArchUnitDet

/-! The determinant and scalar torus directions complement the quotient
coordinates over the integers. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherWeilDerivative
variable {R : Type} [CommRing R]

open QuadricWeilTangent QuadricIntegralChart in
def torusTangentFour (x : Axis 18 → R) : QuadricWeilTangent.Pair R :=
  slice (tangent (x ∘ Sum.inl)) + x (.inr 0) • (Matrix.single 0 0 1,0) + x (.inr 1) • center

open QuadricWeilTangent QuadricIntegralChart in
theorem torus_tangent_four : Function.Surjective (torusTangentFour (R:=R)) := by
  intro z
  let α := dχ z
  let β := mark z
  let e : QuadricWeilTangent.Pair R := (Matrix.single 0 0 1,0)
  let y := z - α • e - β • center
  have hy : mark y = 0 := by
    simp only [y,map_sub,map_smul,mark_center,β,show mark e = 0 from rfl,smul_eq_mul,mul_zero,mul_one,sub_zero,sub_self]
  have hd : dχ y = 0 := by
    simp [dχ,y,e,α,Matrix.trace_smul,trace_center.1,trace_center.2]
  obtain ⟨c,hc⟩ := slice_span y hy hd
  refine ⟨Sum.elim c ![α,β],?_⟩
  change slice (tangent c) + α • e + β • center = z
  rw [tangent,map_sum]
  simp only [map_smul,hc,y]
  abel

open PfaffianWeilTangent PfaffianIntegralChart in
def torusTangentFive (x : Axis 48 → R) : PfaffianWeilTangent.Pair R :=
  slice (tangent (x ∘ Sum.inl)) + x (.inr 0) • (Matrix.single 0 0 1,0) + x (.inr 1) • center

open PfaffianWeilTangent PfaffianIntegralChart in
theorem torus_tangent_five : Function.Surjective (torusTangentFive (R:=R)) := by
  intro z
  let α := dχ z
  let β := mark z
  let e : PfaffianWeilTangent.Pair R := (Matrix.single 0 0 1,0)
  let y := z - α • e - β • center
  have hy : mark y = 0 := by
    simp only [y,map_sub,map_smul,mark_center,β,show mark e = 0 from rfl,smul_eq_mul,mul_zero,mul_one,sub_zero,sub_self]
  have hd : dχ y = 0 := by
    simp [dχ,y,e,α,Matrix.trace_smul,trace_center.1,trace_center.2]
    ring
  obtain ⟨c,hc⟩ := slice_span y hy hd
  refine ⟨Sum.elim c ![α,β],?_⟩
  change slice (tangent c) + α • e + β • center = z
  rw [tangent,map_sum]
  simp only [map_smul,hc,y]
  abel


end SelmerRank.HigherSiegel
