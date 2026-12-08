import ReconstructionPair

open Finset BigOperators
open ReconstructionPair ReconstructionIncidence ReconstructionArithmetic ReconstructionSaturation
open L14Incidences (degree covers loads)
namespace ReconstructionGeometry
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def row (B : J → Finset X) (x : X) : Finset J := univ.filter (fun j => x∈B j)

@[simp] theorem mem_row (B : J → Finset X) (x : X) (j : J) : j∈row B x ↔ x∈B j := by simp [row]

theorem common_as_inter (B : J → Finset X) (a b : X) :
    common B a b=(row B a∩row B b).card := by
  unfold common
  congr 1
  ext j
  simp

theorem private_labels (q : ℕ) (B : J → Finset X) {a b : X}
    (hda : degree B a=q+1) (hdb : degree B b=q+1) (hS : common B a b=q) :
    ∃ p x : J, p≠x ∧ p∉row B a∩row B b ∧ x∉row B a∩row B b ∧
        row B a=insert p (row B a∩row B b) ∧ row B b=insert x (row B a∩row B b) := by
  let S := row B a∩row B b
  rw [common_as_inter] at hS
  have ha := card_sdiff_of_subset (show S⊆row B a from inter_subset_left)
  have hb := card_sdiff_of_subset (show S⊆row B b from inter_subset_right)
  have A : (row B a).card=q+1 := hda
  have B' : (row B b).card=q+1 := hdb
  change S.card=q at hS
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (row B a \ S).card=1 by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (row B b \ S).card=1 by omega)
  have hpa : p∈row B a \ S := by simp [hp]
  have hxb : x∈row B b \ S := by simp [hx]
  refine ⟨p,x,?_,(mem_sdiff.mp hpa).2,(mem_sdiff.mp hxb).2,?_,?_⟩
  · intro he
    subst x
    exact (mem_sdiff.mp hpa).2 (mem_inter.mpr ⟨(mem_sdiff.mp hpa).1,(mem_sdiff.mp hxb).1⟩)
  · change row B a=insert p S
    calc
      row B a = (row B a \ S) ∪ S := (sdiff_union_of_subset inter_subset_left).symm
      _ = insert p S := by simp [hp]
  · change row B b=insert x S
    calc
      row B b = (row B b \ S) ∪ S := (sdiff_union_of_subset inter_subset_right).symm
      _ = insert x S := by simp [hx]

/-- Every third low is assigned to a unique common label; it uses both
    special supports there and avoids both private labels. -/
theorem ordinary_unique_class (q : ℕ) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x) (P : Finset X) {j0 : J} {a b z : X} {p x : J}
    (hab : a≠b) (hza : z≠a) (hzb : z≠b) (hzP : z∈P)
    (hP : ∀ y∈P,degree B y=q+1) (hda : degree B a=q+1) (hdb : degree B b=q+1)
    (hA : (B j0).card=q+2) (ha : a∈B j0) (hb : b∈B j0)
    (hca : common B a b=q) (hwa : w a=(q:ℚ)) (hwb : w b=(q:ℚ))
    (hpair : ∀ j∈repeatColumns B j0,B j0∩B j={a,b})
    (hp : p∉row B a∩row B b) (hx : x∉row B a∩row B b)
    (hpa : row B a=insert p (row B a∩row B b))
    (hxb : row B b=insert x (row B a∩row B b))
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    (row B z∩(row B a∩row B b)).card=1 ∧ p∉row B z ∧ x∉row B z := by
  have e : ∃ j∈row B a∩row B b, j∈row B z := by
    by_cases hz : z∈B j0
    · exact ⟨j0,by simp [ha,hb],by simp [hz]⟩
    · have hsmall : degree B z<(B j0).card := by rw [hP z hzP,hA]; omega
      obtain ⟨j,hj,hzj⟩ := exterior_in_repeat B hc j0 z hz hsmall
      have hia : a∈B j0∩B j := by simp [hpair j hj]
      have hib : b∈B j0∩B j := by simp [hpair j hj]
      refine ⟨j,?_,by simpa using hzj⟩
      simp [(mem_inter.mp hia).2,(mem_inter.mp hib).2]
  obtain ⟨j,hj,hzj⟩ := e
  have r1 := no_third_repeat q B hc w hw hab hza hzb hca hda hwa hwb hload hN
  have hcb : common B b a=q := by rw [common_symm B b a,hca]
  have r2 := no_third_repeat q B hc w hw hab.symm hzb hza hcb hdb hwb hwa hload hN
  have he : row B z∩(row B a∩row B b)={j} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hzj,hj⟩)
    · have hs : row B z∩(row B a∩row B b)⊆row B a∩row B z := by
        intro k hk
        obtain ⟨hkz,hkab⟩ := mem_inter.mp hk
        exact mem_inter.mpr ⟨(mem_inter.mp hkab).1,hkz⟩
      simpa [← common_as_inter,r1] using card_le_card hs
  refine ⟨by simp [he],?_,?_⟩
  · intro hz
    have Hpa : p∈row B a := by rw [hpa]; simp
    have hc2 := common_two B (show p≠j by rintro rfl; exact hp hj)
      ((mem_row B a j).mp (mem_inter.mp hj).1) ((mem_row B z j).mp hzj)
      ((mem_row B a p).mp Hpa) ((mem_row B z p).mp hz)
    omega
  · intro hz
    have Hxb : x∈row B b := by rw [hxb]; simp
    have hc2 := common_two B (show x≠j by rintro rfl; exact hx hj)
      ((mem_row B b j).mp (mem_inter.mp hj).2) ((mem_row B z j).mp hzj)
      ((mem_row B b x).mp Hxb) ((mem_row B z x).mp hz)
    omega

#print axioms private_labels
#print axioms ordinary_unique_class
end ReconstructionGeometry
