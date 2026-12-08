import ReconstructionClasses

open Finset BigOperators
open ReconstructionPair ReconstructionAnchor ReconstructionGeometry ReconstructionIncidence
open ReconstructionArithmetic ReconstructionSaturation ReconstructionModel ReconstructionClosure ReconstructionClasses
open L14Incidences (degree covers loads row_bound)
namespace ReconstructionCounting
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem incidence_card (B : J → Finset X) (T : Finset X) (E : Finset J) :
    (∑ j∈E, (T∩B j).card)=∑ z∈T,(row B z∩E).card := by
  have H : ∀ j∈E,(T∩B j).card=∑ z∈T, if z∈B j then (1:ℕ) else 0 := by
    intro j _
    simp [sum_ite_mem]
  rw [sum_congr rfl H,sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have K : E.filter (fun j => z∈B j)=row B z∩E := by
    ext j
    simp [and_comm]
  rw [K]
  rfl

theorem count_tail (B : J → Finset X) (z : X) (E : Finset J) (m n : ℕ)
    (hdeg : degree B z=m+n) (hf : (row B z \ E).card=m) :
    (row B z∩E).card=n := by
  have H := card_sdiff_add_card_inter (row B z) E
  change _=degree B z at H
  omega

theorem exterior_card (q : ℕ) (S : Finset J) (p x : J)
    (hJ : Fintype.card J=q*q+q+2) (hS : S.card=q)
    (hpx : p≠x) (hp : p∉S) (hx : x∉S) :
    ((univ : Finset J) \ insert p (insert x S)).card=q*q := by
  have hpxS : p∉insert x S := by simp [hpx,hp]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hJ,
    card_insert_of_notMem hpxS,card_insert_of_notMem hx,hS]
  omega

theorem capped_class (q : ℕ) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ z,0<w z) (A : Finset X) (E : Finset J) (j : J)
    (hjE : j∉E)
    (hA : A.card=q) (hE : E.card=q*q)
    (ha : ∀ z∈A,z∈B j ∧ degree B z=q+1 ∧ w z=lowCap (q:ℚ) ∧ (row B z∩E).card=q)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    ∀ k∈E,(A∩B k).card=1 := by
  let W := A.biUnion (fun z => row B z∩E)
  have D : ((A:Finset X):Set X).PairwiseDisjoint (fun z => row B z∩E) := by
    intro z hz y hy hne
    change Disjoint (row B z∩E) (row B y∩E)
    rw [disjoint_left]
    intro k hzk hyk
    have H := no_repeat_of_capped q B hc w hw hne.symm (ha z hz).2.1 (ha z hz).2.2.1 hload hN
    have C := common_two B (show k≠j by rintro rfl; exact hjE (mem_inter.mp hzk).2)
      (ha z hz).1 (ha y hy).1
      ((mem_row B z k).mp (mem_inter.mp hzk).1) ((mem_row B y k).mp (mem_inter.mp hyk).1)
    omega
  have heq : W=E := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hk
      exact (mem_inter.mp hz).2
    · change E.card≤(A.biUnion (fun z => row B z∩E)).card
      rw [hE,card_biUnion D,sum_congr rfl (fun z hz => (ha z hz).2.2.2),sum_const,nsmul_eq_mul,hA]
      rfl
  intro k hk
  have Hk : k∈W := heq.symm ▸ hk
  obtain ⟨z,hz,hkz⟩ := mem_biUnion.mp Hk
  have hz0 : z∈A∩B k := mem_inter.mpr ⟨hz,(mem_row B z k).mp (mem_inter.mp hkz).1⟩
  apply card_eq_one.mpr
  refine ⟨z,?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    by_cases H : y=z
    · simp [H]
    · have hh := D (mem_inter.mp hy).1 hz H
      change Disjoint (row B y∩E) (row B z∩E) at hh
      exact False.elim ((disjoint_left.mp hh)
        (mem_inter.mpr ⟨(mem_row B y k).mpr (mem_inter.mp hy).2,hk⟩) hkz)
  · simpa using card_pos.mpr ⟨z,hz0⟩

theorem tight_weights_of_card (q : ℕ) (w : X → ℚ) (A : Finset X)
    (hA : A.card=q) (hm : mass w A=(q:ℚ)*lowCap (q:ℚ))
    (hw : ∀ z∈A,w z≤lowCap (q:ℚ)) :
    ∀ z∈A,w z=lowCap (q:ℚ) := by
  have eq : (∑ z∈A,w z)=∑ _z∈A,lowCap (q:ℚ) := by
    rw [sum_const,nsmul_eq_mul,hA]
    exact hm
  exact (sum_eq_sum_iff_of_le hw).mp eq

theorem high_cap (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ z,0≤w z) {z : X} (hd : degree B z=q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    w z≤2*lowCap (q:ℚ) := by
  have H := row_bound B hc w hw _ hload z
  rw [hd,hN] at H
  push_cast at H
  rw [show (q:ℚ)+2-1=(q:ℚ)+1 by ring] at H
  have I : ((q:ℚ)+2)*blockCap (q:ℚ)-totalMass (q:ℚ)=4*(q:ℚ)*(q:ℚ) := by ring
  have J : ((q:ℚ)+1)*(2*lowCap (q:ℚ))-4*(q:ℚ)*(q:ℚ)=2*(q:ℚ)-2 := by ring
  have hq' : (2:ℚ)≤(q:ℚ) := by exact_mod_cast hq
  have F : ((q:ℚ)+1)*w z≤((q:ℚ)+1)*(2*lowCap (q:ℚ)) := by linarith
  exact le_of_mul_le_mul_left F (by linarith)

theorem ordinary_tail (q : ℕ) (B : J → Finset X) {S : Finset J} {p x : J} {z : X}
    (hd : degree B z=q+1) (hS : (row B z∩S).card=1)
    (hp : p∉row B z) (hx : x∉row B z) :
    (row B z∩(univ \ insert p (insert x S))).card=q := by
  apply count_tail B z _ 1 q
  · rw [hd]; omega
  · have H : row B z \ (univ \ insert p (insert x S))=row B z∩S := by
      ext k
      by_cases he : k∈row B z
      · have hp' : k≠p := fun h => hp (h ▸ he)
        have hx' : k≠x := fun h => hx (h ▸ he)
        simp [he,hp',hx']
      · simp [he]
    rw [H,hS]

theorem high_tail (q : ℕ) (B : J → Finset X) {S : Finset J} {p x : J} {z : X}
    (hd : degree B z=q+2) (hS : Disjoint (row B z) S)
    (hp : p∈row B z) (hx : x∈row B z) (hpx : p≠x) :
    (row B z∩(univ \ insert p (insert x S))).card=q := by
  apply count_tail B z _ 2 q
  · rw [hd]; omega
  · have H : row B z \ (univ \ insert p (insert x S))={p,x} := by
      ext k
      by_cases he : k∈row B z
      · have hn : k∉S := fun hs => (disjoint_left.mp hS) he hs
        simp [he,hn]; tauto
      · have hp' : k≠p := fun h => he (h.symm ▸ hp)
        have hx' : k≠x := fun h => he (h.symm ▸ hx)
        simp [he,hp',hx']
    rw [H]; simp [hpx]

theorem disjoint_ordinary_classes (q : ℕ) (B : J → Finset X) (a b : X) (S : Finset J)
    (hS : ∀ j∈S,ordinaryClass B a b j⊆lows q B)
    (hord : ∀ z∈lows q B,z≠a → z≠b → (row B z∩S).card=1) :
    (S:Set J).PairwiseDisjoint (ordinaryClass B a b) := by
  intro j hj k hk hn
  change Disjoint (ordinaryClass B a b j) (ordinaryClass B a b k)
  rw [disjoint_left]
  intro z hzj hzk
  have H := mem_sdiff.mp hzj
  have hza : z≠a := by intro h; exact H.2 (by simp [h])
  have hzb : z≠b := by intro h; exact H.2 (by simp [h])
  have A := hord z (hS j hj hzj) hza hzb
  have hs : ({j,k}:Finset J)⊆row B z∩S := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_inter.mpr ⟨(mem_row B z u).mpr H.1,hj⟩
    · exact mem_inter.mpr ⟨(mem_row B z u).mpr (mem_sdiff.mp hzk).1,hk⟩
  have K := card_le_card hs
  rw [A] at K
  simpa [hn] using K

theorem biUnion_ordinary_classes (q : ℕ) (B : J → Finset X) (a b : X) (S : Finset J)
    (hS : ∀ j∈S,ordinaryClass B a b j⊆lows q B)
    (hord : ∀ z∈lows q B,z≠a → z≠b → (row B z∩S).card=1) :
    S.biUnion (ordinaryClass B a b)=lows q B \ {a,b} := by
  ext z
  constructor
  · intro h
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨hS j hj hz,(mem_sdiff.mp hz).2⟩
  · intro h
    have H := mem_sdiff.mp h
    have hza : z≠a := by intro h; exact H.2 (by simp [h])
    have hzb : z≠b := by intro h; exact H.2 (by simp [h])
    have C := hord z H.1 hza hzb
    obtain ⟨j,hj⟩ := card_pos.mp (by rw [C]; decide)
    exact mem_biUnion.mpr ⟨j,(mem_inter.mp hj).2,
      mem_sdiff.mpr ⟨(mem_row B z j).mp (mem_inter.mp hj).1,H.2⟩⟩

theorem outside_columns (q : ℕ) (hq : 2≤q) (B : J → Finset X) (w : X → ℚ)
    (lo hi sm : Finset X) (E : Finset J) (t : ℕ) (j : J)
    (hs : sm⊆lo) (hd : Disjoint lo hi) (hunion : B j ⊆ lo∪hi)
    (hsm : mass w (sm∩B j)=((q-t:ℕ):ℚ)*lowCap (q:ℚ))
    (ht : t≤q)
    (hlo : ∀ z∈lo,w z≤lowCap (q:ℚ))
    (hhi : ∀ z∈hi,w z≤2*lowCap (q:ℚ))
    (hload : loads B w j=blockCap (q:ℚ)) :
    t+2≤((lo \ sm)∩B j).card+2*(hi∩B j).card := by
  let L := (lo \ sm)∩B j
  let H := hi∩B j
  let C := sm∩B j
  have E1 : (C∪L)∪H=B j := by
    ext z
    constructor
    · simp [C,L,H]
      tauto
    · intro hz
      have hh := mem_union.mp (hunion hz)
      rcases hh with a|b
      · by_cases s : z∈sm
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨s,hz⟩))))
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,s⟩,hz⟩))))
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨b,hz⟩))
  have D1 : Disjoint C L := by
    rw [disjoint_left]
    intro z hz hL
    exact (mem_sdiff.mp (mem_inter.mp hL).1).2 (mem_inter.mp hz).1
  have D2 : Disjoint (C∪L) H := by
    rw [disjoint_left]
    intro z hz hzH
    have hZ : z∈lo := by
      rcases mem_union.mp hz with h|h
      · exact hs (mem_inter.mp h).1
      · exact (mem_sdiff.mp (mem_inter.mp h).1).1
    exact (disjoint_left.mp hd) hZ (mem_inter.mp hzH).1
  have hm : mass w C+mass w L+mass w H=blockCap (q:ℚ) := by
    unfold mass
    rw [← sum_union D1,← sum_union D2,E1]
    exact hload
  have PL := sum_le_sum (s:=L) (fun z hz => hlo z (mem_sdiff.mp (mem_inter.mp hz).1).1)
  have PH := sum_le_sum (s:=H) (fun z hz => hhi z (mem_inter.mp hz).1)
  rw [sum_const,nsmul_eq_mul] at PL PH
  change mass w L≤_ at PL
  change mass w H≤_ at PH
  change mass w C=_ at hsm
  rw [hsm,Nat.cast_sub ht] at hm
  have I : blockCap (q:ℚ)-(q:ℚ)*lowCap (q:ℚ)=lowCap (q:ℚ)+1 := by ring
  exact outside_integral_floor q t L.card H.card hq (mass w L) (mass w H) PL
    (by simpa [mul_assoc,mul_left_comm,mul_comm] using PH) (by linarith)

theorem exact_card_from_classes (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x)
    (hJ : Fintype.card J=q*q+q+2) (hX : Fintype.card X≤q*q+q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ))
    (j0 : J) (hA : (B j0).card=q+2) (hAP : B j0⊆lows q B) :
    (lows q B).card=q*q+2 ∧ ((univ : Finset X) \ lows q B).card=q := by
  obtain ⟨_,cap,_,M⟩ := low_and_high_budgets q hq B hc w hw hJ hload hN
  obtain ⟨a,b,p,x,hab,hpx,ha,hb,wa,wb,SC,hp,hx,hpa,hxb,ht,_,hh,hord,hCLS⟩ :=
    anchored_class_geometry q hq B hc w hw hJ hload hN j0 hA hAP
  let S := row B a∩row B b
  let E := (univ : Finset J) \ insert p (insert x S)
  let P := lows q B
  let H := (univ : Finset X) \ P
  let O := P \ {a,b}
  let cls := ordinaryClass B a b
  let C := S.filter (fun j => (cls j).card=q)
  let sm := C.biUnion cls
  let L := O \ sm
  let t := q-C.card
  let k := P.card-(q*q+2)
  have CE : E.card=q*q := exterior_card q S p x hJ SC hpx hp hx
  have HP : H.card+P.card=Fintype.card X := by
    have F := card_sdiff_of_subset (subset_univ P)
    simp only [card_univ] at F
    change H.card=Fintype.card X-P.card at F
    have H0 : P.card≤Fintype.card X := by simpa using card_le_card (subset_univ P)
    omega
  have hk : P.card=q*q+2+k := by
    change q*q+2≤P.card at M
    unfold k
    omega
  have hK : H.card+k≤q := by omega
  have Csub : C⊆S := filter_subset _ _
  have Ct : C.card≤q := by have H := card_le_card Csub; change S.card=q at SC; rw [SC] at H; exact H
  have Ct' : C.card+t=q := by unfold t; omega
  have dcls : (S:Set J).PairwiseDisjoint cls :=
    disjoint_ordinary_classes q B a b S (fun j hj => (hCLS j hj).1)
      (fun z hz hza hzb => (hord z hz hza hzb).1)
  have subO : sm⊆O := by
    intro z hz
    obtain ⟨j,hj,hzj⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨(hCLS j (Csub hj)).1 hzj,(mem_sdiff.mp hzj).2⟩
  have CW : ∀ j∈C,∀ z∈cls j,w z=lowCap (q:ℚ) := by
    intro j hj
    have H := hCLS j (Csub hj)
    exact tight_weights_of_card q w (cls j) (mem_filter.mp hj).2 H.2.1 (fun z hz => cap z (H.1 hz))
  have CD : ((C:Finset J):Set J).PairwiseDisjoint cls := by
    intro j hj u hu hne
    exact dcls (Csub hj) (Csub hu) hne
  have SZ : sm.card=C.card*q := by
    change (C.biUnion cls).card=_
    rw [card_biUnion CD,sum_congr rfl (fun j hj => (mem_filter.mp hj).2),sum_const,nsmul_eq_mul]
    rfl
  have Ocard : O.card=q*q+k := by
    have Hsub : ({a,b}:Finset X)⊆P := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    have H := card_sdiff_of_subset Hsub
    change O.card=P.card-({a,b}:Finset X).card at H
    rw [card_insert_of_notMem (by simpa using hab),card_singleton,hk] at H
    omega
  have Lcard : L.card=q*t+k := by
    have Ha := card_sdiff_of_subset subO
    change L.card=O.card-sm.card at Ha
    rw [Ocard,SZ] at Ha
    have Hb := congrArg (fun z : ℕ => z*q) Ct'
    rw [Nat.add_mul] at Hb
    rw [Nat.mul_comm q t]
    omega
  have Otail : ∀ z∈O,(row B z∩E).card=q := by
    intro z hz
    have H := mem_sdiff.mp hz
    have hza : z≠a := by intro he; exact H.2 (by simp [he])
    have hzb : z≠b := by intro he; exact H.2 (by simp [he])
    obtain ⟨W,Y,Z⟩ := hord z H.1 hza hzb
    exact ordinary_tail q B ((mem_lows q B z).mp H.1) W Y Z
  have Htail : ∀ z∈H,(row B z∩E).card=q := by
    intro z hz
    obtain ⟨H,A,Bb,Cc⟩ := hh z (mem_sdiff.mp hz).2
    exact high_tail q B H Cc A Bb hpx
  have one : ∀ j∈C,∀ u∈E, (cls j∩B u).card=1 := by
    intro j hj
    have notE : j∉E := fun hu => (mem_sdiff.mp hu).2 (by simp [Csub hj])
    apply capped_class q B hc w hw (cls j) E j notE (mem_filter.mp hj).2 CE
    · intro z hz
      have H := (hCLS j (Csub hj)).1 hz
      have O0 : z∈O := mem_sdiff.mpr ⟨H,(mem_sdiff.mp hz).2⟩
      exact ⟨(mem_sdiff.mp hz).1,(mem_lows q B z).mp H,CW j hj z hz,Otail z O0⟩
    · exact hload
    · exact hN
  have smAt : ∀ j∈E,mass w (sm∩B j)=((q-t:ℕ):ℚ)*lowCap (q:ℚ) := by
    intro j hj
    have HQ : sm∩B j=C.biUnion (fun u => cls u∩B j) := by
      ext z
      simp [sm,mem_biUnion,and_assoc]
      constructor
      · rintro ⟨⟨u,hu,hz⟩,hjz⟩
        exact ⟨u,hu,hz,hjz⟩
      · rintro ⟨u,hu,hz,hjz⟩
        exact ⟨⟨u,hu,hz⟩,hjz⟩
    have D : (C:Set J).PairwiseDisjoint (fun u => cls u∩B j) := by
      intro u hu v hv hne
      change Disjoint (cls u∩B j) (cls v∩B j)
      exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left (CD hu hv hne))
    have HA : (sm∩B j).card=C.card := by
      rw [HQ,card_biUnion D,sum_congr rfl (fun u hu => one u hu j hj),sum_const,nsmul_eq_mul,mul_one]
      rfl
    have HE : ∀ z∈sm∩B j,w z=lowCap (q:ℚ) := by
      intro z hz
      obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp (mem_inter.mp hz).1
      exact CW u hu z hzu
    unfold mass
    rw [sum_congr rfl HE,sum_const,nsmul_eq_mul,HA]
    have hn : q-t=C.card := by omega
    rw [hn]
  have outside : ∀ j∈E,B j⊆O∪H := by
    intro j hj z hz
    apply mem_union.mpr
    by_cases hzP : z∈P
    · left
      apply mem_sdiff.mpr ⟨hzP,?_⟩
      intro h
      simp only [mem_insert,mem_singleton] at h
      have F := (mem_sdiff.mp hj).2
      rcases h with rfl|rfl
      · have hh := (mem_row B z j).mpr hz
        rw [hpa] at hh
        have K := mem_insert.mp hh
        exact F (mem_insert.mpr (K.imp id (fun hs => mem_insert.mpr (Or.inr hs))))
      · have hh := (mem_row B z j).mpr hz
        rw [hxb] at hh
        have K := mem_insert.mp hh
        exact F (mem_insert.mpr (Or.inr hh))
    · right
      exact mem_sdiff.mpr ⟨mem_univ _,hzP⟩
  have OD : Disjoint O H := by
    rw [disjoint_left]
    intro z hz hzH
    exact (mem_sdiff.mp hzH).2 (mem_sdiff.mp hz).1
  have hb : ∀ j∈E,t+2≤(L∩B j).card+2*(H∩B j).card := by
    intro j hj
    apply outside_columns q hq B w O H sm E t j subO OD (outside j hj) (smAt j hj) (by omega)
    · intro z hz; exact cap z (mem_sdiff.mp hz).1
    · intro z hz
      exact high_cap q hq B hc w (fun z => (hw z).le) (hh z (mem_sdiff.mp hz).2).1 hload hN
    · exact ht j
  have A := sum_le_sum (s:=E) hb
  rw [sum_const,nsmul_eq_mul,CE,sum_add_distrib,← mul_sum,
    incidence_card,incidence_card] at A
  rw [sum_congr rfl (fun z hz => Otail z (mem_sdiff.mp hz).1)] at A
  rw [sum_congr rfl (fun z hz => Htail z hz),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Lcard] at A
  change q*q*(t+2)≤(q*t+k)*q+2*(H.card*q) at A
  have F : q*q*(t+2)≤q*(q*t+k)+2*q*H.card := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using A
  obtain ⟨hk0,hH⟩ := canonical_counts q k H.card t hq hK F
  exact ⟨by change P.card=_; rw [hk,hk0,Nat.add_zero],hH⟩

#print axioms capped_class
#print axioms biUnion_ordinary_classes
#print axioms exact_card_from_classes
end ReconstructionCounting
