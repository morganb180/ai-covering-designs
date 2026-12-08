import Oversize
import AnchorBridge

open Finset BigOperators
namespace OrderFive
open ActiveSeed RepeatIncidence LinearSeed SeedBridge
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem mixed {B : J→Finset X} {w : X→ℚ} (C : Config 5 B w)
    (hJ : Fintype.card J=32)
    (hp : (low B 5).card=28) (hg : (mins B 5).card=3) (ho : (overs B 5).card=1)
    (hd : (∑ i∈low B 5,(lowUnit 5-w i))<17) :
    (7*(∑ i∈overs B 5,w i) ≤ 50-((∑ i∈mins B 5,w i)+(∑ i∈overs B 5,w i))) ∧
    ((∑ i∈overs B 5,w i)<1 → 104≤5*(∑ i∈low B 5,(lowUnit 5-w i))) := by
  let P := low B 5
  let G := mins B 5
  let O := overs B 5
  let U := HighUnion.used B G
  let F := (univ : Finset J) \ U
  let D := ∑ i∈P,(lowUnit 5-w i)
  change O.card=1 at ho
  obtain ⟨z,hz⟩ := card_eq_one.mp ho
  have hzO : z∈O := by simp [hz]
  have hGne : G.Nonempty := card_pos.mp (by change 0<(mins B 5).card; omega)
  obtain ⟨a,ha⟩ := hGne
  obtain ⟨hpart,hPG,hdis⟩ := part_sets (by decide) C
  change (univ:Finset X)=P∪(G∪O) at hpart
  change Disjoint P (G∪O) at hPG
  have hzp : z∉P := fun h => (Finset.disjoint_left.mp hPG) h (mem_union_right _ hzO)
  obtain ⟨hcnt,_,_,_,_,_⟩ := summary (by decide) C
  have hX : Fintype.card X=32 := by rw [←hcnt,hp,hg,ho]
  have hTall : tight B 5 w=univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    apply le_antisymm (card_le_univ _)
    rw [hJ,←hX]
    exact C.active
  have htu : ∀ j, j∈tight B 5 w := by simp [hTall]
  have hno : ∀ j, ¬ B j ⊆ P := by
    intro j hj
    have hh := AnchorBridge.low_only_large 5 (by decide) B w C hJ
      (by omega : 5*5+2<(low B 5).card) j (htu j) hj
    have hh' := Oversize.one_low_budget 8 (by decide) C j hj hh
    norm_num [cap,lowUnit] at hh' hd
    linarith only [hd,hh']
  have hUs : U.card≤19 := by
    have h := HighUnion.union_card B G 6
      (fun i hi => by have hm := (mem_filter.mp hi).2; change (row B i).card=7 at hm; omega)
      C.pairs
    change _≤19
    simpa [U,G,hg] using h
  have hF : 13≤F.card := by
    have hh := card_sdiff_add_card_eq_card (subset_univ U)
    change F.card+U.card=Fintype.card J at hh
    omega
  have hFz : F ⊆ row B z := by
    intro j hj
    by_contra h
    apply hno j
    intro i hi
    have H : i∈P ∨ i∈G ∨ i∈O := by
      have hm : i∈(univ:Finset X) := mem_univ i
      simpa only [hpart,mem_union] using hm
    rcases H with hh|hh|hh
    · exact hh
    · exact False.elim ((mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,hh,by simp [row,hi]⟩))
    · rw [hz] at hh
      have he := mem_singleton.mp hh
      subst i
      exact False.elim (h (by simp [row,hi]))
  obtain ⟨j,hjz,hja⟩ := C.pairs z a
  have hjU : j∈U := mem_biUnion.mpr ⟨a,ha,by simp [row,hja]⟩
  have hjF : j∉F := by simp [F,hjU]
  have hsub : insert j F ⊆ row B z := insert_subset (by simp [row,hjz]) hFz
  have hzcard : 14≤(row B z).card := by
    have h := card_le_card hsub
    rw [card_insert_of_notMem hjF] at h
    omega
  have hc : (14:ℚ)≤(row B z).card := by exact_mod_cast hzcard
  have hsur := Oversize.budget_surcharge (by decide) C
  norm_num at hsur
  change (∑ i∈G,w i)+(∑ i∈O,w i)+(∑ i∈O,(((row B i).card:ℚ)-7)*w i)≤50 at hsur
  rw [hz,sum_singleton,sum_singleton] at hsur
  have hwz := (C.positives z).le
  have h7 := mul_le_mul_of_nonneg_right (show 7≤((row B z).card:ℚ)-7 by linarith) hwz
  refine ⟨?_,?_⟩
  · change 7*(∑ i∈O,w i)≤50-((∑ i∈G,w i)+(∑ i∈O,w i))
    rw [hz,sum_singleton]
    linarith only [hsur,h7]
  · intro hb
    change (∑ i∈O,w i)<1 at hb
    rw [hz,sum_singleton] at hb
    have hlow : ∀ ℓ∈F, 7≤(P∩B ℓ).card := by
      intro ℓ hℓ
      have hzin : z∈B ℓ := (mem_filter.mp (hFz hℓ)).2
      have hsplit : B ℓ = insert z (P∩B ℓ) := by
        ext i
        constructor
        · intro hi
          have H : i∈P ∨ i∈G ∨ i∈O := by
            have hm : i∈(univ:Finset X) := mem_univ i
            simpa only [hpart,mem_union] using hm
          rcases H with hh|hh|hh
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hh,hi⟩)
          · exact False.elim ((mem_sdiff.mp hℓ).2 (mem_biUnion.mpr ⟨i,hh,by simp [row,hi]⟩))
          · rw [hz] at hh
            exact mem_insert.mpr (Or.inl (mem_singleton.mp hh))
        · intro hi
          exact (mem_insert.mp hi).elim (fun e => e.symm ▸ hzin) (fun h => (mem_inter.mp h).2)
      have hLt : ∀ i∈P∩B ℓ,w i≤lowUnit 5 := fun i hi =>
        low_cap B P 5 (by decide) w (fun i => (C.positives i).le) C.pairs
          (fun _ hj => (mem_filter.mp hj).2) C.capacity C.mass i (mem_inter.mp hi).1
      have hsum := sum_le_sum (s:=P∩B ℓ) hLt
      rw [sum_const,nsmul_eq_mul] at hsum
      have hload := (mem_filter.mp (htu ℓ)).2
      unfold load at hload
      conv at hload => lhs; rw [hsplit]
      rw [sum_insert (show z∉P∩B ℓ by simp [hzp])] at hload
      by_contra! hh
      have he : ((P∩B ℓ).card:ℚ)≤6 := by exact_mod_cast (show (P∩B ℓ).card≤6 by omega)
      norm_num [cap,lowUnit] at hload hsum
      linarith only [he,hb,hload,hsum]
    have hpay : ∀ ℓ∈F, (8:ℚ) ≤ ∑ i∈P∩B ℓ,(lowUnit 5-w i) := by
      intro ℓ hℓ
      have hu : P∩B ℓ⊆B ℓ := inter_subset_right
      have hW := sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => (C.positives i).le)
      have hL := C.capacity ℓ
      unfold load at hL
      have hh := hW.trans hL
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      have hr : (7:ℚ)≤(P∩B ℓ).card := by exact_mod_cast hlow ℓ hℓ
      norm_num [cap,lowUnit] at hh ⊢
      linarith only [hh,hr]
    have home : ∀ i∈P, ∃ ℓ, ℓ∉F ∧ i∈B ℓ := by
      intro i hi
      obtain ⟨ℓ,hiℓ,haℓ⟩ := C.pairs i a
      have hin : ℓ∈U := mem_biUnion.mpr ⟨a,ha,by simp [row,haℓ]⟩
      exact ⟨ℓ,by simp [F,hin],hiℓ⟩
    have hupper := Exterior.aggregate_deficit B P 5 F w
      (fun i hi => low_cap B P 5 (by decide) w (fun i => (C.positives i).le) C.pairs
        (fun _ hj => (mem_filter.mp hj).2) C.capacity C.mass i hi)
      (fun _ hi => (mem_filter.mp hi).2) home
    have hlower := sum_le_sum (s:=F) hpay
    rw [sum_const,nsmul_eq_mul] at hlower
    have hF' : (13:ℚ)≤F.card := by exact_mod_cast hF
    simp only [Nat.cast_ofNat] at hupper
    change _ ≤ (5:ℚ)*D at hupper
    change 104≤5*D
    linarith only [hF',hlower,hupper]


/-- Full active 32-label structural bridge, including the mixed oversized case. -/
theorem order5_linear_seed (B : J→Finset X) (w : X→ℚ)
    (C : Config 5 B w) (hJ : Fintype.card J=32) :
    ∃ L ⊆ low B 5, 24 ≤ L.card ∧ linear B L := by
  let P := low B 5
  let G := mins B 5
  let O := overs B 5
  let H := (∑ i∈G,w i)+(∑ i∈O,w i)
  let B' := ∑ i∈O,w i
  let D := ∑ i∈P,(lowUnit 5-w i)
  by_contra hno
  have hsize : ∀ i∈P,(row B i).card=5+1 := fun _ hi => (mem_filter.mp hi).2
  have hr := no_seed_deficit B P 5 24 (by decide) w (fun i => (C.positives i).le)
    C.pairs hsize C.capacity C.mass hno
  change 2*lowUnit 5*((P.card:ℚ)-24+1)≤(5+1)*D at hr
  have hre : 3*((P.card:ℚ)-23)≤D := by norm_num [lowUnit] at hr ⊢; linarith
  obtain ⟨_,hcnt,hD,hbud,hB,hG⟩ := summary (by decide : 3≤5) C
  change P.card+G.card+O.card≤5^2+5+2 at hcnt
  change D=lowUnit 5*(P.card:ℚ)-((∑ i,w i)-H) at hD
  change 0≤B' ∧ B'≤2*(5:ℚ)^2-H at hB
  change H-B'≤((5+2)*cap 5-target 5)/(5+1)*(G.card:ℚ) at hG
  have ht := C.mass
  norm_num [lowUnit,cap,target] at hcnt hD hB hG ht
  apply SeedArithmetic.q5_close P.card G.card O.card (∑ i,w i) H B' D
    (ActiveOrders.min_lows (by decide) C) hcnt ht hD hre hB (by linarith only [hG])
  · intro h
    simp [B',card_eq_zero.mp h]
  · intro ho hg
    by_cases hP : 27 < P.card
    · have h := allmin_cost (by decide) C ho hg
        (AnchorBridge.low_only_large 5 (by decide) B w C hJ hP)
        (by norm_num [cap,lowUnit])
      norm_num [cap,lowUnit] at h
      norm_num [P,G,D,mul_comm,lowUnit] at h ⊢
      exact h
    · have hP' : (P.card:ℚ)≤27 := by exact_mod_cast (show P.card≤27 by omega)
      change D≤2*5-2+((P.card:ℚ)-((5:ℚ)^2+2))*lowUnit 5 at hbud
      have hP'' : 27≤(P.card:ℚ) := by exact_mod_cast ActiveOrders.min_lows (by decide) C
      norm_num [lowUnit] at hbud
      exfalso
      linarith only [hre,hbud,hP',hP'']
  · intro hp hg ho hd
    exact (mixed C hJ hp hg ho hd).1
  · intro hp hg ho hd hb
    exact (mixed C hJ hp hg ho hd).2 hb
  · intro h
    obtain ⟨z,hz⟩ := card_pos.mp h
    exact (C.positives z).trans_le (single_le_sum (fun i _ => (C.positives i).le) hz)

end OrderFive
#print axioms OrderFive.mixed
#print axioms OrderFive.order5_linear_seed
