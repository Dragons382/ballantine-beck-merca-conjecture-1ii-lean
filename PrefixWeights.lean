module

public import Prefix

/-! # PrefixWeights: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open Finset Multiset
namespace TripleFinite
def quads : List (ℕ × ℕ × ℕ × ℕ) := [(1,2,3,6),(1,2,4,8),(1,2,5,10),(1,2,6,12),(1,3,4,12),(2,3,4,6),(2,3,6,9),(2,3,8,12),(2,4,5,10),(2,4,6,12),(3,4,6,8),(3,4,9,12),(3,5,6,10),(4,5,8,10),(4,6,8,12),(5,6,10,12),(6,8,9,12)]
def fastColl (l : List ℕ) : Bool := quads.any fun (a,b,c,d) => l.contains a && l.contains b && l.contains c && l.contains d
lemma quads_spec (q : ℕ × ℕ × ℕ × ℕ) (hq : q∈quads) :
    q.1<q.2.1 ∧ q.2.1<q.2.2.1 ∧ q.2.2.1<q.2.2.2 ∧ q.1*q.2.2.2=q.2.1*q.2.2.1 := by
  simp [quads] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
lemma fastColl_sound (l : List ℕ) (h : fastColl l=true) : ¬(products l 2).Nodup := by
  intro hn
  obtain ⟨q,hq,hc⟩ := List.any_eq_true.mp h
  rcases q with ⟨a,b,c,d⟩
  obtain ⟨hab,hbc,hcd,hprod⟩ := quads_spec _ hq
  simp only [Prod.fst,Prod.snd] at hab hbc hcd hprod
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hc
  have hA : ({a,d}:Multiset ℕ) ∈ (l:Multiset ℕ).powersetCard 2 := by
    apply Multiset.mem_powersetCard.mpr
    refine ⟨(Multiset.le_iff_subset (by simp; omega)).mpr ?_,by simp⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact hc.1.1.1
    · exact hc.2
  have hB : ({b,c}:Multiset ℕ) ∈ (l:Multiset ℕ).powersetCard 2 := by
    apply Multiset.mem_powersetCard.mpr
    refine ⟨(Multiset.le_iff_subset (by simp; omega)).mpr ?_,by simp⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact hc.1.1.2
    · exact hc.1.2
  have H : (((l:Multiset ℕ).powersetCard 2).map Multiset.prod).Nodup := by rw [←products_eq]; exact Multiset.coe_nodup.mpr hn
  have he := Multiset.inj_on_of_nodup_map H _ hA _ hB (by simpa using hprod)
  have ha : a∈({b,c}:Multiset ℕ) := by rw [←he]; simp
  simp at ha
  omega

def mask2 (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2^(q.1-1)+2^(q.2.1-1)+2^(q.2.2.1-1)+2^(q.2.2.2-1)
def maskGood (m : ℕ) : Bool := quads.any fun q=> (m &&& mask2 q)==mask2 q
def decode (m : ℕ) : List ℕ := (List.range' 1 12).filter fun x=> m.testBit (x-1)
lemma decode_mem (m x : ℕ) : x∈decode m ↔ 1≤x ∧ x≤12 ∧ m.testBit (x-1)=true := by
  rw [decode,List.mem_filter]
  have H : x ∈ List.range' 1 12 ↔ 1≤x ∧ x≤12 := by rw [List.mem_range'_1]; omega
  rw [H]
  tauto
lemma mask2_spec (q : ℕ × ℕ × ℕ × ℕ) (hq : q∈quads) :
    (∀ x∈[q.1,q.2.1,q.2.2.1,q.2.2.2],1≤x ∧ x≤12 ∧ (mask2 q).testBit (x-1)=true) := by
  simp [quads] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro x hx <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hx <;> rcases hx with rfl|rfl|rfl|rfl <;> decide
lemma maskGood_sound (m : ℕ) (h : maskGood m=true) : fastColl (decode m)=true := by
  obtain ⟨q,hq,hh⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at hh
  have H (x : ℕ) (hx : x∈[q.1,q.2.1,q.2.2.1,q.2.2.2]) : x∈decode m := by
    obtain ⟨h1,h2,h3⟩ := mask2_spec q hq x hx
    apply (decode_mem m x).mpr
    refine ⟨h1,h2,?_⟩
    have he := congrArg (fun z : ℕ => z.testBit (x-1)) hh
    rw [Nat.testBit_land,h3,Bool.and_true] at he
    exact he
  apply List.any_eq_true.mpr
  refine ⟨q,hq,?_⟩
  rcases q with ⟨a,b,c,d⟩
  simp [List.contains_iff_mem,H a (by simp),H b (by simp),H c (by simp),H d (by simp)]
lemma decode_prefix (m : ℕ) (h : maskGood m=true) : decode m∈prefixSet := by
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_sublists.mpr List.filter_sublist,decide_eq_true (fastColl_sound _ (maskGood_sound m h))⟩
lemma decode_inj {m n : ℕ} (hm : m<4096) (hn : n<4096) (he : decode m=decode n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<12
  · have h : (i+1)∈decode m ↔ (i+1)∈decode n := by rw [he]
    rw [decode_mem,decode_mem] at h
    simp only [Nat.add_sub_cancel] at h
    have hi1 : 1 ≤ i+1 := by omega
    have hi2 : i+1 ≤ 12 := by omega
    have h' : m.testBit i=true ↔ n.testBit i=true := by simpa only [hi1,hi2,true_and] using h
    cases hm' : m.testBit i <;> cases hn' : n.testBit i <;> simp_all
  · have H : 4096≤2^i := by
      change 2^12≤2^i
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega : m<2^i),Nat.testBit_lt_two_pow (by omega : n<2^i)]
def maskSet : Finset ℕ := (Finset.range 4096).filter fun m=>maskGood m
attribute [local irreducible] maskSet
def maskTickets (n : ℕ) := maskSet.sigma fun m=>tailIndex n (decode m)
attribute [local irreducible] prefixSet tailIndex
theorem maskTickets_le (n : ℕ) : (maskTickets n).card ≤ (tickets n).card := by
  let f : (Σ _ : ℕ,ℕ) → (Σ _ : List ℕ,ℕ) := fun p=>⟨decode p.1,p.2⟩
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have H := (Finset.mem_sigma (s:=maskSet) (t:=fun m=>tailIndex n (decode m))).mp hx
    have hm := (Finset.mem_filter.mp (show x.fst∈(Finset.range 4096).filter fun m=>maskGood m from by simpa only [maskSet] using H.1)).2
    exact Finset.mem_sigma.mpr ⟨decode_prefix _ hm,H.2⟩
  · intro x hx y hy he
    have Hx := (Finset.mem_sigma (s:=maskSet) (t:=fun m=>tailIndex n (decode m))).mp hx
    have Hy := (Finset.mem_sigma (s:=maskSet) (t:=fun m=>tailIndex n (decode m))).mp hy
    have ex := congrArg Sigma.fst he
    have ey := congrArg (fun p : (Σ _ : List ℕ,ℕ)=>p.2) he
    have Hx' : x.fst∈(Finset.range 4096).filter (fun m=>maskGood m) := by simpa only [maskSet] using Hx.1
    have Hy' : y.fst∈(Finset.range 4096).filter (fun m=>maskGood m) := by simpa only [maskSet] using Hy.1
    have hz := decode_inj (Finset.mem_range.mp (Finset.mem_filter.mp Hx').1) (Finset.mem_range.mp (Finset.mem_filter.mp Hy').1) ex
    cases x
    cases y
    simp at hz ey
    congr
def weight (m : ℕ) : ℕ := (decode m).sum
def maskVal (n m : ℕ) : ℕ := if maskGood m && decide (weight m+13≤n) then 1+(n-weight m-25)/2 else 0
def maskCount (n : ℕ) : ℕ := ((List.range 4096).map (maskVal n)).sum
lemma maskCount_eq (n : ℕ) : maskCount n = (maskTickets n).card := by
  unfold maskTickets maskCount
  rw [Finset.card_sigma]
  unfold maskSet
  rw [Finset.sum_filter]
  rw [show (Finset.range 4096)=(List.range 4096).toFinset by ext; simp]
  rw [List.sum_toFinset _ List.nodup_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  unfold maskVal weight tailIndex
  cases h:maskGood m <;> simp [h]
  split <;> simp_all
theorem maskCount_bound (n : ℕ) : maskCount n ≤ (TriplePartition.badSet n).card := by
  rw [maskCount_eq]
  exact (maskTickets_le n).trans (Finset.card_le_card_of_injective (ticketPartition_inj n))
lemma tickets_card (n : ℕ) : (tickets n).card=lowCount n := by
  unfold tickets
  rw [Finset.card_sigma]
  have hnd : prefixList.Nodup := (List.Nodup.sublists (show (List.range' 1 12).Nodup by decide)).filter _
  unfold lowCount prefixSet
  rw [List.sum_toFinset _ hnd]
  congr 1
  apply List.map_congr_left
  intro l hl
  unfold tailIndex
  split <;> simp_all
lemma maskCount_le (n : ℕ) : maskCount n ≤ lowCount n := by
  rw [maskCount_eq,←tickets_card]
  exact maskTickets_le n
end TripleFinite
#print axioms TripleFinite.maskCount_bound
#print axioms TripleFinite.maskCount_le

namespace TripleFinite
def maskWeights (s k : ℕ) : List ℕ := (((List.range' s k).filter maskGood).map weight)
def score (n w : ℕ) : ℕ := if w+13≤n then 1+(n-w-25)/2 else 0
lemma maskCount_weights (n : ℕ) : maskCount n = ((maskWeights 0 4096).map (score n)).sum := by
  unfold maskCount maskWeights
  rw [List.range_eq_range']
  generalize List.range' 0 4096 = l
  induction l with
  | nil => simp
  | cons x t ih =>
    cases h:maskGood x <;> simp only [List.map_cons,List.sum_cons,maskVal,score,h,List.filter_cons,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,zero_add] <;> omega
lemma maskWeights_append (s a b : ℕ) : maskWeights s (a+b)=maskWeights s a ++ maskWeights (s+a) b := by
  unfold maskWeights
  rw [←List.range'_append_1,List.filter_append,List.map_append]
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 10000000
lemma maskBlock0 : maskWeights 0 256 = [12,15,16,17,20,21,19,22,23,24,27,28,15,18,20,23,20,21,21,22,23,24,25,26,26,27,28,29,22,25,27,30,27,28,28,29,30,31,32,33,33,34,35,36] := by cbv
lemma maskBlock1 : maskWeights 256 256 = [20,21,24,25,25,26,29,30,27,28,31,32,32,33,36,37,24,27,29,32,28,29,30,30,31,32,33,33,34,35,35,36,37,38,31,34,36,39,35,36,37,37,38,39,40,40,41,42,42,43,44,45] := by cbv
lemma maskBlock2 : maskWeights 512 256 = [18,21,21,22,24,25,22,25,26,24,24,25,26,27,27,28,28,29,30,31,25,28,28,29,31,32,29,32,33,31,31,32,33,34,34,35,35,36,37,38,25,28,26,29,27,28,29,30,30,31,32,33,30,31,31,32,33,34,32,32,33,34,35,33,34,35,36,36,37,38,39,32,35,33,36,34,35,36,37,37,38,39,40,37,38,38,39,40,41,39,39,40,41,42,40,41,42,43,43,44,45,46] := by cbv
lemma maskBlock3 : maskWeights 768 256 = [27,30,30,31,33,34,30,31,34,35,33,33,34,35,36,36,37,37,38,39,40,34,37,37,38,40,41,37,38,41,42,40,40,41,42,43,43,44,44,45,46,47,34,37,35,38,36,37,38,39,39,40,41,42,38,39,40,40,41,42,43,41,41,42,43,44,42,43,44,45,45,46,47,48,41,44,42,45,43,44,45,46,46,47,48,49,45,46,47,47,48,49,50,48,48,49,50,51,49,50,51,52,52,53,54,55] := by cbv
lemma maskBlock4 : maskWeights 1024 256 = [23,26,27,28,31,32,30,33,34,35,38,39,26,29,31,34,31,32,32,33,34,35,36,37,37,38,39,40,33,36,38,41,38,39,39,40,41,42,43,44,44,45,46,47] := by cbv
lemma maskBlock5 : maskWeights 1280 256 = [31,32,35,36,36,37,40,41,38,39,42,43,43,44,47,48,35,38,40,43,39,40,41,41,42,43,44,44,45,46,46,47,48,49,42,45,47,50,46,47,48,48,49,50,51,51,52,53,53,54,55,56] := by cbv
lemma maskBlock6 : maskWeights 1536 256 = [29,32,32,33,35,36,33,36,37,35,35,36,37,38,38,39,39,40,41,42,36,39,39,40,42,43,40,43,44,42,42,43,44,45,45,46,46,47,48,49,36,39,37,40,38,39,40,41,41,42,43,44,41,42,42,43,44,45,43,43,44,45,46,44,45,46,47,47,48,49,50,43,46,44,47,45,46,47,48,48,49,50,51,48,49,49,50,51,52,50,50,51,52,53,51,52,53,54,54,55,56,57] := by cbv
lemma maskBlock7 : maskWeights 1792 256 = [38,41,41,42,44,45,41,42,45,46,44,44,45,46,47,47,48,48,49,50,51,45,48,48,49,51,52,48,49,52,53,51,51,52,53,54,54,55,55,56,57,58,45,48,46,49,47,48,49,50,50,51,52,53,49,50,51,51,52,53,54,52,52,53,54,55,53,54,55,56,56,57,58,59,52,55,53,56,54,55,56,57,57,58,59,60,56,57,58,58,59,60,61,59,59,60,61,62,60,61,62,63,63,64,65,66] := by cbv
lemma maskBlock8 : maskWeights 2048 256 = [20,22,25,27,21,24,24,25,26,27,28,26,29,29,30,31,32,33,27,29,32,34,28,31,31,32,33,34,35,33,36,36,37,38,39,40,25,26,27,28,29,30,30,31,32,33,34,35,29,31,32,30,31,32,33,33,34,35,36,34,36,37,35,36,37,38,38,39,40,41,32,33,34,35,36,37,37,38,39,40,41,42,36,38,39,37,38,39,40,40,41,42,43,41,43,44,42,43,44,45,45,46,47,48] := by cbv
lemma maskBlock9 : maskWeights 2304 256 = [28,29,30,31,33,34,35,36,30,32,33,33,34,34,35,36,37,35,37,38,38,39,39,40,41,42,35,36,37,38,40,41,42,43,37,39,40,40,41,41,42,43,44,42,44,45,45,46,46,47,48,49,34,35,36,36,37,38,39,39,40,41,41,42,43,44,35,36,37,38,38,39,40,41,39,40,41,42,42,43,44,45,40,41,42,43,43,44,45,46,44,45,46,47,47,48,49,50,41,42,43,43,44,45,46,46,47,48,48,49,50,51,42,43,44,45,45,46,47,48,46,47,48,49,49,50,51,52,47,48,49,50,50,51,52,53,51,52,53,54,54,55,56,57] := by cbv
lemma maskBlock10 : maskWeights 2560 256 = [30,32,30,33,33,34,35,36,37,31,34,34,35,36,37,38,33,34,35,36,36,37,38,39,37,38,39,40,40,41,42,43,37,39,37,40,40,41,42,43,44,38,41,41,42,43,44,45,40,41,42,43,43,44,45,46,44,45,46,47,47,48,49,50,35,36,37,38,39,40,38,40,41,39,40,41,42,42,43,44,45,39,41,42,40,41,42,43,43,44,45,46,41,42,43,44,44,45,46,47,45,46,47,48,48,49,50,51,42,43,44,45,46,47,45,47,48,46,47,48,49,49,50,51,52,46,48,49,47,48,49,50,50,51,52,53,48,49,50,51,51,52,53,54,52,53,54,55,55,56,57,58] := by cbv
lemma maskBlock11 : maskWeights 2816 256 = [38,39,40,41,39,42,42,43,43,44,45,46,40,42,43,43,44,44,45,46,47,42,43,44,45,45,46,47,48,46,47,48,49,49,50,51,52,45,46,47,48,46,49,49,50,50,51,52,53,47,49,50,50,51,51,52,53,54,49,50,51,52,52,53,54,55,53,54,55,56,56,57,58,59,44,45,46,46,47,48,49,47,49,50,48,49,50,51,51,52,53,54,45,46,47,48,48,49,50,51,49,50,51,52,52,53,54,55,50,51,52,53,53,54,55,56,54,55,56,57,57,58,59,60,51,52,53,53,54,55,56,54,56,57,55,56,57,58,58,59,60,61,52,53,54,55,55,56,57,58,56,57,58,59,59,60,61,62,57,58,59,60,60,61,62,63,61,62,63,64,64,65,66,67] := by cbv
lemma maskBlock12 : maskWeights 3072 256 = [31,33,36,38,32,35,35,36,37,38,39,37,40,40,41,42,43,44,38,40,43,45,39,42,42,43,44,45,46,44,47,47,48,49,50,51,36,37,38,39,40,41,41,42,43,44,45,46,40,42,43,41,42,43,44,44,45,46,47,45,47,48,46,47,48,49,49,50,51,52,43,44,45,46,47,48,48,49,50,51,52,53,47,49,50,48,49,50,51,51,52,53,54,52,54,55,53,54,55,56,56,57,58,59] := by cbv
lemma maskBlock13 : maskWeights 3328 256 = [39,40,41,42,44,45,46,47,41,43,44,44,45,45,46,47,48,46,48,49,49,50,50,51,52,53,46,47,48,49,51,52,53,54,48,50,51,51,52,52,53,54,55,53,55,56,56,57,57,58,59,60,45,46,47,47,48,49,50,50,51,52,52,53,54,55,46,47,48,49,49,50,51,52,50,51,52,53,53,54,55,56,51,52,53,54,54,55,56,57,55,56,57,58,58,59,60,61,52,53,54,54,55,56,57,57,58,59,59,60,61,62,53,54,55,56,56,57,58,59,57,58,59,60,60,61,62,63,58,59,60,61,61,62,63,64,62,63,64,65,65,66,67,68] := by cbv
lemma maskBlock14 : maskWeights 3584 256 = [41,43,41,44,44,45,46,47,48,42,45,45,46,47,48,49,44,45,46,47,47,48,49,50,48,49,50,51,51,52,53,54,48,50,48,51,51,52,53,54,55,49,52,52,53,54,55,56,51,52,53,54,54,55,56,57,55,56,57,58,58,59,60,61,46,47,48,49,50,51,49,51,52,50,51,52,53,53,54,55,56,50,52,53,51,52,53,54,54,55,56,57,52,53,54,55,55,56,57,58,56,57,58,59,59,60,61,62,53,54,55,56,57,58,56,58,59,57,58,59,60,60,61,62,63,57,59,60,58,59,60,61,61,62,63,64,59,60,61,62,62,63,64,65,63,64,65,66,66,67,68,69] := by cbv
lemma maskBlock15 : maskWeights 3840 256 = [49,50,51,52,50,53,53,54,54,55,56,57,51,53,54,54,55,55,56,57,58,53,54,55,56,56,57,58,59,57,58,59,60,60,61,62,63,56,57,58,59,57,60,60,61,61,62,63,64,58,60,61,61,62,62,63,64,65,60,61,62,63,63,64,65,66,64,65,66,67,67,68,69,70,55,56,57,57,58,59,60,58,60,61,59,60,61,62,62,63,64,65,56,57,58,59,59,60,61,62,60,61,62,63,63,64,65,66,61,62,63,64,64,65,66,67,65,66,67,68,68,69,70,71,62,63,64,64,65,66,67,65,67,68,66,67,68,69,69,70,71,72,63,64,65,66,66,67,68,69,67,68,69,70,70,71,72,73,68,69,70,71,71,72,73,74,72,73,74,75,75,76,77,78] := by cbv
lemma fullWeights_eq : maskWeights 0 4096 = [12,15,16,17,20,21,19,22,23,24,27,28,15,18,20,23,20,21,21,22,23,24,25,26,26,27,28,29,22,25,27,30,27,28,28,29,30,31,32,33,33,34,35,36] ++ [20,21,24,25,25,26,29,30,27,28,31,32,32,33,36,37,24,27,29,32,28,29,30,30,31,32,33,33,34,35,35,36,37,38,31,34,36,39,35,36,37,37,38,39,40,40,41,42,42,43,44,45] ++ [18,21,21,22,24,25,22,25,26,24,24,25,26,27,27,28,28,29,30,31,25,28,28,29,31,32,29,32,33,31,31,32,33,34,34,35,35,36,37,38,25,28,26,29,27,28,29,30,30,31,32,33,30,31,31,32,33,34,32,32,33,34,35,33,34,35,36,36,37,38,39,32,35,33,36,34,35,36,37,37,38,39,40,37,38,38,39,40,41,39,39,40,41,42,40,41,42,43,43,44,45,46] ++ [27,30,30,31,33,34,30,31,34,35,33,33,34,35,36,36,37,37,38,39,40,34,37,37,38,40,41,37,38,41,42,40,40,41,42,43,43,44,44,45,46,47,34,37,35,38,36,37,38,39,39,40,41,42,38,39,40,40,41,42,43,41,41,42,43,44,42,43,44,45,45,46,47,48,41,44,42,45,43,44,45,46,46,47,48,49,45,46,47,47,48,49,50,48,48,49,50,51,49,50,51,52,52,53,54,55] ++ [23,26,27,28,31,32,30,33,34,35,38,39,26,29,31,34,31,32,32,33,34,35,36,37,37,38,39,40,33,36,38,41,38,39,39,40,41,42,43,44,44,45,46,47] ++ [31,32,35,36,36,37,40,41,38,39,42,43,43,44,47,48,35,38,40,43,39,40,41,41,42,43,44,44,45,46,46,47,48,49,42,45,47,50,46,47,48,48,49,50,51,51,52,53,53,54,55,56] ++ [29,32,32,33,35,36,33,36,37,35,35,36,37,38,38,39,39,40,41,42,36,39,39,40,42,43,40,43,44,42,42,43,44,45,45,46,46,47,48,49,36,39,37,40,38,39,40,41,41,42,43,44,41,42,42,43,44,45,43,43,44,45,46,44,45,46,47,47,48,49,50,43,46,44,47,45,46,47,48,48,49,50,51,48,49,49,50,51,52,50,50,51,52,53,51,52,53,54,54,55,56,57] ++ [38,41,41,42,44,45,41,42,45,46,44,44,45,46,47,47,48,48,49,50,51,45,48,48,49,51,52,48,49,52,53,51,51,52,53,54,54,55,55,56,57,58,45,48,46,49,47,48,49,50,50,51,52,53,49,50,51,51,52,53,54,52,52,53,54,55,53,54,55,56,56,57,58,59,52,55,53,56,54,55,56,57,57,58,59,60,56,57,58,58,59,60,61,59,59,60,61,62,60,61,62,63,63,64,65,66] ++ [20,22,25,27,21,24,24,25,26,27,28,26,29,29,30,31,32,33,27,29,32,34,28,31,31,32,33,34,35,33,36,36,37,38,39,40,25,26,27,28,29,30,30,31,32,33,34,35,29,31,32,30,31,32,33,33,34,35,36,34,36,37,35,36,37,38,38,39,40,41,32,33,34,35,36,37,37,38,39,40,41,42,36,38,39,37,38,39,40,40,41,42,43,41,43,44,42,43,44,45,45,46,47,48] ++ [28,29,30,31,33,34,35,36,30,32,33,33,34,34,35,36,37,35,37,38,38,39,39,40,41,42,35,36,37,38,40,41,42,43,37,39,40,40,41,41,42,43,44,42,44,45,45,46,46,47,48,49,34,35,36,36,37,38,39,39,40,41,41,42,43,44,35,36,37,38,38,39,40,41,39,40,41,42,42,43,44,45,40,41,42,43,43,44,45,46,44,45,46,47,47,48,49,50,41,42,43,43,44,45,46,46,47,48,48,49,50,51,42,43,44,45,45,46,47,48,46,47,48,49,49,50,51,52,47,48,49,50,50,51,52,53,51,52,53,54,54,55,56,57] ++ [30,32,30,33,33,34,35,36,37,31,34,34,35,36,37,38,33,34,35,36,36,37,38,39,37,38,39,40,40,41,42,43,37,39,37,40,40,41,42,43,44,38,41,41,42,43,44,45,40,41,42,43,43,44,45,46,44,45,46,47,47,48,49,50,35,36,37,38,39,40,38,40,41,39,40,41,42,42,43,44,45,39,41,42,40,41,42,43,43,44,45,46,41,42,43,44,44,45,46,47,45,46,47,48,48,49,50,51,42,43,44,45,46,47,45,47,48,46,47,48,49,49,50,51,52,46,48,49,47,48,49,50,50,51,52,53,48,49,50,51,51,52,53,54,52,53,54,55,55,56,57,58] ++ [38,39,40,41,39,42,42,43,43,44,45,46,40,42,43,43,44,44,45,46,47,42,43,44,45,45,46,47,48,46,47,48,49,49,50,51,52,45,46,47,48,46,49,49,50,50,51,52,53,47,49,50,50,51,51,52,53,54,49,50,51,52,52,53,54,55,53,54,55,56,56,57,58,59,44,45,46,46,47,48,49,47,49,50,48,49,50,51,51,52,53,54,45,46,47,48,48,49,50,51,49,50,51,52,52,53,54,55,50,51,52,53,53,54,55,56,54,55,56,57,57,58,59,60,51,52,53,53,54,55,56,54,56,57,55,56,57,58,58,59,60,61,52,53,54,55,55,56,57,58,56,57,58,59,59,60,61,62,57,58,59,60,60,61,62,63,61,62,63,64,64,65,66,67] ++ [31,33,36,38,32,35,35,36,37,38,39,37,40,40,41,42,43,44,38,40,43,45,39,42,42,43,44,45,46,44,47,47,48,49,50,51,36,37,38,39,40,41,41,42,43,44,45,46,40,42,43,41,42,43,44,44,45,46,47,45,47,48,46,47,48,49,49,50,51,52,43,44,45,46,47,48,48,49,50,51,52,53,47,49,50,48,49,50,51,51,52,53,54,52,54,55,53,54,55,56,56,57,58,59] ++ [39,40,41,42,44,45,46,47,41,43,44,44,45,45,46,47,48,46,48,49,49,50,50,51,52,53,46,47,48,49,51,52,53,54,48,50,51,51,52,52,53,54,55,53,55,56,56,57,57,58,59,60,45,46,47,47,48,49,50,50,51,52,52,53,54,55,46,47,48,49,49,50,51,52,50,51,52,53,53,54,55,56,51,52,53,54,54,55,56,57,55,56,57,58,58,59,60,61,52,53,54,54,55,56,57,57,58,59,59,60,61,62,53,54,55,56,56,57,58,59,57,58,59,60,60,61,62,63,58,59,60,61,61,62,63,64,62,63,64,65,65,66,67,68] ++ [41,43,41,44,44,45,46,47,48,42,45,45,46,47,48,49,44,45,46,47,47,48,49,50,48,49,50,51,51,52,53,54,48,50,48,51,51,52,53,54,55,49,52,52,53,54,55,56,51,52,53,54,54,55,56,57,55,56,57,58,58,59,60,61,46,47,48,49,50,51,49,51,52,50,51,52,53,53,54,55,56,50,52,53,51,52,53,54,54,55,56,57,52,53,54,55,55,56,57,58,56,57,58,59,59,60,61,62,53,54,55,56,57,58,56,58,59,57,58,59,60,60,61,62,63,57,59,60,58,59,60,61,61,62,63,64,59,60,61,62,62,63,64,65,63,64,65,66,66,67,68,69] ++ [49,50,51,52,50,53,53,54,54,55,56,57,51,53,54,54,55,55,56,57,58,53,54,55,56,56,57,58,59,57,58,59,60,60,61,62,63,56,57,58,59,57,60,60,61,61,62,63,64,58,60,61,61,62,62,63,64,65,60,61,62,63,63,64,65,66,64,65,66,67,67,68,69,70,55,56,57,57,58,59,60,58,60,61,59,60,61,62,62,63,64,65,56,57,58,59,59,60,61,62,60,61,62,63,63,64,65,66,61,62,63,64,64,65,66,67,65,66,67,68,68,69,70,71,62,63,64,64,65,66,67,65,67,68,66,67,68,69,69,70,71,72,63,64,65,66,66,67,68,69,67,68,69,70,70,71,72,73,68,69,70,71,71,72,73,74,72,73,74,75,75,76,77,78] := by
  rw [show maskWeights 0 4096=maskWeights 0 256 ++ maskWeights 256 3840 from maskWeights_append 0 256 3840]
  rw [show maskWeights 256 3840=maskWeights 256 256 ++ maskWeights 512 3584 from maskWeights_append 256 256 3584]
  rw [show maskWeights 512 3584=maskWeights 512 256 ++ maskWeights 768 3328 from maskWeights_append 512 256 3328]
  rw [show maskWeights 768 3328=maskWeights 768 256 ++ maskWeights 1024 3072 from maskWeights_append 768 256 3072]
  rw [show maskWeights 1024 3072=maskWeights 1024 256 ++ maskWeights 1280 2816 from maskWeights_append 1024 256 2816]
  rw [show maskWeights 1280 2816=maskWeights 1280 256 ++ maskWeights 1536 2560 from maskWeights_append 1280 256 2560]
  rw [show maskWeights 1536 2560=maskWeights 1536 256 ++ maskWeights 1792 2304 from maskWeights_append 1536 256 2304]
  rw [show maskWeights 1792 2304=maskWeights 1792 256 ++ maskWeights 2048 2048 from maskWeights_append 1792 256 2048]
  rw [show maskWeights 2048 2048=maskWeights 2048 256 ++ maskWeights 2304 1792 from maskWeights_append 2048 256 1792]
  rw [show maskWeights 2304 1792=maskWeights 2304 256 ++ maskWeights 2560 1536 from maskWeights_append 2304 256 1536]
  rw [show maskWeights 2560 1536=maskWeights 2560 256 ++ maskWeights 2816 1280 from maskWeights_append 2560 256 1280]
  rw [show maskWeights 2816 1280=maskWeights 2816 256 ++ maskWeights 3072 1024 from maskWeights_append 2816 256 1024]
  rw [show maskWeights 3072 1024=maskWeights 3072 256 ++ maskWeights 3328 768 from maskWeights_append 3072 256 768]
  rw [show maskWeights 3328 768=maskWeights 3328 256 ++ maskWeights 3584 512 from maskWeights_append 3328 256 512]
  rw [show maskWeights 3584 512=maskWeights 3584 256 ++ maskWeights 3840 256 from maskWeights_append 3584 256 256]
  rw [maskBlock0,maskBlock1,maskBlock2,maskBlock3,maskBlock4,maskBlock5,maskBlock6,maskBlock7,maskBlock8,maskBlock9,maskBlock10,maskBlock11,maskBlock12,maskBlock13,maskBlock14,maskBlock15]
  simp only [List.append_assoc]
theorem lower39 : 63≤lowCount 39 := by
  have h := maskCount_le 39
  have he : maskCount 39 = 63 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
theorem lower50 : 444≤lowCount 50 := by
  have h := maskCount_le 50
  have he : maskCount 50 = 444 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
theorem lower52 : 588≤lowCount 52 := by
  have h := maskCount_le 52
  have he : maskCount 52 = 588 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
theorem lower56 : 1004≤lowCount 56 := by
  have h := maskCount_le 56
  have he : maskCount 56 = 1004 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
theorem lower64 : 2532≤lowCount 64 := by
  have h := maskCount_le 64
  have he : maskCount 64 = 2532 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
theorem lower80 : 10101≤lowCount 80 := by
  have h := maskCount_le 80
  have he : maskCount 80 = 10101 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
theorem lower110 : 35199≤lowCount 110 := by
  have h := maskCount_le 110
  have he : maskCount 110 = 35199 := by
    rw [maskCount_weights,fullWeights_eq]
    cbv
  omega
end TripleFinite
#print axioms TripleFinite.lower39
#print axioms TripleFinite.lower110
