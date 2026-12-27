module

public import SmallSound

/-! # FiniteMidSound: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section

open Finset Multiset
namespace TripleFinite
open TriplePartition

def lossLengths : List ℕ := [1,2,3,6]

def tinyLossSet (n : ℕ) : Finset (Nat.Partition n) :=
  (lossSet n).filter fun p => p.parts.card ∈ tinyExceptional

def midLossSet (n : ℕ) : Finset (Nat.Partition n) :=
  (lossSet n).filter fun p => ¬ p.parts.card ∈ tinyExceptional

lemma tiny_loss_split (n : ℕ) :
    (tinyLossSet n).card + (midLossSet n).card = (lossSet n).card :=
  Finset.card_filter_add_card_filter_not _

lemma midLoss_length (n : ℕ) (hn : n<140) (p : Nat.Partition n)
    (hp : p∈midLossSet n) : p.parts.card=27 := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  have h3 := exceptional_tiny_mid_big (Finset.mem_filter.mp h1).2.2.1
  have hcard := sorted_length_le n p
  rcases h3 with h3|h3|h3
  · exact False.elim (h2 h3)
  · exact h3
  · omega

def fixedBad (n : ℕ) : Finset (Nat.Partition n) :=
  (badSet n).filter fun p => fixed.val≤p.parts

def missingBad (n : ℕ) : Finset (Nat.Partition n) :=
  (badSet n).filter fun p => ¬fixed.val≤p.parts

lemma bad_split (n : ℕ) :
    (fixedBad n).card + (missingBad n).card = (badSet n).card :=
  Finset.card_filter_add_card_filter_not _

noncomputable def midLossMap {n : ℕ} (hn : n<140) (p : ↥(midLossSet n)) : ↥(missingBad n) := by
  have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
  have h27 := midLoss_length n hn p.val p.property
  let q := midPartition p.val hp.1 h27 hp.2.2
  have hq := midPartition_properties p.val hp.1 h27 hp.2.2
  refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq.1,hq.2.2⟩,?_⟩⟩
  intro hfix
  obtain ⟨x,hx,hnx⟩ := hq.2.1
  exact hnx (Multiset.mem_of_le hfix hx)

lemma midLossMap_inj {n : ℕ} (hn : n<140) : Function.Injective (midLossMap hn) := by
  intro p q he
  apply Subtype.ext
  have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
  have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp q.property).1).2
  exact midPartition_inj _ _ hp.1 hq.1 (midLoss_length n hn _ p.property)
    (midLoss_length n hn _ q.property) hp.2.2 hq.2.2 (congrArg Subtype.val he)

lemma midLoss_le_missingBad (n : ℕ) (hn : n<140) :
    (midLossSet n).card≤(missingBad n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (midLossMap hn) (midLossMap_inj hn)

def lossTuples (n : ℕ) : List (List ℕ) :=
  lossLengths.flatMap fun k =>
    (List.range 3).flatMap fun z =>
      if z≤k ∧ z≤n then
        (tuples Odd 0 (k-z) (n-z) 3).map fun l => List.replicate z 1 ++ l
      else []

def lossCodes (n : ℕ) : List ℕ := codes ((lossTuples n).map signature)

lemma loss_length_small (n : ℕ) (hn : n<140) (p : Nat.Partition n)
    (hp : p ∈ tinyLossSet n) : p.parts.card ∈ lossLengths := by
  have h := (Finset.mem_filter.mp hp).2
  simpa [tinyExceptional,lossLengths] using h

lemma loss_tuples_cover (n : ℕ) (hn : n<140) (p : Nat.Partition n)
    (hp : p∈tinyLossSet n) : ∃ l ∈ lossTuples n, (l:Multiset ℕ)=p.parts := by
  classical
  let k := p.parts.card
  let z := p.parts.count 1
  let R := p.parts.filter (· ≠ 1)
  have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hz : z≤2 := hp'.2.2
  have hk : k∈lossLengths := loss_length_small n hn p hp
  have hd : Multiset.replicate z 1 + R = p.parts := by
    unfold z R
    rw [←Multiset.filter_eq',Multiset.filter_add_not]
  have hc := congrArg Multiset.card hd
  simp only [Multiset.card_add,Multiset.card_replicate] at hc
  change z+R.card=k at hc
  have hs := congrArg Multiset.sum hd
  simp only [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at hs
  rw [p.parts_sum] at hs
  have hR : R.sort∈tuples Odd 0 (k-z) (n-z) 3 := by
    apply (mem_tuples Odd 0 _ _ _ _).mpr
    refine ⟨by rw [Multiset.length_sort]; omega, ?_, good_of_pairwise _ _ _ _ ?_ ?_ ?_⟩
    · have h := congrArg Multiset.sum (Multiset.sort_eq R (·≤·))
      simp only [Multiset.sum_coe] at h
      omega
    · simpa using Multiset.pairwise_sort R (·≤·)
    · intro x hx
      exact hp'.1 x (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hx)).1
    · intro x hx
      have h := Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hx)
      have ho := Nat.odd_iff.mp (hp'.1 x h.1)
      omega
  refine ⟨List.replicate z 1 ++ R.sort, ?_, ?_⟩
  · unfold lossTuples
    apply List.mem_flatMap.mpr
    refine ⟨k,hk,List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (by omega),?_⟩⟩
    rw [if_pos (by omega)]
    exact List.mem_map.mpr ⟨R.sort,hR,rfl⟩
  · rw [←Multiset.coe_add,Multiset.coe_replicate,Multiset.sort_eq]
    exact hd

lemma loss_tuples_valid (n : ℕ) (l : List ℕ) (hl : l∈lossTuples n) :
    ∃ p ∈ tinyLossSet n, (l:Multiset ℕ)=p.parts := by
  classical
  obtain ⟨k,hk,ht⟩ := List.mem_flatMap.mp hl
  obtain ⟨z,hz,ht⟩ := List.mem_flatMap.mp ht
  split at ht
  next h =>
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hvc,hvs,hvg⟩ := (mem_tuples Odd 0 _ _ _ _).mp hv
    have hz' : z≤2 := by have := List.mem_range.mp hz; omega
    have hparts : ∀ x∈((List.replicate z 1 ++ v : List ℕ): Multiset ℕ), Odd x := by
      intro x hx
      change x∈List.replicate z 1 ++ v at hx
      rcases List.mem_append.mp hx with hx|hx
      · have he := List.eq_of_mem_replicate hx
        simp [he]
      · exact good_prop hvg x hx
    let p : Nat.Partition n := ⟨(List.replicate z 1 ++ v : List ℕ), by
      intro x hx
      have ho := Nat.odd_iff.mp (hparts x hx)
      omega, by simp [hvs]; omega⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hparts,?_ ,?_⟩,?_⟩, rfl⟩
    · have hc : p.parts.card=k := by
        simp [p,hvc]
        omega
      rw [hc]
      simp [lossLengths] at hk
      simp [exceptional]
      tauto
    · have hv1 : (1:ℕ) ∉ (v:Multiset ℕ) := by
        intro hv
        have := good_ge hvg 1 hv
        omega
      have hc : p.parts.count 1=z := by
        change ((List.replicate z 1 ++ v : List ℕ):Multiset ℕ).count 1 = z
        rw [←Multiset.coe_add,Multiset.coe_replicate,Multiset.count_add]
        simp [Multiset.count_eq_zero.mpr hv1]
      omega
    · have hc : p.parts.card=k := by simp [p,hvc]; omega
      rw [hc]
      simpa [tinyExceptional,lossLengths] using hk
  next h => simp at ht

lemma loss_card_le_raw (n : ℕ) (hn : n<140) :
    (tinyLossSet n).card ≤ (lossTuples n).length := by
  classical
  rw [← Finset.card_image_of_injective (tinyLossSet n) (show Function.Injective (@Nat.Partition.parts n) from fun p q h=>Nat.Partition.ext h)]
  refine (Finset.card_le_card (t := (lossTuples n).toFinset.image fun l : List ℕ => (l:Multiset ℕ)) ?_).trans
    (Finset.card_image_le.trans (List.toFinset_card_le _))
  intro m hm
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨l,hl,he⟩ := loss_tuples_cover n hn p hp
  exact Finset.mem_image.mpr ⟨l,List.mem_toFinset.mpr hl,he⟩

def lossImages (n : ℕ) : Finset (Multiset ℕ) :=
  (tinyLossSet n).image fun p => P3 p.parts

lemma loss_codes_lower (n : ℕ) (hs : strictAdj (lossCodes n)=true) :
    (lossCodes n).length ≤ (lossImages n).card := by
  classical
  rw [← List.toFinset_card_of_nodup (strictAdj_nodup _ hs)]
  refine (Finset.card_le_card (t := (lossImages n).image imageCode) ?_).trans Finset.card_image_le
  intro x hx
  have h := (mem_codes x ((lossTuples n).map signature)).mp (List.mem_toFinset.mp hx)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  obtain ⟨p,hp,he⟩ := loss_tuples_valid n l hl
  refine Finset.mem_image.mpr ⟨P3 p.parts, Finset.mem_image.mpr ⟨p,hp,rfl⟩, ?_⟩
  rw [←he]
  exact (signature_eq l).symm

lemma good_odd_inj_any (n : ℕ) (hn : 0<n) (p q : Nat.Partition n)
    (hp : p∈goodOdd n) (he : P3 p.parts = P3 q.parts) : p=q := by
  apply Nat.Partition.ext
  rcases goodOdd_choice hp with hex | hones
  · have hnotzero : p.parts.card≠0 := by
      intro h0
      have hz : p.parts=0 := Multiset.card_eq_zero.mp h0
      have hs := p.parts_sum
      rw [hz] at hs
      simp at hs
      omega
    have h3 : 3≤p.parts.card := by
      by_contra! h
      have hc : p.parts.card=1 ∨ p.parts.card=2 := by omega
      rcases hc with hh|hh <;> rw [hh] at hex <;> exact hex (by decide)
    have hlen := same_length_if_three h3 he
    have hexc : p.parts.card≠1 ∧ p.parts.card≠2 ∧ p.parts.card≠3 ∧
        p.parts.card≠6 ∧ p.parts.card≠27 ∧ p.parts.card≠486 := by
      simpa [exceptional] using hex
    obtain ⟨h1,h2,h3',h6,h27,h486⟩ := hexc
    exact EuclidTriple.product_reconstruct p.parts q.parts p.parts.card
      (fun x hx => p.parts_pos hx) (fun x hx => q.parts_pos hx)
      rfl hlen.symm h1 h2 h3' h6 h27 h486 he
  · have hP3 : Multiset.replicate 3 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hones
    have hQ3 : Multiset.replicate 3 1 ≤ q.parts := by
      apply (replicate_three_iff_one q.parts).mp
      rw [←he]
      exact (replicate_three_iff_one p.parts).mpr hP3
    exact reconstruct _ _ (fun x hx => p.parts_pos hx) (fun x hx => q.parts_pos hx)
      ((Multiset.replicate_le_replicate 1).mpr (by decide : 2≤3) |>.trans hP3)
      ((Multiset.replicate_le_replicate 1).mpr (by decide : 2≤3) |>.trans hQ3) he

lemma good_loss_lower (n : ℕ) (hn : 0<n) :
    (goodOdd n).card + (lossImages n).card ≤ (oddImages n).card := by
  classical
  let A := (goodOdd n).image fun p => P3 p.parts
  have hA : A.card=(goodOdd n).card := Finset.card_image_of_injOn (odd_inj n hn)
  have hd : Disjoint A (lossImages n) := by
    rw [Finset.disjoint_left]
    intro m hma hmb
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hma
    obtain ⟨q,hq,he'⟩ := Finset.mem_image.mp hmb
    have hh := good_odd_inj_any n hn p q hp (he.trans he'.symm)
    rw [←hh] at hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mp hq).1
  have hc := Finset.card_union_of_disjoint hd
  have H : A ∪ lossImages n ⊆ oddImages n := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm|hm
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,
      P3_odd p.parts (odd_of_odds (Finset.mem_sdiff.mp hp).1)⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,
      P3_odd p.parts (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩
  have hh := Finset.card_le_card H
  omega

def subsets : List ℕ → List (List ℕ)
| [] => [[]]
| a::t => let xs:=subsets t; xs ++ xs.map (List.cons a)

def pad (n : ℕ) (A : List ℕ) : List (Finset ℕ) :=
  (subsets A).map fun U => ([1,2,3,4,6] ++ U ++ [n-16-U.sum]).toFinset

def extend (δ : ℕ) (l : List ℕ) : Finset ℕ :=
  match l.reverse with
  | [] => ∅
  | a::t => ([1,2,3,4,6] ++ ((a+δ)::t)).toFinset

def seed40 : List (List ℕ) := [[5,7,12],[5,8,11],[5,9,10],[5,19],[7,8,9],[7,17],[8,16],[9,15],[10,14],[11,13],[24]]
def seed42 : List (List ℕ) := [[5,7,14],[5,8,13],[5,9,12],[5,10,11],[5,21],[7,8,11],[7,9,10],[7,19],[8,18],[9,17],[10,16],[11,15],[12,14],[26]]

def badWitnesses (n : ℕ) : List (Finset ℕ) :=
 if 78≤n then pad n [5,7,8,9,10,11] else
 if 66≤n then pad n [5,7,8,9,10] else
 if 55≤n then pad n [5,7,8,9] else
 if n%2=1 then pad n [5,7] else
 if n=40 then seed40.map (extend (n-40)) else seed42.map (extend (n-42))

def witnessValid (n : ℕ) (s : Finset ℕ) : Prop :=
  s.sum id=n ∧ (∀ x∈s,0<x) ∧ fixed⊆s

instance witnessValidDec (n : ℕ) (s : Finset ℕ) : Decidable (witnessValid n s) := by
  unfold witnessValid
  infer_instance

lemma bad_witness_lower (n : ℕ) (hd : (badWitnesses n).Nodup)
    (hv : ∀ s∈badWitnesses n, witnessValid n s) :
    (badWitnesses n).length ≤ (fixedBad n).card := by
  classical
  rw [← List.toFinset_card_of_nodup hd, ←Finset.card_image_of_injective _
    (show Function.Injective (@Finset.val ℕ) from Finset.val_injective)]
  refine (Finset.card_le_card (t := (fixedBad n).image Nat.Partition.parts) ?_).trans Finset.card_image_le
  intro m hm
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hsum,hpos,hfixed⟩ := hv s (List.mem_toFinset.mp hs)
  let p : Nat.Partition n := ⟨s.val,fun hx=>hpos _ hx,by simpa using hsum⟩
  refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.nodup,?_⟩,Finset.val_le_iff.mpr hfixed⟩,rfl⟩
  apply collision_of_fixed
  exact (show ({1,2,3,4,6}:Multiset ℕ)≤fixed.val from by decide).trans (Finset.val_le_iff.mpr hfixed)

def midCheck (n : ℕ) : Bool :=
  strictAdj (lossCodes n) &&
  decide ((badWitnesses n).Nodup ∧ (∀ s∈badWitnesses n, witnessValid n s) ∧
    (lossTuples n).length ≤ (badWitnesses n).length + (lossCodes n).length)

theorem midCheck_sound (n : ℕ) (hn0 : 0<n) (hn : n<140) (h : midCheck n=true) :
    Arxiv.«2408.13346».distinctCount 3 n ≤ Arxiv.«2408.13346».oddCount 3 n := by
  simp only [midCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have h1 := nodupImages_le_good n hn0
  have h2 := good_card n
  have h3 := good_loss_lower n hn0
  have h4 := goodOdd_card n
  have h5 := euler_cardinality n
  have h6 := loss_card_le_raw n hn
  have h7 := loss_codes_lower n h.1
  have h8 := bad_witness_lower n h.2.1 h.2.2.1
  have h9 := tiny_loss_split n
  have h10 := bad_split n
  have h11 := midLoss_le_missingBad n hn
  rw [Arxiv.«2408.13346».exact_distinctCount,Arxiv.«2408.13346».exact_oddCount]
  omega

end TripleFinite
#print axioms TripleFinite.midCheck_sound
