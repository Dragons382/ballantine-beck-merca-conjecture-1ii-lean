module

public import FiniteMidSound

/-! # MidBlocks: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open Finset Multiset
namespace TripleFinite
open TriplePartition

def segmentCount (n k z : ℕ) : ℕ :=
  if z≤k ∧ z≤n then (tuples Odd 0 (k-z) (n-z) 3).length else 0

lemma segment_len (n k z : ℕ) :
    (if z≤k ∧ z≤n then (tuples Odd 0 (k-z) (n-z) 3).map
      (fun l => List.replicate z 1 ++ l) else []).length = segmentCount n k z := by
  unfold segmentCount
  split <;> simp_all

lemma lossTuples_len (n : ℕ) : (lossTuples n).length =
    ((segmentCount n 1 0+segmentCount n 1 1+segmentCount n 1 2)+
     (segmentCount n 2 0+segmentCount n 2 1+segmentCount n 2 2)+
     (segmentCount n 3 0+segmentCount n 3 1+segmentCount n 3 2)+
     (segmentCount n 6 0+segmentCount n 6 1+segmentCount n 6 2)) := by
  unfold lossTuples lossLengths
  rw [show List.range 3 = [0,1,2] by decide]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,add_zero,segment_len]
  omega

lemma segmentCount_zero_parity (n k z : ℕ) (hp : n%2≠k%2) :
    segmentCount n k z=0 := by
  unfold segmentCount
  split
  next hz =>
    suffices h : tuples Odd 0 (k-z) (n-z) 3 = [] by simp [h]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨hlen,hsum,hgood⟩ := (mem_tuples Odd 0 _ _ _ _).mp hl
    have h := halves_sum (l:Multiset ℕ) (fun x hx=>good_prop hgood x hx)
    have hc : (l : Multiset ℕ).card = k-z := by simpa using hlen
    simp only [hc,Multiset.sum_coe,hsum] at h
    omega
  next h => rfl

def validLossRow (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.sum=n ∧ (∀ x∈l, Odd x) ∧ l.length∈lossLengths ∧ l.count 1≤2)

lemma validLossRow_part (n : ℕ) (l : List ℕ) (h : validLossRow n l=true) :
    ∃ p∈tinyLossSet n, (l:Multiset ℕ)=p.parts := by
  simp only [validLossRow,decide_eq_true_eq] at h
  let p : Nat.Partition n := ⟨l, fun hx => by
    have ho := Nat.odd_iff.mp (h.2.1 _ hx)
    omega, by simpa using h.1⟩
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.1,?_ ,?_⟩,?_⟩,rfl⟩
  · have hh : p.parts.card∈tinyExceptional := by
      simpa [p,tinyExceptional,lossLengths] using h.2.2.1
    simp [tinyExceptional] at hh
    simp [exceptional,p] at *
    tauto
  · simpa [p] using h.2.2.2
  · simpa [p,tinyExceptional,lossLengths] using h.2.2.1

lemma lossRows_lower (n : ℕ) (rows : List (List ℕ)) (hv : rows.all (validLossRow n)=true)
    (hs : strictAdj (rows.map signature)=true) : rows.length≤(lossImages n).card := by
  classical
  have hnd := strictAdj_nodup _ hs
  have hlen : (rows.map signature).toFinset.card=rows.length := by
    rw [List.toFinset_card_of_nodup hnd,List.length_map]
  rw [←hlen]
  refine (Finset.card_le_card (t := (lossImages n).image imageCode) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  have h := List.all_eq_true.mp hv l hl
  obtain ⟨p,hp,he⟩ := validLossRow_part n l h
  refine Finset.mem_image.mpr ⟨P3 p.parts,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
  rw [←he]
  exact (signature_eq l).symm

lemma midBlocks_sound (n : ℕ) (hn0 : 0<n) (hn : n<140)
    (rows : List (List ℕ)) (hv : rows.all (validLossRow n)=true)
    (hs : strictAdj (rows.map signature)=true)
    (hw : (badWitnesses n).Nodup)
    (hwv : ∀ s∈badWitnesses n, witnessValid n s)
    (hb : (lossTuples n).length≤(badWitnesses n).length+rows.length) :
    Arxiv.«2408.13346».distinctCount 3 n ≤ Arxiv.«2408.13346».oddCount 3 n := by
  have h1 := nodupImages_le_good n hn0
  have h2 := good_card n
  have h3 := good_loss_lower n hn0
  have h4 := goodOdd_card n
  have h5 := euler_cardinality n
  have h6 := loss_card_le_raw n hn
  have h7 := lossRows_lower n rows hv hs
  have h8 := bad_witness_lower n hw hwv
  have h9 := tiny_loss_split n
  have h10 := bad_split n
  have h11 := midLoss_le_missingBad n hn
  rw [Arxiv.«2408.13346».exact_distinctCount,Arxiv.«2408.13346».exact_oddCount]
  omega
end TripleFinite
#print axioms TripleFinite.midBlocks_sound
