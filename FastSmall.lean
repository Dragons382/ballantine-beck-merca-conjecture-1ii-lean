module

public import SmallSound

/-! # FastSmall: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace TripleFinite
open Finset Multiset
def validOddRow (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.sum=n) && l.all (fun x => decide (0<x ∧ Odd x))
def lowerCheck (n : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.all (validOddRow n) && strictAdj (rows.map signature)
theorem lowerCheck_sound (n : ℕ) (rows : List (List ℕ)) (h : lowerCheck n rows=true) :
    rows.length ≤ (TriplePartition.oddImages n).card := by
  simp only [lowerCheck,Bool.and_eq_true] at h
  classical
  have hd := strictAdj_nodup _ h.2
  have hlen : (rows.map signature).length=rows.length := by simp
  rw [←hlen,←List.toFinset_card_of_nodup hd]
  refine (Finset.card_le_card (t := (TriplePartition.oddImages n).image imageCode) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  have hv := List.all_eq_true.mp h.1 l hl
  simp only [validOddRow,Bool.and_eq_true,decide_eq_true_eq] at hv
  let p : Nat.Partition n := ⟨(l:Multiset ℕ),fun hy => ((decide_eq_true_eq.mp (List.all_eq_true.mp hv.2 _ hy))).1,by simpa using hv.1⟩
  have hpodd : ∀ y∈p.parts, Odd y := fun y hy => (decide_eq_true_eq.mp (List.all_eq_true.mp hv.2 y hy)).2
  refine Finset.mem_image.mpr ⟨TriplePartition.P3 p.parts,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,TriplePartition.P3_odd _ hpodd⟩
  · exact (signature_eq l).symm
theorem fastSmall_sound (n : ℕ) (rows : List (List ℕ)) (h : lowerCheck n rows=true)
    (hu : 1+(longStrict n).length+(singletonProducts n).length≤rows.length) :
    Arxiv.«2408.13346».distinctCount 3 n ≤ Arxiv.«2408.13346».oddCount 3 n := by
  rw [Arxiv.«2408.13346».exact_distinctCount,Arxiv.«2408.13346».exact_oddCount]
  exact (nodupImages_upper n).trans (hu.trans (lowerCheck_sound n rows h))
end TripleFinite
#print axioms TripleFinite.fastSmall_sound
