module

public import FastSmall

/-! # BlockTools: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace TripleFinite
lemma all_append_true {α : Type} (f : α→Bool) (a b : List α) (ha : a.all f=true) (hb : b.all f=true) : (a++b).all f=true := by simp [List.all_append,ha,hb]
lemma range_count_succ {α : Type} (f : ℕ→List α) (m : ℕ) :
 ((List.range (m+1)).flatMap f).length=((List.range m).flatMap f).length+(f m).length := by rw [List.range_succ,List.flatMap_append,List.length_append]; simp
def longSegment (n k : ℕ) : List (List ℕ) :=
 if 4≤k then (tuples (fun _ => True) 1 k n 1).filter fun l => decide (products l 3).Nodup else []
lemma longStrict_length (n : ℕ) : (longStrict n).length=((List.range (n+1)).flatMap (longSegment n)).length := rfl
lemma good_min_sum {l : List ℕ} {lo : ℕ} (h : Good (fun _ => True) 1 lo l) :
 2*l.sum ≥ l.length*(2*lo+l.length-1) := by
 induction l generalizing lo with
 | nil => simp
 | cons a t ih =>
   change lo≤a ∧ True ∧ Good (fun _ => True) 1 (a+1) t at h
   have H:=ih h.2.2
   simp only [List.sum_cons,List.length_cons]
   have hA : 2*a+t.length*(2*(a+1)+t.length-1) ≥ (t.length+1)*(2*lo+(t.length+1)-1) := by
    have hB : 2*(a+1)+t.length-1=2*a+t.length+1 := by omega
    rw [hB]
    have hC : 2*lo+(t.length+1)-1=2*lo+t.length := by omega
    rw [hC]
    nlinarith
   omega
lemma longSegment_empty (n k : ℕ) (h : 2*n<k*(k+1)) : longSegment n k=[] := by
 unfold longSegment
 split
 · apply List.eq_nil_iff_forall_not_mem.mpr
   intro l hl
   have hm := (mem_tuples _ _ _ _ _ _).mp (List.mem_filter.mp hl).1
   have hs:=good_min_sum hm.2.2
   rw [hm.1,hm.2.1] at hs
   have hE : 2*1+k-1=k+1 := by omega
   rw [hE] at hs
   omega
 · rfl
end TripleFinite
