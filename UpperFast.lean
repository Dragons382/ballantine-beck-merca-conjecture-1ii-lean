module

public import SmallSound

/-! # UpperFast: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace TripleFinite
lemma filt_range_eq (k n lo : ℕ) (hk : 0<k) :
    (List.range (n+1)).filter (fun a=>decide (lo≤a ∧ Odd a ∧ a*k≤n)) =
      (List.range (n/k+1)).filter (fun a=>decide (lo≤a ∧ Odd a)) := by
  apply List.Perm.eq_of_pairwise (le:= (·≤·)) (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
  · exact List.Pairwise.filter _ List.pairwise_le_range
  · exact List.Pairwise.filter _ List.pairwise_le_range
  · apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range) (List.Nodup.filter _ List.nodup_range)).mpr
    intro a
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    rw [←Nat.le_div_iff_mul_le hk]
    have h := Nat.div_le_self n k
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨by omega,h2,h3⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨by omega,h2,h3,by omega⟩
def countFast : ℕ → ℕ → ℕ → ℕ
| 0,n,_ => if n=0 then 1 else 0
| k+1,n,lo => (((List.range (n/(k+1)+1)).filter fun a => decide (lo≤a ∧ Odd a)).map fun a => countFast k (n-a) a).sum
theorem countFast_eq (k n lo : ℕ) : countFast k n lo=(tuples Odd 0 k n lo).length := by
  induction k generalizing n lo with
  | zero => simp [countFast,tuples]; split <;> simp_all
  | succ k ih =>
    simp only [countFast,tuples,List.length_flatMap,List.length_map,Nat.add_zero,filt_range_eq (k+1) n lo (by omega),ih]
end TripleFinite
#print axioms TripleFinite.countFast_eq
