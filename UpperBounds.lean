module

public import UpperCount6_0
public import OddMid

/-! # UpperBounds: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace TripleFinite
theorem upper_even_50 : (upperEven 50).length=404 := by
  rw [upperEven,List.length_append,←countFast_eq 2 50 1,←countFast_eq 6 50 1,←countSmart_eq 2 50 1,←countSmart_eq 6 50 1,UpperCert.c_2_50_1,UpperCert.c_6_50_1]
#print axioms upper_even_50
theorem upper_even_54 : (upperEven 54).length=546 := by
  rw [upperEven,List.length_append,←countFast_eq 2 54 1,←countFast_eq 6 54 1,←countSmart_eq 2 54 1,←countSmart_eq 6 54 1,UpperCert.c_2_54_1,UpperCert.c_6_54_1]
#print axioms upper_even_54
theorem upper_even_62 : (upperEven 62).length=947 := by
  rw [upperEven,List.length_append,←countFast_eq 2 62 1,←countFast_eq 6 62 1,←countSmart_eq 2 62 1,←countSmart_eq 6 62 1,UpperCert.c_2_62_1,UpperCert.c_6_62_1]
#print axioms upper_even_62
theorem upper_even_78 : (upperEven 78).length=2452 := by
  rw [upperEven,List.length_append,←countFast_eq 2 78 1,←countFast_eq 6 78 1,←countSmart_eq 2 78 1,←countSmart_eq 6 78 1,UpperCert.c_2_78_1,UpperCert.c_6_78_1]
#print axioms upper_even_78
theorem upper_even_108 : (upperEven 108).length=10002 := by
  rw [upperEven,List.length_append,←countFast_eq 2 108 1,←countFast_eq 6 108 1,←countSmart_eq 2 108 1,←countSmart_eq 6 108 1,UpperCert.c_2_108_1,UpperCert.c_6_108_1]
#print axioms upper_even_108
theorem upper_even_138 : (upperEven 138).length=29976 := by
  rw [upperEven,List.length_append,←countFast_eq 2 138 1,←countFast_eq 6 138 1,←countSmart_eq 2 138 1,←countSmart_eq 6 138 1,UpperCert.c_2_138_1,UpperCert.c_6_138_1]
#print axioms upper_even_138
theorem upper_odd_49 : (upperOdd 49).length=57 := by
  rw [upperOdd,List.length_append,←countFast_eq 1 49 1,←countFast_eq 3 49 1,←countSmart_eq 1 49 1,←countSmart_eq 3 49 1,UpperCert.c_1_49_1,UpperCert.c_3_49_1]
#print axioms upper_odd_49
theorem upper_odd_75 : (upperOdd 75).length=128 := by
  rw [upperOdd,List.length_append,←countFast_eq 1 75 1,←countFast_eq 3 75 1,←countSmart_eq 1 75 1,←countSmart_eq 3 75 1,UpperCert.c_1_75_1,UpperCert.c_3_75_1]
#print axioms upper_odd_75
end TripleFinite
