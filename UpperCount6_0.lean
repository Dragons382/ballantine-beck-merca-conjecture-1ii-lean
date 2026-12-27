module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6
public import UpperCount3_0
public import UpperCount3_1
public import UpperCount3_2
public import UpperCount3_3
public import UpperCount3_4
public import UpperCount4_0
public import UpperCount4_1
public import UpperCount4_2
public import UpperCount5_0

/-! # UpperCount6_0: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_6_50_1 : countSmart 6 50 1=391 := by
  rw [countSmart]
  have hf : (List.range (50/6+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_5_49_1,c_5_47_3,c_5_45_5,c_5_43_7]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_6_54_1 : countSmart 6 54 1=532 := by
  rw [countSmart]
  have hf : (List.range (54/6+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_5_53_1,c_5_51_3,c_5_49_5,c_5_47_7,c_5_45_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_6_62_1 : countSmart 6 62 1=931 := by
  rw [countSmart]
  have hf : (List.range (62/6+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_5_61_1,c_5_59_3,c_5_57_5,c_5_55_7,c_5_53_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_6_78_1 : countSmart 6 78 1=2432 := by
  rw [countSmart]
  have hf : (List.range (78/6+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_5_77_1,c_5_75_3,c_5_73_5,c_5_71_7,c_5_69_9,c_5_67_11,c_5_65_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_6_108_1 : countSmart 6 108 1=9975 := by
  rw [countSmart]
  have hf : (List.range (108/6+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_5_107_1,c_5_105_3,c_5_103_5,c_5_101_7,c_5_99_9,c_5_97_11,c_5_95_13,c_5_93_15,c_5_91_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_6_138_1 : countSmart 6 138 1=29941 := by
  rw [countSmart]
  have hf : (List.range (138/6+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_5_137_1,c_5_135_3,c_5_133_5,c_5_131_7,c_5_129_9,c_5_127_11,c_5_125_13,c_5_123_15,c_5_121_17,c_5_119_19,c_5_117_21,c_5_115_23]
  <;> decide
end UpperCert
