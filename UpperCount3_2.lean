module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6

/-! # UpperCount3_2: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_19 : countSmart 3 85 19=24 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_19,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_21 : countSmart 3 85 21=16 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_23 : countSmart 3 85 23=10 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_25 : countSmart 3 85 25=5 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_27 : countSmart 3 85 27=2 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_7 : countSmart 3 87 7=108 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_7,c_2_78_9,c_2_76_11,c_2_74_13,c_2_72_15,c_2_70_17,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_9 : countSmart 3 87 9=91 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_9,c_2_76_11,c_2_74_13,c_2_72_15,c_2_70_17,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_11 : countSmart 3 87 11=75 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_11,c_2_74_13,c_2_72_15,c_2_70_17,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_13 : countSmart 3 87 13=61 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_13,c_2_72_15,c_2_70_17,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_15 : countSmart 3 87 15=48 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_15,c_2_70_17,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_17 : countSmart 3 87 17=37 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_17,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_19 : countSmart 3 87 19=27 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_19,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_21 : countSmart 3 87 21=19 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_21,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_23 : countSmart 3 87 23=12 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_23,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_25 : countSmart 3 87 25=7 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_25,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_27 : countSmart 3 87 27=3 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_27,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_87_29 : countSmart 3 87 29=1 := by
  rw [countSmart]
  have hf : (List.range (87/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_7 : countSmart 3 89 7=114 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_7,c_2_80_9,c_2_78_11,c_2_76_13,c_2_74_15,c_2_72_17,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_9 : countSmart 3 89 9=96 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_9,c_2_78_11,c_2_76_13,c_2_74_15,c_2_72_17,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_11 : countSmart 3 89 11=80 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_11,c_2_76_13,c_2_74_15,c_2_72_17,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_13 : countSmart 3 89 13=65 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_13,c_2_74_15,c_2_72_17,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_15 : countSmart 3 89 15=52 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_15,c_2_72_17,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_17 : countSmart 3 89 17=40 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_17,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_19 : countSmart 3 89 19=30 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_19,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_21 : countSmart 3 89 21=21 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_21,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_23 : countSmart 3 89 23=14 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_23,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_25 : countSmart 3 89 25=8 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_25,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_27 : countSmart 3 89 27=4 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_27,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_89_29 : countSmart 3 89 29=1 := by
  rw [countSmart]
  have hf : (List.range (89/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_7 : countSmart 3 91 7=120 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_7,c_2_82_9,c_2_80_11,c_2_78_13,c_2_76_15,c_2_74_17,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_9 : countSmart 3 91 9=102 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_9,c_2_80_11,c_2_78_13,c_2_76_15,c_2_74_17,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_11 : countSmart 3 91 11=85 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_11,c_2_78_13,c_2_76_15,c_2_74_17,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_13 : countSmart 3 91 13=70 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_13,c_2_76_15,c_2_74_17,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_15 : countSmart 3 91 15=56 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_15,c_2_74_17,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_17 : countSmart 3 91 17=44 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_17,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_19 : countSmart 3 91 19=33 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_19,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_21 : countSmart 3 91 21=24 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_21,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_23 : countSmart 3 91 23=16 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_23,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_25 : countSmart 3 91 25=10 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_25,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_27 : countSmart 3 91 27=5 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_27,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_91_29 : countSmart 3 91 29=2 := by
  rw [countSmart]
  have hf : (List.range (91/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_5 : countSmart 3 93 5=147 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_5,c_2_86_7,c_2_84_9,c_2_82_11,c_2_80_13,c_2_78_15,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_7 : countSmart 3 93 7=127 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_7,c_2_84_9,c_2_82_11,c_2_80_13,c_2_78_15,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_9 : countSmart 3 93 9=108 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_9,c_2_82_11,c_2_80_13,c_2_78_15,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_11 : countSmart 3 93 11=91 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_11,c_2_80_13,c_2_78_15,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_13 : countSmart 3 93 13=75 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_13,c_2_78_15,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_15 : countSmart 3 93 15=61 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_15,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_17 : countSmart 3 93 17=48 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_17,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_19 : countSmart 3 93 19=37 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_19,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_21 : countSmart 3 93 21=27 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_21,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_23 : countSmart 3 93 23=19 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_23,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_25 : countSmart 3 93 25=12 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_25,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_27 : countSmart 3 93 27=7 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_27,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_29 : countSmart 3 93 29=3 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_29,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_93_31 : countSmart 3 93 31=1 := by
  rw [countSmart]
  have hf : (List.range (93/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_5 : countSmart 3 95 5=154 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_5,c_2_88_7,c_2_86_9,c_2_84_11,c_2_82_13,c_2_80_15,c_2_78_17,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_7 : countSmart 3 95 7=133 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_7,c_2_86_9,c_2_84_11,c_2_82_13,c_2_80_15,c_2_78_17,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_9 : countSmart 3 95 9=114 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_9,c_2_84_11,c_2_82_13,c_2_80_15,c_2_78_17,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_11 : countSmart 3 95 11=96 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_11,c_2_82_13,c_2_80_15,c_2_78_17,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_15 : countSmart 3 95 15=65 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_15,c_2_78_17,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_17 : countSmart 3 95 17=52 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_17,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_19 : countSmart 3 95 19=40 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_19,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_21 : countSmart 3 95 21=30 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_21,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_23 : countSmart 3 95 23=21 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_23,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_25 : countSmart 3 95 25=14 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_25,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_27 : countSmart 3 95 27=8 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_27,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_29 : countSmart 3 95 29=4 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_29,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_95_31 : countSmart 3 95 31=1 := by
  rw [countSmart]
  have hf : (List.range (95/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_5 : countSmart 3 97 5=161 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_5,c_2_90_7,c_2_88_9,c_2_86_11,c_2_84_13,c_2_82_15,c_2_80_17,c_2_78_19,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_7 : countSmart 3 97 7=140 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_7,c_2_88_9,c_2_86_11,c_2_84_13,c_2_82_15,c_2_80_17,c_2_78_19,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_9 : countSmart 3 97 9=120 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_9,c_2_86_11,c_2_84_13,c_2_82_15,c_2_80_17,c_2_78_19,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_15 : countSmart 3 97 15=70 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_15,c_2_80_17,c_2_78_19,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_17 : countSmart 3 97 17=56 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_17,c_2_78_19,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_19 : countSmart 3 97 19=44 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_19,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_21 : countSmart 3 97 21=33 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_21,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_23 : countSmart 3 97 23=24 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_23,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_25 : countSmart 3 97 25=16 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_25,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_27 : countSmart 3 97 27=10 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_27,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_29 : countSmart 3 97 29=5 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_29,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_97_31 : countSmart 3 97 31=2 := by
  rw [countSmart]
  have hf : (List.range (97/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_3 : countSmart 3 99 3=192 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_3,c_2_94_5,c_2_92_7,c_2_90_9,c_2_88_11,c_2_86_13,c_2_84_15,c_2_82_17,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_5 : countSmart 3 99 5=169 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_5,c_2_92_7,c_2_90_9,c_2_88_11,c_2_86_13,c_2_84_15,c_2_82_17,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_7 : countSmart 3 99 7=147 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_7,c_2_90_9,c_2_88_11,c_2_86_13,c_2_84_15,c_2_82_17,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_13 : countSmart 3 99 13=91 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_13,c_2_84_15,c_2_82_17,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_15 : countSmart 3 99 15=75 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_15,c_2_82_17,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_17 : countSmart 3 99 17=61 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_17,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_19 : countSmart 3 99 19=48 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_19,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_21 : countSmart 3 99 21=37 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_21,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_23 : countSmart 3 99 23=27 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_23,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_25 : countSmart 3 99 25=19 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_25,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_27 : countSmart 3 99 27=12 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_27,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_29 : countSmart 3 99 29=7 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_29,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_31 : countSmart 3 99 31=3 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_31,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_99_33 : countSmart 3 99 33=1 := by
  rw [countSmart]
  have hf : (List.range (99/3+1)).filter (fun a => decide (33≤a ∧ Odd a)) = [33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_3 : countSmart 3 101 3=200 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_98_3,c_2_96_5,c_2_94_7,c_2_92_9,c_2_90_11,c_2_88_13,c_2_86_15,c_2_84_17,c_2_82_19,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_5 : countSmart 3 101 5=176 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_5,c_2_94_7,c_2_92_9,c_2_90_11,c_2_88_13,c_2_86_15,c_2_84_17,c_2_82_19,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_13 : countSmart 3 101 13=96 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_13,c_2_86_15,c_2_84_17,c_2_82_19,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_15 : countSmart 3 101 15=80 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_15,c_2_84_17,c_2_82_19,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_17 : countSmart 3 101 17=65 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_17,c_2_82_19,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_19 : countSmart 3 101 19=52 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_19,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
end UpperCert
