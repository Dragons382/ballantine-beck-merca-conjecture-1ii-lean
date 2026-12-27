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

/-! # UpperCount4_1: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_90_11 : countSmart 4 90 11=150 := by
  rw [countSmart]
  have hf : (List.range (90/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_79_11,c_3_77_13,c_3_75_15,c_3_73_17,c_3_71_19,c_3_69_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_90_13 : countSmart 4 90 13=94 := by
  rw [countSmart]
  have hf : (List.range (90/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_77_13,c_3_75_15,c_3_73_17,c_3_71_19,c_3_69_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_90_15 : countSmart 4 90 15=54 := by
  rw [countSmart]
  have hf : (List.range (90/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_15,c_3_73_17,c_3_71_19,c_3_69_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_90_17 : countSmart 4 90 17=27 := by
  rw [countSmart]
  have hf : (List.range (90/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_73_17,c_3_71_19,c_3_69_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_92_9 : countSmart 4 92 9=249 := by
  rw [countSmart]
  have hf : (List.range (92/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_9,c_3_81_11,c_3_79_13,c_3_77_15,c_3_75_17,c_3_73_19,c_3_71_21,c_3_69_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_92_11 : countSmart 4 92 11=169 := by
  rw [countSmart]
  have hf : (List.range (92/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_11,c_3_79_13,c_3_77_15,c_3_75_17,c_3_73_19,c_3_71_21,c_3_69_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_92_13 : countSmart 4 92 13=108 := by
  rw [countSmart]
  have hf : (List.range (92/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_79_13,c_3_77_15,c_3_75_17,c_3_73_19,c_3_71_21,c_3_69_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_92_15 : countSmart 4 92 15=64 := by
  rw [countSmart]
  have hf : (List.range (92/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_77_15,c_3_75_17,c_3_73_19,c_3_71_21,c_3_69_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_92_23 : countSmart 4 92 23=1 := by
  rw [countSmart]
  have hf : (List.range (92/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_69_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_94_7 : countSmart 4 94 7=378 := by
  rw [countSmart]
  have hf : (List.range (94/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_7,c_3_85_9,c_3_83_11,c_3_81_13,c_3_79_15,c_3_77_17,c_3_75_19,c_3_73_21,c_3_71_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_94_9 : countSmart 4 94 9=270 := by
  rw [countSmart]
  have hf : (List.range (94/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_85_9,c_3_83_11,c_3_81_13,c_3_79_15,c_3_77_17,c_3_75_19,c_3_73_21,c_3_71_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_94_11 : countSmart 4 94 11=185 := by
  rw [countSmart]
  have hf : (List.range (94/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_11,c_3_81_13,c_3_79_15,c_3_77_17,c_3_75_19,c_3_73_21,c_3_71_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_94_13 : countSmart 4 94 13=120 := by
  rw [countSmart]
  have hf : (List.range (94/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_13,c_3_79_15,c_3_77_17,c_3_75_19,c_3_73_21,c_3_71_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_94_23 : countSmart 4 94 23=1 := by
  rw [countSmart]
  have hf : (List.range (94/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_71_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_96_7 : countSmart 4 96 7=411 := by
  rw [countSmart]
  have hf : (List.range (96/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_89_7,c_3_87_9,c_3_85_11,c_3_83_13,c_3_81_15,c_3_79_17,c_3_77_19,c_3_75_21,c_3_73_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_96_9 : countSmart 4 96 9=297 := by
  rw [countSmart]
  have hf : (List.range (96/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_9,c_3_85_11,c_3_83_13,c_3_81_15,c_3_79_17,c_3_77_19,c_3_75_21,c_3_73_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_96_11 : countSmart 4 96 11=206 := by
  rw [countSmart]
  have hf : (List.range (96/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_85_11,c_3_83_13,c_3_81_15,c_3_79_17,c_3_77_19,c_3_75_21,c_3_73_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_96_21 : countSmart 4 96 21=9 := by
  rw [countSmart]
  have hf : (List.range (96/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_21,c_3_73_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_96_23 : countSmart 4 96 23=2 := by
  rw [countSmart]
  have hf : (List.range (96/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_73_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_98_5 : countSmart 4 98 5=588 := by
  rw [countSmart]
  have hf : (List.range (98/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_93_5,c_3_91_7,c_3_89_9,c_3_87_11,c_3_85_13,c_3_83_15,c_3_81_17,c_3_79_19,c_3_77_21,c_3_75_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_98_7 : countSmart 4 98 7=441 := by
  rw [countSmart]
  have hf : (List.range (98/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_91_7,c_3_89_9,c_3_87_11,c_3_85_13,c_3_83_15,c_3_81_17,c_3_79_19,c_3_77_21,c_3_75_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_98_9 : countSmart 4 98 9=321 := by
  rw [countSmart]
  have hf : (List.range (98/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_89_9,c_3_87_11,c_3_85_13,c_3_83_15,c_3_81_17,c_3_79_19,c_3_77_21,c_3_75_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_98_21 : countSmart 4 98 21=11 := by
  rw [countSmart]
  have hf : (List.range (98/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_77_21,c_3_75_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_98_23 : countSmart 4 98 23=3 := by
  rw [countSmart]
  have hf : (List.range (98/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_100_5 : countSmart 4 100 5=632 := by
  rw [countSmart]
  have hf : (List.range (100/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_95_5,c_3_93_7,c_3_91_9,c_3_89_11,c_3_87_13,c_3_85_15,c_3_83_17,c_3_81_19,c_3_79_21,c_3_77_23,c_3_75_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_100_7 : countSmart 4 100 7=478 := by
  rw [countSmart]
  have hf : (List.range (100/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_93_7,c_3_91_9,c_3_89_11,c_3_87_13,c_3_85_15,c_3_83_17,c_3_81_19,c_3_79_21,c_3_77_23,c_3_75_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_100_19 : countSmart 4 100 19=34 := by
  rw [countSmart]
  have hf : (List.range (100/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_19,c_3_79_21,c_3_77_23,c_3_75_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_100_21 : countSmart 4 100 21=15 := by
  rw [countSmart]
  have hf : (List.range (100/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_79_21,c_3_77_23,c_3_75_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_100_23 : countSmart 4 100 23=5 := by
  rw [countSmart]
  have hf : (List.range (100/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_77_23,c_3_75_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_100_25 : countSmart 4 100 25=1 := by
  rw [countSmart]
  have hf : (List.range (100/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_102_3 : countSmart 4 102 3=864 := by
  rw [countSmart]
  have hf : (List.range (102/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_99_3,c_3_97_5,c_3_95_7,c_3_93_9,c_3_91_11,c_3_89_13,c_3_87_15,c_3_85_17,c_3_83_19,c_3_81_21,c_3_79_23,c_3_77_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_102_5 : countSmart 4 102 5=672 := by
  rw [countSmart]
  have hf : (List.range (102/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_97_5,c_3_95_7,c_3_93_9,c_3_91_11,c_3_89_13,c_3_87_15,c_3_85_17,c_3_83_19,c_3_81_21,c_3_79_23,c_3_77_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_102_19 : countSmart 4 102 19=39 := by
  rw [countSmart]
  have hf : (List.range (102/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_19,c_3_81_21,c_3_79_23,c_3_77_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_102_21 : countSmart 4 102 21=18 := by
  rw [countSmart]
  have hf : (List.range (102/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_21,c_3_79_23,c_3_77_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_102_23 : countSmart 4 102 23=6 := by
  rw [countSmart]
  have hf : (List.range (102/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_79_23,c_3_77_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_102_25 : countSmart 4 102 25=1 := by
  rw [countSmart]
  have hf : (List.range (102/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_77_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_104_3 : countSmart 4 104 3=920 := by
  rw [countSmart]
  have hf : (List.range (104/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_101_3,c_3_99_5,c_3_97_7,c_3_95_9,c_3_93_11,c_3_91_13,c_3_89_15,c_3_87_17,c_3_85_19,c_3_83_21,c_3_81_23,c_3_79_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_104_17 : countSmart 4 104 17=84 := by
  rw [countSmart]
  have hf : (List.range (104/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_17,c_3_85_19,c_3_83_21,c_3_81_23,c_3_79_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_104_19 : countSmart 4 104 19=47 := by
  rw [countSmart]
  have hf : (List.range (104/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_85_19,c_3_83_21,c_3_81_23,c_3_79_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_104_21 : countSmart 4 104 21=23 := by
  rw [countSmart]
  have hf : (List.range (104/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_21,c_3_81_23,c_3_79_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_104_23 : countSmart 4 104 23=9 := by
  rw [countSmart]
  have hf : (List.range (104/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_23,c_3_79_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_104_25 : countSmart 4 104 25=2 := by
  rw [countSmart]
  have hf : (List.range (104/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_79_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_106_1 : countSmart 4 106 1=1215 := by
  rw [countSmart]
  have hf : (List.range (106/4+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_105_1,c_3_103_3,c_3_101_5,c_3_99_7,c_3_97_9,c_3_95_11,c_3_93_13,c_3_91_15,c_3_89_17,c_3_87_19,c_3_85_21,c_3_83_23,c_3_81_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_106_17 : countSmart 4 106 17=94 := by
  rw [countSmart]
  have hf : (List.range (106/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_89_17,c_3_87_19,c_3_85_21,c_3_83_23,c_3_81_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_106_19 : countSmart 4 106 19=54 := by
  rw [countSmart]
  have hf : (List.range (106/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_19,c_3_85_21,c_3_83_23,c_3_81_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_106_21 : countSmart 4 106 21=27 := by
  rw [countSmart]
  have hf : (List.range (106/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_85_21,c_3_83_23,c_3_81_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_106_23 : countSmart 4 106 23=11 := by
  rw [countSmart]
  have hf : (List.range (106/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_23,c_3_81_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_106_25 : countSmart 4 106 25=3 := by
  rw [countSmart]
  have hf : (List.range (106/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_15 : countSmart 4 108 15=169 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_93_15,c_3_91_17,c_3_89_19,c_3_87_21,c_3_85_23,c_3_83_25,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_17 : countSmart 4 108 17=108 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_91_17,c_3_89_19,c_3_87_21,c_3_85_23,c_3_83_25,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_19 : countSmart 4 108 19=64 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_89_19,c_3_87_21,c_3_85_23,c_3_83_25,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_21 : countSmart 4 108 21=34 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_21,c_3_85_23,c_3_83_25,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_23 : countSmart 4 108 23=15 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_85_23,c_3_83_25,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_25 : countSmart 4 108 25=5 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_25,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_108_27 : countSmart 4 108 27=1 := by
  rw [countSmart]
  have hf : (List.range (108/4+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_15 : countSmart 4 110 15=185 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_95_15,c_3_93_17,c_3_91_19,c_3_89_21,c_3_87_23,c_3_85_25,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_17 : countSmart 4 110 17=120 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_93_17,c_3_91_19,c_3_89_21,c_3_87_23,c_3_85_25,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_19 : countSmart 4 110 19=72 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_91_19,c_3_89_21,c_3_87_23,c_3_85_25,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_21 : countSmart 4 110 21=39 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_89_21,c_3_87_23,c_3_85_25,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_23 : countSmart 4 110 23=18 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_23,c_3_85_25,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_25 : countSmart 4 110 25=6 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_85_25,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_110_27 : countSmart 4 110 27=1 := by
  rw [countSmart]
  have hf : (List.range (110/4+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_83_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_13 : countSmart 4 112 13=297 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_99_13,c_3_97_15,c_3_95_17,c_3_93_19,c_3_91_21,c_3_89_23,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_15 : countSmart 4 112 15=206 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_97_15,c_3_95_17,c_3_93_19,c_3_91_21,c_3_89_23,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_17 : countSmart 4 112 17=136 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_95_17,c_3_93_19,c_3_91_21,c_3_89_23,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_19 : countSmart 4 112 19=84 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_93_19,c_3_91_21,c_3_89_23,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_21 : countSmart 4 112 21=47 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_91_21,c_3_89_23,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_23 : countSmart 4 112 23=23 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_89_23,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_112_25 : countSmart 4 112 25=9 := by
  rw [countSmart]
  have hf : (List.range (112/4+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_87_25,c_3_85_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_114_13 : countSmart 4 114 13=321 := by
  rw [countSmart]
  have hf : (List.range (114/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_101_13,c_3_99_15,c_3_97_17,c_3_95_19,c_3_93_21,c_3_91_23,c_3_89_25,c_3_87_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_114_15 : countSmart 4 114 15=225 := by
  rw [countSmart]
  have hf : (List.range (114/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_99_15,c_3_97_17,c_3_95_19,c_3_93_21,c_3_91_23,c_3_89_25,c_3_87_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_114_17 : countSmart 4 114 17=150 := by
  rw [countSmart]
  have hf : (List.range (114/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_97_17,c_3_95_19,c_3_93_21,c_3_91_23,c_3_89_25,c_3_87_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_114_19 : countSmart 4 114 19=94 := by
  rw [countSmart]
  have hf : (List.range (114/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_95_19,c_3_93_21,c_3_91_23,c_3_89_25,c_3_87_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_114_21 : countSmart 4 114 21=54 := by
  rw [countSmart]
  have hf : (List.range (114/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_93_21,c_3_91_23,c_3_89_25,c_3_87_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_114_23 : countSmart 4 114 23=27 := by
  rw [countSmart]
  have hf : (List.range (114/4+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_91_23,c_3_89_25,c_3_87_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_116_11 : countSmart 4 116 11=478 := by
  rw [countSmart]
  have hf : (List.range (116/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_105_11,c_3_103_13,c_3_101_15,c_3_99_17,c_3_97_19,c_3_95_21,c_3_93_23,c_3_91_25,c_3_89_27,c_3_87_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_116_13 : countSmart 4 116 13=351 := by
  rw [countSmart]
  have hf : (List.range (116/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_103_13,c_3_101_15,c_3_99_17,c_3_97_19,c_3_95_21,c_3_93_23,c_3_91_25,c_3_89_27,c_3_87_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_116_15 : countSmart 4 116 15=249 := by
  rw [countSmart]
  have hf : (List.range (116/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_101_15,c_3_99_17,c_3_97_19,c_3_95_21,c_3_93_23,c_3_91_25,c_3_89_27,c_3_87_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_116_17 : countSmart 4 116 17=169 := by
  rw [countSmart]
  have hf : (List.range (116/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_99_17,c_3_97_19,c_3_95_21,c_3_93_23,c_3_91_25,c_3_89_27,c_3_87_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_116_19 : countSmart 4 116 19=108 := by
  rw [countSmart]
  have hf : (List.range (116/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_97_19,c_3_95_21,c_3_93_23,c_3_91_25,c_3_89_27,c_3_87_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_116_21 : countSmart 4 116 21=64 := by
  rw [countSmart]
  have hf : (List.range (116/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_95_21,c_3_93_23,c_3_91_25,c_3_89_27,c_3_87_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_118_11 : countSmart 4 118 11=511 := by
  rw [countSmart]
  have hf : (List.range (118/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_107_11,c_3_105_13,c_3_103_15,c_3_101_17,c_3_99_19,c_3_97_21,c_3_95_23,c_3_93_25,c_3_91_27,c_3_89_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_118_13 : countSmart 4 118 13=378 := by
  rw [countSmart]
  have hf : (List.range (118/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_105_13,c_3_103_15,c_3_101_17,c_3_99_19,c_3_97_21,c_3_95_23,c_3_93_25,c_3_91_27,c_3_89_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_118_15 : countSmart 4 118 15=270 := by
  rw [countSmart]
  have hf : (List.range (118/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_103_15,c_3_101_17,c_3_99_19,c_3_97_21,c_3_95_23,c_3_93_25,c_3_91_27,c_3_89_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_118_17 : countSmart 4 118 17=185 := by
  rw [countSmart]
  have hf : (List.range (118/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_101_17,c_3_99_19,c_3_97_21,c_3_95_23,c_3_93_25,c_3_91_27,c_3_89_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_118_19 : countSmart 4 118 19=120 := by
  rw [countSmart]
  have hf : (List.range (118/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_99_19,c_3_97_21,c_3_95_23,c_3_93_25,c_3_91_27,c_3_89_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_120_9 : countSmart 4 120 9=720 := by
  rw [countSmart]
  have hf : (List.range (120/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_111_9,c_3_109_11,c_3_107_13,c_3_105_15,c_3_103_17,c_3_101_19,c_3_99_21,c_3_97_23,c_3_95_25,c_3_93_27,c_3_91_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_120_11 : countSmart 4 120 11=551 := by
  rw [countSmart]
  have hf : (List.range (120/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_109_11,c_3_107_13,c_3_105_15,c_3_103_17,c_3_101_19,c_3_99_21,c_3_97_23,c_3_95_25,c_3_93_27,c_3_91_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_120_13 : countSmart 4 120 13=411 := by
  rw [countSmart]
  have hf : (List.range (120/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_107_13,c_3_105_15,c_3_103_17,c_3_101_19,c_3_99_21,c_3_97_23,c_3_95_25,c_3_93_27,c_3_91_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_120_15 : countSmart 4 120 15=297 := by
  rw [countSmart]
  have hf : (List.range (120/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_105_15,c_3_103_17,c_3_101_19,c_3_99_21,c_3_97_23,c_3_95_25,c_3_93_27,c_3_91_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_120_17 : countSmart 4 120 17=206 := by
  rw [countSmart]
  have hf : (List.range (120/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_103_17,c_3_101_19,c_3_99_21,c_3_97_23,c_3_95_25,c_3_93_27,c_3_91_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_122_9 : countSmart 4 122 9=764 := by
  rw [countSmart]
  have hf : (List.range (122/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_113_9,c_3_111_11,c_3_109_13,c_3_107_15,c_3_105_17,c_3_103_19,c_3_101_21,c_3_99_23,c_3_97_25,c_3_95_27,c_3_93_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_122_11 : countSmart 4 122 11=588 := by
  rw [countSmart]
  have hf : (List.range (122/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_111_11,c_3_109_13,c_3_107_15,c_3_105_17,c_3_103_19,c_3_101_21,c_3_99_23,c_3_97_25,c_3_95_27,c_3_93_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_122_13 : countSmart 4 122 13=441 := by
  rw [countSmart]
  have hf : (List.range (122/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_109_13,c_3_107_15,c_3_105_17,c_3_103_19,c_3_101_21,c_3_99_23,c_3_97_25,c_3_95_27,c_3_93_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_122_15 : countSmart 4 122 15=321 := by
  rw [countSmart]
  have hf : (List.range (122/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_107_15,c_3_105_17,c_3_103_19,c_3_101_21,c_3_99_23,c_3_97_25,c_3_95_27,c_3_93_29]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_124_7 : countSmart 4 124 7=1033 := by
  rw [countSmart]
  have hf : (List.range (124/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_117_7,c_3_115_9,c_3_113_11,c_3_111_13,c_3_109_15,c_3_107_17,c_3_105_19,c_3_103_21,c_3_101_23,c_3_99_25,c_3_97_27,c_3_95_29,c_3_93_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_124_9 : countSmart 4 124 9=816 := by
  rw [countSmart]
  have hf : (List.range (124/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_115_9,c_3_113_11,c_3_111_13,c_3_109_15,c_3_107_17,c_3_105_19,c_3_103_21,c_3_101_23,c_3_99_25,c_3_97_27,c_3_95_29,c_3_93_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_124_11 : countSmart 4 124 11=632 := by
  rw [countSmart]
  have hf : (List.range (124/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_113_11,c_3_111_13,c_3_109_15,c_3_107_17,c_3_105_19,c_3_103_21,c_3_101_23,c_3_99_25,c_3_97_27,c_3_95_29,c_3_93_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_124_13 : countSmart 4 124 13=478 := by
  rw [countSmart]
  have hf : (List.range (124/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_111_13,c_3_109_15,c_3_107_17,c_3_105_19,c_3_103_21,c_3_101_23,c_3_99_25,c_3_97_27,c_3_95_29,c_3_93_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_126_7 : countSmart 4 126 7=1089 := by
  rw [countSmart]
  have hf : (List.range (126/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_119_7,c_3_117_9,c_3_115_11,c_3_113_13,c_3_111_15,c_3_109_17,c_3_107_19,c_3_105_21,c_3_103_23,c_3_101_25,c_3_99_27,c_3_97_29,c_3_95_31]
  <;> decide
end UpperCert
