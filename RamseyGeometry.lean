import RamseyFormula
import Mathlib.Tactic.FinCases

namespace RamseyGeometry
open RamseyFormula
abbrev V := Fin size
private def masks : Array Nat := #[17825906, 25166021, 12583306, 6292244, 3146281, 3665, 6307, 12614, 25228, 17720, 117280, 201824, 403648, 807296, 567040, 3752960, 6458368, 12916736, 25833472, 18145280, 19431441, 5341208, 10682380, 21364742, 10223619]
def edgeB (u v : V) : Bool := (masks[u.val]!).testBit v.val
theorem edgeB_symm : ∀ u v, edgeB u v = edgeB v u := by decide
theorem edgeB_irrefl : ∀ u, edgeB u u = false := by decide

private def endpoints (i : Int) : V × V := edges[(lit i).1]!
private def falseArc (i : Int) : V × V :=
  let e := endpoints i
  if (lit i).2 then (e.2,e.1) else e

private def Shape (t : Int × Int × Int) : Prop :=
  let p := falseArc t.1
  let q := falseArc t.2.1
  let r := falseArc t.2.2
  edgeB p.1 p.2 = true ∧ edgeB q.1 q.2 = true ∧ edgeB r.1 r.2 = true ∧
  p.2 = q.1 ∧ q.2 = r.1 ∧ p.1 ≠ r.2 ∧ edgeB p.1 r.2 = false ∧
  (masks[p.1.val]! &&& masks[r.2.val]!) = 0
private instance (t : Int × Int × Int) : Decidable (Shape t) := by unfold Shape; infer_instance

private def signedByte (x : Nat) : Int :=
  if x%2=0 then Int.ofNat (x/2) else -(Int.ofNat (x/2))
private def unpack (x : Nat) : Int × Int × Int :=
  (signedByte (x%256), signedByte ((x/256)%256), signedByte (x/65536))
private def goodRow (x : Nat) : Bool := decide (Shape (unpack x))

private def chunk0 : List Nat := [134684, 1904387, 135746, 4395779, 271140, 2433541, 273993, 4730629, 407113, 4732679, 539714, 4406537, 135750, 4657923, 539718, 4668681, 540768, 6373641, 691051, 6982155]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check0 : chunk0.all goodRow = true := by decide +kernel
private def chunk1 : List Nat := [821609, 6850573, 822635, 6982669, 274000, 5320453, 407120, 5322503, 407636, 5585159, 685421, 7107595, 691055, 7244299, 822639, 7244813, 275067, 8008453, 407640, 5847303]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check1 : chunk1.all goodRow = true := by decide +kernel
private def chunk2 : List Nat := [408156, 6109959, 540252, 6110985, 685424, 7435275, 691835, 8032011, 136323, 8525059, 408158, 6241031, 540254, 6242057, 540770, 6504713, 821631, 8292365, 825219, 8558093]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check2 : chunk2.all goodRow = true := by decide +kernel
private def chunk3 : List Nat := [134686, 2035459, 136341, 9704707, 271146, 2826757, 275090, 9646853, 691858, 9670411, 825237, 9737741, 197678, 3081474, 198198, 3606274, 923686, 2562319, 924744, 4791567]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check3 : chunk3.all goodRow = true := by decide +kernel
private def chunk4 : List Nat := [1062198, 3617809, 1196616, 4801299, 198200, 3737346, 1062200, 3748881, 1064531, 5390097, 924748, 5053711, 1196620, 5063443, 1197670, 6768403, 1477999, 7244823, 199285, 7604994]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check4 : chunk4.all goodRow = true := by decide +kernel
private def chunk5 : List Nat := [1478003, 7506967, 1479029, 7639063, 925309, 8134415, 1064540, 6110993, 1344377, 7897621, 1348989, 8164373, 197682, 3343618, 199310, 9374466, 923688, 2693391, 925331, 9576207]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check5 : chunk5.all goodRow = true := by decide +kernel
private def chunk6 : List Nat := [1349011, 9606165, 1479054, 9408535, 983814, 459278, 987189, 3412238, 1581612, 2958105, 1582647, 3548953, 1719605, 3423259, 1853495, 3557661, 1582670, 5187353, 1853518, 5196061]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check6 : chunk6.all goodRow = true := by decide +kernel
private def chunk7 : List Nat := [1854549, 5524765, 1998169, 5798943, 987198, 4133134, 1719614, 4144155, 1721435, 5915931, 1998173, 6061087, 1999199, 6193183, 2130783, 6193697, 1583223, 7743769, 1854572, 7163165]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check7 : chunk7.all goodRow = true := by decide +kernel
private def chunk8 : List Nat := [1998193, 7371807, 2003831, 7770655, 988813, 9180942, 1721962, 7030555, 1854058, 7031581, 1854574, 7294237, 2131844, 8750625, 2135693, 9213729, 983818, 721422, 988817, 9443086]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check8 : chunk8.all goodRow = true := by decide +kernel
private def chunk9 : List Nat := [1581616, 3220249, 1583247, 9316633, 2003855, 9343519, 2135697, 9475873, 1642256, 1117720, 1645117, 3939096, 2229512, 590883, 2239540, 3484963, 2376509, 3949093, 2504500, 3487271]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check9 : chunk9.all goodRow = true := by decide +kernel
private def chunk10 : List Nat := [2239546, 3878179, 2504506, 3880487, 2510418, 5459751, 2653021, 6060585, 2784605, 6061099, 2785631, 6193195, 1645124, 4528920, 2376516, 4538917, 2378337, 6310693, 2785635, 6455339]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check10 : chunk10.all goodRow = true := by decide +kernel
private def chunk11 : List Nat := [1646727, 8790296, 2378344, 6900517, 2785662, 8355883, 2790535, 8820011, 2240651, 9056547, 2378346, 7031589, 2378862, 7294245, 2510958, 7295271, 2652018, 7566889, 2658187, 9080361]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check11 : chunk11.all goodRow = true := by decide +kernel
private def chunk12 : List Nat := [1642262, 1510936, 1646742, 9904408, 2229516, 853027, 2240656, 9515299, 2658192, 9539113, 2790550, 9934123, 328210, 1245956, 329788, 4000004, 2300186, 1775650, 2303043, 4334882]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check12 : chunk12.all goodRow = true := by decide +kernel
private def chunk13 : List Nat := [2896956, 4011309, 3033411, 4343855, 329792, 4262148, 2896960, 4273453, 2898522, 5978925, 2303050, 4924706, 3033418, 4933679, 3035239, 6705455, 3181419, 6982193, 2304641, 8399650]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check13 : chunk13.all goodRow = true := by decide +kernel
private def chunk14 : List Nat := [2898526, 6241069, 3308408, 7961139, 3314305, 8426291, 330889, 8916228, 3181445, 8686129, 3182729, 8950065, 328212, 1377028, 330903, 9833732, 2300192, 2168866, 2304660, 9775906]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check14 : chunk14.all goodRow = true := by decide +kernel
private def chunk15 : List Nat := [3182743, 9867569, 3314324, 9802547, 3423302, 4668725, 3424352, 6373685, 3557706, 4933687, 3559527, 6705463, 3691623, 6706489, 3824224, 6380347, 461961, 8916230, 3424356, 6635829]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check15 : chunk15.all goodRow = true := by decide +kernel
private def chunk16 : List Nat := [3824228, 6642491, 3825278, 8347451, 461451, 9046790, 461965, 9178374, 2961547, 9056556, 3559534, 7295287, 3691630, 7296313, 3692146, 7558969, 2958122, 2826796, 2962066, 9646892]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check16 : chunk16.all goodRow = true := by decide +kernel
private def chunk17 : List Nat := [3548970, 2827831, 3692668, 8214841, 3824764, 8215867, 3825280, 8478523, 459284, 1377030, 461975, 9833734, 3412244, 1380405, 3825282, 8609595, 3487312, 5322548, 3487828, 5585204]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check17 : chunk17.all goodRow = true := by decide +kernel
private def chunk18 : List Nat := [3949132, 5063485, 3950182, 6768445, 4084564, 5591615, 4218982, 6775105, 592501, 7605000, 3487830, 5716276, 4084566, 5722687, 4086897, 7363903, 592523, 9046792, 593037, 9178376]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check18 : chunk18.all goodRow = true := by decide +kernel
private def chunk19 : List Nat := [1119885, 9180944, 3950186, 7030589, 4218986, 7037249, 4220036, 8742209, 590898, 3343624, 592526, 9374472, 3484978, 3353652, 4086906, 8084799, 1117726, 2035472, 1119381, 9704720]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check19 : chunk19.all goodRow = true := by decide +kernel
private def chunk20 : List Nat := [3939102, 2038333, 4086908, 8215871, 4087424, 8478527, 4219520, 8479553, 4011320, 3748924, 4013651, 5390140, 4343886, 5196099, 4344917, 5524803, 4479827, 5397061, 4613717, 5531463]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check20 : chunk20.all goodRow = true := by decide +kernel
private def chunk21 : List Nat := [4344940, 7163203, 4613740, 7169863, 4614771, 7498567, 1777277, 8134426, 4013660, 6111036, 4479836, 6117957, 4481657, 7889733, 1245962, 721426, 1250961, 9443090, 4000010, 723004]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check21 : chunk21.all goodRow = true := by decide +kernel
private def chunk22 : List Nat := [4614794, 9136967, 1775656, 2693402, 1777299, 9576218, 4334888, 2696259, 4406590, 4144194, 4408411, 5915970, 4732730, 3880521, 4738642, 5459785, 4874587, 5922891, 5002578, 5461069]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check22 : chunk22.all goodRow = true := by decide +kernel
private def chunk23 : List Nat := [1908349, 8134428, 2435195, 8005924, 2435709, 8137508, 4738648, 5853001, 5002584, 5854285, 5008496, 7433549, 1908353, 8396572, 1908867, 8528156, 2435713, 8399652, 4408418, 6505794]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check23 : chunk23.all goodRow = true := by decide +kernel
private def chunk24 : List Nat := [4874594, 6512715, 4876415, 8284491, 2433584, 3220260, 2435215, 9316644, 4730672, 3223113, 4876938, 9136971, 5008500, 7695693, 5009034, 9137997, 1904406, 1510940, 1908886, 9904412]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check24 : chunk24.all goodRow = true := by decide +kernel
private def chunk25 : List Nat := [4395798, 1512002, 4876424, 9005387, 4876940, 9268043, 5009036, 9269069, 3617856, 4273462, 3619418, 5978934, 4801348, 4538952, 4803169, 6310728, 5132890, 5985103, 5269345, 6317649]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check25 : chunk25.all goodRow = true := by decide +kernel
private def chunk26 : List Nat := [2566785, 8399654, 3619422, 6241078, 5132894, 6247247, 5134456, 7952719, 4803176, 6900552, 5269352, 6907473, 5271173, 8679249, 2562336, 2168870, 2566804, 9775910, 4791584, 2169928]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check26 : chunk26.all goodRow = true := by decide +kernel
private def chunk27 : List Nat := [3081484, 853038, 3092624, 9515310, 3606284, 853558, 5271180, 9269073, 5397092, 6642515, 5398142, 8347475, 5531496, 6907477, 5533317, 8679253, 5665413, 8680279, 5798014, 8354137]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check27 : chunk27.all goodRow = true := by decide +kernel
private def chunk28 : List Nat := [5398146, 8609619, 5798018, 8616281, 5799060, 9796953, 3737356, 853560, 5533324, 9269077, 5665420, 9270103, 5665936, 9532759, 5461102, 7296338, 5461618, 7558994, 5922922, 7037275]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check28 : chunk28.all goodRow = true := by decide +kernel
private def chunk29 : List Nat := [5923972, 8742235, 6058354, 7565405, 6192772, 8748895, 3868426, 722490, 3878192, 3222586, 4131082, 723006, 5461620, 7690066, 6058356, 7696477, 6060687, 9337693, 3868428, 853562]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check29 : chunk29.all goodRow = true := by decide +kernel
private def chunk30 : List Nat := [4131084, 854078, 4133142, 1511486, 5923976, 9004379, 6192776, 9011039, 6193814, 9929567, 5985110, 5722714, 5987441, 7363930, 6317676, 7169889, 6318707, 7498593, 6453617, 7370851]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check30 : chunk30.all goodRow = true := by decide +kernel
private def chunk31 : List Nat := [6587507, 7505253, 4262154, 723008, 6318730, 9136993, 6587530, 9143653, 6588561, 9472357, 5987450, 8084826, 6453626, 8091747, 6455443, 9601379, 6380380, 6117984, 6382201, 7889760]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check31 : chunk31.all goodRow = true := by decide +kernel
private def chunk32 : List Nat := [6706520, 5854311, 6712432, 7433575, 6848377, 7896681, 6976368, 7434859, 4924712, 2696266, 6712438, 7826791, 6976374, 7828075, 6982286, 9407339, 4659998, 2038342, 4922654, 2038858]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check32 : chunk32.all goodRow = true := by decide +kernel
private def chunk33 : List Nat := [4924714, 2827338, 6382208, 8479584, 6848384, 8486505, 6850197, 9733993, 5591646, 6247252, 5593208, 7952724, 6775138, 6512742, 6776959, 8284518, 7106680, 7958893, 7243135, 8291439]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check33 : chunk33.all goodRow = true := by decide +kernel
private def chunk34 : List Nat := [5053726, 2038860, 5055786, 2827340, 5318442, 2827856, 5593212, 8214868, 7106684, 8221037, 7108242, 9664365, 5053728, 2169932, 6776966, 8874342, 7243142, 8881263, 7244951, 9866607]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check34 : chunk34.all goodRow = true := by decide +kernel
private def chunk35 : List Nat := [7370882, 8616305, 7371924, 9796977, 7505286, 8881267, 7507095, 9866611, 7639191, 9867637, 7770772, 9802615, 7434892, 9270128, 7435408, 9532784, 7896712, 9011065, 7897750, 9929593]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check35 : chunk35.all goodRow = true := by decide +kernel
private def chunk36 : List Nat := [8032144, 9539195, 8164502, 9934205, 7958900, 7696504, 7961231, 9337720, 8291466, 9143679, 8292497, 9472383, 8426383, 9343617, 8558225, 9475971, 8354170, 8091774, 8355987, 9601406]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check36 : chunk36.all goodRow = true := by decide +kernel
private def chunk37 : List Nat := [8680310, 7828101, 8686222, 9407365, 8820115, 9606279, 8950158, 9408649, 7565436, 8221042, 7566994, 9664370, 8748928, 8486532, 8750741, 9734020, 9080466, 9670539, 9213845, 9737869]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check37 : chunk37.all goodRow = true := by decide +kernel
private def chunks : List (List Nat) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows_eq : triples.toList = chunks.flatten.map unpack := by rfl

private theorem shape_check : triples.all (fun t => decide (Shape t)) = true := by
  rw [← Array.all_toList, rows_eq, List.all_map]
  change chunks.flatten.all goodRow = true
  rw [List.all_flatten]
  simp only [chunks, List.all_cons, List.all_nil, Bool.and_true, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37]

private theorem no_common {u v : V} (h : (masks[u.val]! &&& masks[v.val]!) = 0) :
    ∀ w, ¬ (edgeB u w = true ∧ edgeB w v = true) := by
  rintro w ⟨h₁, h₂⟩
  have h₃ : (masks[u.val]! &&& masks[v.val]!).testBit w.val = (0 : Nat).testBit w.val :=
    congrArg (fun x : Nat => x.testBit w.val) h
  rw [Nat.testBit_and, Nat.zero_testBit] at h₃
  change (edgeB u w && edgeB v w) = false at h₃
  rw [h₁, edgeB_symm v w, h₂] at h₃
  contradiction

private noncomputable def assignment (D : V → V → Prop) (j : Nat) : Bool :=
  open Classical in decide (D edges[j]!.1 edges[j]!.2)

private theorem directed_of_conflict (D : V → V → Prop)
    (orientation : ∀ u v, edgeB u v = true → D u v ∨ D v u)
    (i : Int) (h : assignment D (lit i).1 ≠ (lit i).2)
    (adj : edgeB (falseArc i).1 (falseArc i).2 = true) :
    D (falseArc i).1 (falseArc i).2 := by
  classical
  cases sig : (lit i).2 with
  | false =>
    simp [falseArc,sig] at adj ⊢
    by_contra hn
    apply h
    rw [sig]
    exact decide_eq_false hn
  | true =>
    simp [falseArc,sig] at adj ⊢
    rcases orientation _ _ adj with hd | hd
    · exact hd
    · exfalso
      apply h
      rw [sig]
      exact decide_eq_true hd

theorem directed_geodesic (unsat : cnf.Unsat) (D : V → V → Prop)
    (orientation : ∀ u v, edgeB u v = true → D u v ∨ D v u) :
    ∃ a b c d, D a b ∧ D b c ∧ D c d ∧ a ≠ d ∧ edgeB a d = false ∧
      ∀ w, ¬ (edgeB a w = true ∧ edgeB w d = true) := by
  classical
  have bad := unsat (assignment D)
  rw [Std.Sat.CNF.eval, cnf, Array.all_map, Array.all_eq_false] at bad
  obtain ⟨j, hj, hjfalse⟩ := bad
  let t := triples[j]
  have h : Std.Sat.CNF.Clause.eval (assignment D) [lit t.1, lit t.2.1, lit t.2.2] = false :=
    Bool.eq_false_iff.mpr hjfalse
  simp only [Std.Sat.CNF.Clause.eval_cons, Std.Sat.CNF.Clause.eval_nil,
    Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  have shape : Shape t := of_decide_eq_true ((Array.all_eq_true.mp shape_check) j hj)
  obtain ⟨ha, hb, hc, hab, hbc, hd, hfar, htwo⟩ := shape
  have d1 := directed_of_conflict D orientation t.1 h.1 ha
  have d2 := directed_of_conflict D orientation t.2.1 h.2.1 hb
  have d3 := directed_of_conflict D orientation t.2.2 h.2.2 hc
  exact ⟨_,_,_,_,d1,hab.symm ▸ d2,hbc.symm ▸ d3,hd,hfar,no_common htwo⟩

end RamseyGeometry
