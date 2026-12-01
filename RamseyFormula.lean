import Std.Sat.CNF

namespace RamseyFormula

abbrev size : Nat := 25

def edges : Array (Fin size × Fin size) := #[
  (0, 1), (0, 4), (0, 5), (0, 6), (0, 20), (0, 24), (1, 2), (1, 6), (1, 7), (1, 23), (1, 24), (2, 3),
  (2, 7), (2, 8), (2, 22), (2, 23), (3, 4), (3, 8), (3, 9), (3, 21), (3, 22), (4, 5), (4, 9), (4, 20),
  (4, 21), (5, 6), (5, 9), (5, 10), (5, 11), (6, 7), (6, 11), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9),
  (8, 13), (8, 14), (9, 10), (9, 14), (10, 11), (10, 14), (10, 15), (10, 16), (11, 12), (11, 16), (11, 17), (12, 13),
  (12, 17), (12, 18), (13, 14), (13, 18), (13, 19), (14, 15), (14, 19), (15, 16), (15, 19), (15, 20), (15, 21), (16, 17),
  (16, 21), (16, 22), (17, 18), (17, 22), (17, 23), (18, 19), (18, 23), (18, 24), (19, 20), (19, 24), (20, 21), (20, 24),
  (21, 22), (22, 23), (23, 24)]

private def signed (v : Nat) : Int :=
  if v%2=0 then Int.ofNat (v/2) else -(Int.ofNat (v/2))

private def decode (x : Nat) : Int × Int × Int :=
  (signed (x%256), signed ((x/256)%256), signed (x/65536))

def triples : Array (Int × Int × Int) := #[
  decode 134684, decode 1904387, decode 135746, decode 4395779, decode 271140, decode 2433541, decode 273993, decode 4730629,
  decode 407113, decode 4732679, decode 539714, decode 4406537, decode 135750, decode 4657923, decode 539718, decode 4668681,
  decode 540768, decode 6373641, decode 691051, decode 6982155, decode 821609, decode 6850573, decode 822635, decode 6982669,
  decode 274000, decode 5320453, decode 407120, decode 5322503, decode 407636, decode 5585159, decode 685421, decode 7107595,
  decode 691055, decode 7244299, decode 822639, decode 7244813, decode 275067, decode 8008453, decode 407640, decode 5847303,
  decode 408156, decode 6109959, decode 540252, decode 6110985, decode 685424, decode 7435275, decode 691835, decode 8032011,
  decode 136323, decode 8525059, decode 408158, decode 6241031, decode 540254, decode 6242057, decode 540770, decode 6504713,
  decode 821631, decode 8292365, decode 825219, decode 8558093, decode 134686, decode 2035459, decode 136341, decode 9704707,
  decode 271146, decode 2826757, decode 275090, decode 9646853, decode 691858, decode 9670411, decode 825237, decode 9737741,
  decode 197678, decode 3081474, decode 198198, decode 3606274, decode 923686, decode 2562319, decode 924744, decode 4791567,
  decode 1062198, decode 3617809, decode 1196616, decode 4801299, decode 198200, decode 3737346, decode 1062200, decode 3748881,
  decode 1064531, decode 5390097, decode 924748, decode 5053711, decode 1196620, decode 5063443, decode 1197670, decode 6768403,
  decode 1477999, decode 7244823, decode 199285, decode 7604994, decode 1478003, decode 7506967, decode 1479029, decode 7639063,
  decode 925309, decode 8134415, decode 1064540, decode 6110993, decode 1344377, decode 7897621, decode 1348989, decode 8164373,
  decode 197682, decode 3343618, decode 199310, decode 9374466, decode 923688, decode 2693391, decode 925331, decode 9576207,
  decode 1349011, decode 9606165, decode 1479054, decode 9408535, decode 983814, decode 459278, decode 987189, decode 3412238,
  decode 1581612, decode 2958105, decode 1582647, decode 3548953, decode 1719605, decode 3423259, decode 1853495, decode 3557661,
  decode 1582670, decode 5187353, decode 1853518, decode 5196061, decode 1854549, decode 5524765, decode 1998169, decode 5798943,
  decode 987198, decode 4133134, decode 1719614, decode 4144155, decode 1721435, decode 5915931, decode 1998173, decode 6061087,
  decode 1999199, decode 6193183, decode 2130783, decode 6193697, decode 1583223, decode 7743769, decode 1854572, decode 7163165,
  decode 1998193, decode 7371807, decode 2003831, decode 7770655, decode 988813, decode 9180942, decode 1721962, decode 7030555,
  decode 1854058, decode 7031581, decode 1854574, decode 7294237, decode 2131844, decode 8750625, decode 2135693, decode 9213729,
  decode 983818, decode 721422, decode 988817, decode 9443086, decode 1581616, decode 3220249, decode 1583247, decode 9316633,
  decode 2003855, decode 9343519, decode 2135697, decode 9475873, decode 1642256, decode 1117720, decode 1645117, decode 3939096,
  decode 2229512, decode 590883, decode 2239540, decode 3484963, decode 2376509, decode 3949093, decode 2504500, decode 3487271,
  decode 2239546, decode 3878179, decode 2504506, decode 3880487, decode 2510418, decode 5459751, decode 2653021, decode 6060585,
  decode 2784605, decode 6061099, decode 2785631, decode 6193195, decode 1645124, decode 4528920, decode 2376516, decode 4538917,
  decode 2378337, decode 6310693, decode 2785635, decode 6455339, decode 1646727, decode 8790296, decode 2378344, decode 6900517,
  decode 2785662, decode 8355883, decode 2790535, decode 8820011, decode 2240651, decode 9056547, decode 2378346, decode 7031589,
  decode 2378862, decode 7294245, decode 2510958, decode 7295271, decode 2652018, decode 7566889, decode 2658187, decode 9080361,
  decode 1642262, decode 1510936, decode 1646742, decode 9904408, decode 2229516, decode 853027, decode 2240656, decode 9515299,
  decode 2658192, decode 9539113, decode 2790550, decode 9934123, decode 328210, decode 1245956, decode 329788, decode 4000004,
  decode 2300186, decode 1775650, decode 2303043, decode 4334882, decode 2896956, decode 4011309, decode 3033411, decode 4343855,
  decode 329792, decode 4262148, decode 2896960, decode 4273453, decode 2898522, decode 5978925, decode 2303050, decode 4924706,
  decode 3033418, decode 4933679, decode 3035239, decode 6705455, decode 3181419, decode 6982193, decode 2304641, decode 8399650,
  decode 2898526, decode 6241069, decode 3308408, decode 7961139, decode 3314305, decode 8426291, decode 330889, decode 8916228,
  decode 3181445, decode 8686129, decode 3182729, decode 8950065, decode 328212, decode 1377028, decode 330903, decode 9833732,
  decode 2300192, decode 2168866, decode 2304660, decode 9775906, decode 3182743, decode 9867569, decode 3314324, decode 9802547,
  decode 3423302, decode 4668725, decode 3424352, decode 6373685, decode 3557706, decode 4933687, decode 3559527, decode 6705463,
  decode 3691623, decode 6706489, decode 3824224, decode 6380347, decode 461961, decode 8916230, decode 3424356, decode 6635829,
  decode 3824228, decode 6642491, decode 3825278, decode 8347451, decode 461451, decode 9046790, decode 461965, decode 9178374,
  decode 2961547, decode 9056556, decode 3559534, decode 7295287, decode 3691630, decode 7296313, decode 3692146, decode 7558969,
  decode 2958122, decode 2826796, decode 2962066, decode 9646892, decode 3548970, decode 2827831, decode 3692668, decode 8214841,
  decode 3824764, decode 8215867, decode 3825280, decode 8478523, decode 459284, decode 1377030, decode 461975, decode 9833734,
  decode 3412244, decode 1380405, decode 3825282, decode 8609595, decode 3487312, decode 5322548, decode 3487828, decode 5585204,
  decode 3949132, decode 5063485, decode 3950182, decode 6768445, decode 4084564, decode 5591615, decode 4218982, decode 6775105,
  decode 592501, decode 7605000, decode 3487830, decode 5716276, decode 4084566, decode 5722687, decode 4086897, decode 7363903,
  decode 592523, decode 9046792, decode 593037, decode 9178376, decode 1119885, decode 9180944, decode 3950186, decode 7030589,
  decode 4218986, decode 7037249, decode 4220036, decode 8742209, decode 590898, decode 3343624, decode 592526, decode 9374472,
  decode 3484978, decode 3353652, decode 4086906, decode 8084799, decode 1117726, decode 2035472, decode 1119381, decode 9704720,
  decode 3939102, decode 2038333, decode 4086908, decode 8215871, decode 4087424, decode 8478527, decode 4219520, decode 8479553,
  decode 4011320, decode 3748924, decode 4013651, decode 5390140, decode 4343886, decode 5196099, decode 4344917, decode 5524803,
  decode 4479827, decode 5397061, decode 4613717, decode 5531463, decode 4344940, decode 7163203, decode 4613740, decode 7169863,
  decode 4614771, decode 7498567, decode 1777277, decode 8134426, decode 4013660, decode 6111036, decode 4479836, decode 6117957,
  decode 4481657, decode 7889733, decode 1245962, decode 721426, decode 1250961, decode 9443090, decode 4000010, decode 723004,
  decode 4614794, decode 9136967, decode 1775656, decode 2693402, decode 1777299, decode 9576218, decode 4334888, decode 2696259,
  decode 4406590, decode 4144194, decode 4408411, decode 5915970, decode 4732730, decode 3880521, decode 4738642, decode 5459785,
  decode 4874587, decode 5922891, decode 5002578, decode 5461069, decode 1908349, decode 8134428, decode 2435195, decode 8005924,
  decode 2435709, decode 8137508, decode 4738648, decode 5853001, decode 5002584, decode 5854285, decode 5008496, decode 7433549,
  decode 1908353, decode 8396572, decode 1908867, decode 8528156, decode 2435713, decode 8399652, decode 4408418, decode 6505794,
  decode 4874594, decode 6512715, decode 4876415, decode 8284491, decode 2433584, decode 3220260, decode 2435215, decode 9316644,
  decode 4730672, decode 3223113, decode 4876938, decode 9136971, decode 5008500, decode 7695693, decode 5009034, decode 9137997,
  decode 1904406, decode 1510940, decode 1908886, decode 9904412, decode 4395798, decode 1512002, decode 4876424, decode 9005387,
  decode 4876940, decode 9268043, decode 5009036, decode 9269069, decode 3617856, decode 4273462, decode 3619418, decode 5978934,
  decode 4801348, decode 4538952, decode 4803169, decode 6310728, decode 5132890, decode 5985103, decode 5269345, decode 6317649,
  decode 2566785, decode 8399654, decode 3619422, decode 6241078, decode 5132894, decode 6247247, decode 5134456, decode 7952719,
  decode 4803176, decode 6900552, decode 5269352, decode 6907473, decode 5271173, decode 8679249, decode 2562336, decode 2168870,
  decode 2566804, decode 9775910, decode 4791584, decode 2169928, decode 3081484, decode 853038, decode 3092624, decode 9515310,
  decode 3606284, decode 853558, decode 5271180, decode 9269073, decode 5397092, decode 6642515, decode 5398142, decode 8347475,
  decode 5531496, decode 6907477, decode 5533317, decode 8679253, decode 5665413, decode 8680279, decode 5798014, decode 8354137,
  decode 5398146, decode 8609619, decode 5798018, decode 8616281, decode 5799060, decode 9796953, decode 3737356, decode 853560,
  decode 5533324, decode 9269077, decode 5665420, decode 9270103, decode 5665936, decode 9532759, decode 5461102, decode 7296338,
  decode 5461618, decode 7558994, decode 5922922, decode 7037275, decode 5923972, decode 8742235, decode 6058354, decode 7565405,
  decode 6192772, decode 8748895, decode 3868426, decode 722490, decode 3878192, decode 3222586, decode 4131082, decode 723006,
  decode 5461620, decode 7690066, decode 6058356, decode 7696477, decode 6060687, decode 9337693, decode 3868428, decode 853562,
  decode 4131084, decode 854078, decode 4133142, decode 1511486, decode 5923976, decode 9004379, decode 6192776, decode 9011039,
  decode 6193814, decode 9929567, decode 5985110, decode 5722714, decode 5987441, decode 7363930, decode 6317676, decode 7169889,
  decode 6318707, decode 7498593, decode 6453617, decode 7370851, decode 6587507, decode 7505253, decode 4262154, decode 723008,
  decode 6318730, decode 9136993, decode 6587530, decode 9143653, decode 6588561, decode 9472357, decode 5987450, decode 8084826,
  decode 6453626, decode 8091747, decode 6455443, decode 9601379, decode 6380380, decode 6117984, decode 6382201, decode 7889760,
  decode 6706520, decode 5854311, decode 6712432, decode 7433575, decode 6848377, decode 7896681, decode 6976368, decode 7434859,
  decode 4924712, decode 2696266, decode 6712438, decode 7826791, decode 6976374, decode 7828075, decode 6982286, decode 9407339,
  decode 4659998, decode 2038342, decode 4922654, decode 2038858, decode 4924714, decode 2827338, decode 6382208, decode 8479584,
  decode 6848384, decode 8486505, decode 6850197, decode 9733993, decode 5591646, decode 6247252, decode 5593208, decode 7952724,
  decode 6775138, decode 6512742, decode 6776959, decode 8284518, decode 7106680, decode 7958893, decode 7243135, decode 8291439,
  decode 5053726, decode 2038860, decode 5055786, decode 2827340, decode 5318442, decode 2827856, decode 5593212, decode 8214868,
  decode 7106684, decode 8221037, decode 7108242, decode 9664365, decode 5053728, decode 2169932, decode 6776966, decode 8874342,
  decode 7243142, decode 8881263, decode 7244951, decode 9866607, decode 7370882, decode 8616305, decode 7371924, decode 9796977,
  decode 7505286, decode 8881267, decode 7507095, decode 9866611, decode 7639191, decode 9867637, decode 7770772, decode 9802615,
  decode 7434892, decode 9270128, decode 7435408, decode 9532784, decode 7896712, decode 9011065, decode 7897750, decode 9929593,
  decode 8032144, decode 9539195, decode 8164502, decode 9934205, decode 7958900, decode 7696504, decode 7961231, decode 9337720,
  decode 8291466, decode 9143679, decode 8292497, decode 9472383, decode 8426383, decode 9343617, decode 8558225, decode 9475971,
  decode 8354170, decode 8091774, decode 8355987, decode 9601406, decode 8680310, decode 7828101, decode 8686222, decode 9407365,
  decode 8820115, decode 9606279, decode 8950158, decode 9408649, decode 7565436, decode 8221042, decode 7566994, decode 9664370,
  decode 8748928, decode 8486532, decode 8750741, decode 9734020, decode 9080466, decode 9670539, decode 9213845, decode 9737869]

def lit (i : Int) : Nat × Bool := (i.natAbs - 1, decide (0 < i))

def cnf : Std.Sat.CNF Nat :=
  ⟨triples.map fun t => [lit t.1, lit t.2.1, lit t.2.2]⟩

end RamseyFormula
