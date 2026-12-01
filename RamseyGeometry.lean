import RamseyFormula
import Mathlib.Tactic.FinCases

namespace RamseyGeometry
open RamseyFormula
abbrev V := Fin size
private def masks : Array Nat := #[4755762, 726161, 3164744, 4467460, 1228963, 5278481, 2311300, 705618, 4469289, 3156268, 856258, 5292588, 861443, 2429704, 1214676, 4737201, 2241602, 3227858, 4732168, 4494467, 2247220, 1253956, 821545]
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

private def chunk0 : List Nat := [278057, 2637573, 279595, 2770181, 411685, 2377991, 412199, 2509575, 413227, 2772743, 536353, 2108937, 550949, 2386185, 820519, 2524173]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check0 : chunk0.all goodRow = true := by rfl
private def chunk1 : List Nat := [825641, 2660365, 1063201, 2111505, 1083687, 2525201, 136275, 5379331, 136789, 5510915, 137817, 5774083, 138331, 5905667, 277587, 5389573]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check1 : chunk1.all goodRow = true := by rfl
private def chunk2 : List Nat := [278103, 5652229, 279131, 5915397, 686933, 5536267, 691289, 5803275, 811859, 5399053, 825687, 5675021, 943955, 5400079, 950613, 5537807]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check2 : chunk2.all goodRow = true := by rfl
private def chunk3 : List Nat := [137892, 10820355, 138408, 11083011, 279208, 11092741, 279728, 11617541, 411768, 7948551, 413360, 11620103, 551032, 7956745, 552086, 9923849]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check3 : chunk3.all goodRow = true := by rfl
private def chunk4 : List Nat := [690838, 9931531, 691364, 10849547, 1195561, 2637587, 1197099, 2770195, 1332003, 2249237, 1335337, 2646293, 1463587, 2249751, 1726755, 2250779]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check4 : chunk4.all goodRow = true := by rfl
private def chunk5 : List Nat := [1745965, 2925851, 1858339, 2251293, 1874729, 2660893, 1877547, 2795293, 1878061, 2926877, 198703, 3016962, 200761, 3674370, 1474103, 3571479]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check5 : chunk5.all goodRow = true := by rfl
private def chunk6 : List Nat := [1600303, 3041817, 1608245, 3443481, 1609271, 3575577, 1741621, 3445275, 2009911, 3582495, 2010681, 3714847, 198216, 4785922, 198760, 6883586]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check6 : chunk6.all goodRow = true := by rfl
private def chunk7 : List Nat := [1194568, 4799251, 1197175, 7750931, 1600360, 6908441, 1608309, 7637785, 1741685, 7639579, 1746041, 7906587, 1877623, 7776029, 1878137, 7907613]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check7 : chunk7.all goodRow = true := by rfl
private def chunk8 : List Nat := [198218, 4916994, 199813, 8654082, 200841, 8917250, 1194570, 4930323, 1195651, 8535827, 1196165, 8667411, 1197191, 8799507, 1335427, 8544533]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check8 : chunk8.all goodRow = true := by rfl
private def chunk9 : List Nat := [1335941, 8676117, 1874819, 8559133, 1877639, 8824605, 2006917, 8691231, 2010761, 8957727, 2109034, 7024417, 2110603, 9057569, 2111119, 9320225]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check9 : chunk9.all goodRow = true := by rfl
private def chunk10 : List Nat := [2249850, 8082723, 2250893, 9197859, 2386282, 7039013, 2389131, 9073957, 2922379, 9082413, 2925965, 9217069, 2111146, 11220769, 2111663, 11417889]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check10 : chunk10.all goodRow = true := by rfl
private def chunk11 : List Nat := [2249318, 6771491, 2249856, 8475939, 2524318, 10454311, 2525359, 11438375, 2646374, 6774825, 2660510, 10459433, 2172991, 4073760, 2173509, 4467488]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check11 : chunk11.all goodRow = true := by rfl
private def chunk12 : List Nat := [3016964, 329775, 3032891, 3819055, 3164475, 3819569, 3176005, 4486961, 3296059, 3820083, 3310143, 4096819, 3310657, 4228403, 3311173, 4491059]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check12 : chunk12.all goodRow = true := by rfl
private def chunk13 : List Nat := [3674372, 331833, 3690811, 3821625, 3711297, 4235321, 2171474, 5448480, 2173025, 6301984, 3310177, 6325043, 3310691, 6456627, 3571551, 6192695]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check13 : chunk13.all goodRow = true := by rfl
private def chunk14 : List Nat := [3582567, 6728503, 3711331, 6463545, 3714919, 6729273, 2171482, 5972768, 2173082, 10168608, 2173607, 10890016, 2174121, 11021600, 3176103, 10909489]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check14 : chunk14.all goodRow = true := by rfl
private def chunk15 : List Nat := [3176617, 11041073, 3310234, 10191667, 3311271, 10913587, 3445410, 10720053, 3446441, 11048757, 329836, 7145732, 330378, 9112324, 1251466, 9115922]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check15 : chunk15.all goodRow = true := by rfl
private def chunk16 : List Nat := [1251987, 9575186, 3819116, 7161659, 3819636, 7686459, 4367251, 9609795, 4368535, 9873731, 4487028, 7697989, 4501655, 9875781, 329838, 7276804]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check16 : chunk16.all goodRow = true := by rfl
private def chunk17 : List Nat := [330382, 9374468, 331435, 11144964, 331949, 11276548, 1250942, 8328978, 1251470, 9378066, 1253035, 11149074, 3819118, 7292731, 3821741, 11292987]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check17 : chunk17.all goodRow = true := by rfl
private def chunk18 : List Nat := [3956350, 8347453, 3958443, 11167549, 4234923, 11181889, 4235437, 11313473, 3882067, 5389626, 3882583, 5652282, 3883611, 5915450, 4728098, 2303049]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check18 : chunk18.all goodRow = true := by rfl
private def chunk19 : List Nat := [4749405, 6060361, 4859682, 2303563, 4883031, 5669707, 5006163, 5399117, 5019991, 5675085, 5122850, 2304591, 5152087, 5676111, 5154651, 5940815]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check19 : chunk19.all goodRow = true := by rfl
private def chunk20 : List Nat := [5156957, 6074703, 459286, 1508102, 461435, 7998214, 462465, 8392454, 3871510, 1511994, 3882078, 6241594, 4614779, 8022855, 4615807, 8286023]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check20 : chunk20.all goodRow = true := by rfl
private def chunk21 : List Nat := [5006174, 6251085, 5021313, 8429389, 5287295, 8301649, 5287809, 8433233, 459290, 1770246, 461452, 9243398, 3871514, 1774138, 3883683, 10634042]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check21 : chunk21.all goodRow = true := by rfl
private def chunk22 : List Nat := [4614796, 9268039, 4615314, 9661767, 4748434, 9663817, 4749477, 10778953, 5154723, 10659407, 5157029, 10793295, 2301998, 3088674, 2303081, 6825250]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check22 : chunk22.all goodRow = true := by rfl
private def chunk23 : List Nat := [5536363, 6978389, 5537391, 7241557, 5803371, 6982745, 5804909, 7115353, 6060393, 6846557, 6068077, 7116381, 2302008, 3744034, 2303624, 8988450]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check23 : chunk23.all goodRow = true := by rfl
private def chunk24 : List Nat := [5399200, 10576723, 5400238, 11495251, 5537452, 11370325, 5537966, 11501909, 5669768, 9011799, 5675168, 10590551, 1377032, 590356, 1382507, 6953236]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check24 : chunk24.all goodRow = true := by rfl
private def chunk25 : List Nat := [3998984, 590908, 4012614, 4668220, 6191723, 6978399, 6192751, 7241567, 6425864, 592995, 6442310, 4672611, 6463601, 7381347, 6688520, 593511]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check25 : chunk25.all goodRow = true := by rfl
private def chunk26 : List Nat := [6721899, 6983783, 6728559, 7252583, 6729329, 7384935, 4012616, 4799292, 4015223, 7750972, 5448484, 2433618, 5463161, 7888210, 6301988, 2435169]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check26 : chunk26.all goodRow = true := by rfl
private def chunk27 : List Nat := [6325107, 7504481, 6331511, 7773537, 6442312, 4803683, 6456691, 7504995, 6596215, 7776101, 6596729, 7907685, 1382538, 9115924, 1383059, 9575188]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check27 : chunk27.all goodRow = true := by rfl
private def chunk28 : List Nat := [5462163, 9591122, 5463191, 9854290, 6191754, 9141087, 6192275, 9600351, 6192789, 9731935, 6595475, 9609829, 6596759, 9873765, 6721930, 9146471]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check28 : chunk28.all goodRow = true := by rfl
private def chunk29 : List Nat := [6728597, 9742951, 590910, 4130056, 593049, 9964808, 3088680, 2695214, 3093122, 8598318, 4668222, 4143686, 4672130, 8604486, 4672665, 9981254]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check29 : chunk29.all goodRow = true := by rfl
private def chunk30 : List Nat := [4673181, 10243910, 6825256, 2696297, 6845058, 8614761, 6846109, 10254185, 7375234, 8620145, 7381401, 10002545, 590364, 1901320, 590914, 4392200]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check30 : chunk30.all goodRow = true := by rfl
private def chunk31 : List Nat := [4668226, 4405830, 4673191, 10899270, 6846119, 10909545, 6846633, 11041129, 6953244, 1906795, 6982818, 10718571, 7115426, 10720109, 7116457, 11048813]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check31 : chunk31.all goodRow = true := by rfl
private def chunk32 : List Nat := [2433620, 5579556, 3225215, 8271664, 6908539, 8022888, 6909567, 8286056, 7637883, 8030837, 7639677, 8164213, 7640191, 8295797, 7888212, 5594233]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check32 : chunk32.all goodRow = true := by rfl
private def chunk33 : List Nat := [7906685, 8168569, 3225258, 11220784, 3225775, 11417904, 4785934, 984648, 4803742, 10440008, 4804783, 11424072, 6883598, 985192, 6908560, 9530216]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check33 : chunk33.all goodRow = true := by rfl
private def chunk34 : List Nat := [6909610, 11235176, 6910127, 11432296, 7505054, 10454387, 7506095, 11438451, 7637904, 9538165, 7640234, 11244917, 5579558, 2564692, 5592707, 8542036]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check34 : chunk34.all goodRow = true := by rfl
private def chunk35 : List Nat := [6250627, 8544606, 6251141, 8676190, 8271666, 3356287, 8301705, 8957311, 8429445, 8691329, 8433289, 8957825, 1512004, 4526870, 1514662, 10951958]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check35 : chunk35.all goodRow = true := by rfl
private def chunk36 : List Nat := [5579562, 2826836, 5592732, 10311508, 5593766, 10967892, 5594289, 11558228, 6241604, 4537438, 6250652, 10314078, 6251686, 10970462, 8168102, 10986365]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check36 : chunk36.all goodRow = true := by rfl
private def chunk37 : List Nat := [8168625, 11576701, 3354218, 7024434, 3355787, 9057586, 3356303, 9320242, 4917002, 722506, 4933226, 7030602, 7563626, 7039090, 7566475, 9074034]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check37 : chunk37.all goodRow = true := by rfl
private def chunk38 : List Nat := [8654090, 724101, 8691345, 9478021, 8917258, 725129, 8941930, 7041161, 8957327, 9350281, 8957841, 9481865, 2564696, 5841702, 2567333, 10759462]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check38 : chunk38.all goodRow = true := by rfl
private def chunk39 : List Nat := [3355794, 9647410, 7566482, 9663858, 7567525, 10778994, 8542040, 5854851, 8559267, 10656643, 8824739, 10659463, 8827045, 10793351, 721982, 4130058]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check39 : chunk39.all goodRow = true := by rfl
private def chunk40 : List Nat := [724121, 9964810, 1643070, 4133656, 1643616, 6362392, 1645723, 10099992, 8082774, 5723258, 8085344, 6381178, 9197910, 5724301, 9216667, 10134413]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check40 : chunk40.all goodRow = true := by rfl
private def chunk41 : List Nat := [9463648, 6383249, 9478041, 10002065, 721988, 4523274, 722510, 5179146, 1643076, 4526872, 1645734, 10951960, 7030606, 5195370, 7039094, 7825770]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check41 : chunk41.all goodRow = true := by rfl
private def chunk42 : List Nat := [9074038, 7828619, 9082545, 11573131, 9216678, 10986381, 9217201, 11576717, 3481896, 2695220, 3486338, 8598324, 7677224, 2696308, 7697026, 8614772]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check42 : chunk42.all goodRow = true := by rfl
private def chunk43 : List Nat := [7698077, 10254196, 9591126, 5724307, 9609883, 10134419, 9841960, 2698391, 9854294, 5725335, 9873819, 10135703, 9875869, 10268823, 3486340, 8729396]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check43 : chunk43.all goodRow = true := by rfl
private def chunk44 : List Nat := [3487905, 10500404, 7145740, 854124, 7161676, 5064300, 7172257, 10514796, 7686476, 5064820, 7697028, 8745844, 9112332, 854666, 9146527, 10391946]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check44 : chunk44.all goodRow = true := by rfl
private def chunk45 : List Nat := [9743007, 10398613, 9743521, 10530197, 2695222, 3612968, 5723262, 8344918, 6381182, 8347488, 6383275, 11167584, 8598326, 3617410, 8620205, 11307394]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check45 : chunk45.all goodRow = true := by rfl
private def chunk46 : List Nat := [10002091, 11181977, 10002605, 11313561, 852506, 1770252, 854668, 9243404, 4264730, 1774144, 4276899, 10634048, 6493466, 1774690, 6509400, 5853794]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check46 : chunk46.all goodRow = true := by rfl
private def chunk47 : List Nat := [6512252, 8216418, 6513827, 10642786, 10049368, 5854872, 10066595, 10656664, 10362650, 1777311, 10387836, 8224927, 10391948, 9277599, 4276904, 11092800]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check47 : chunk47.all goodRow = true := by rfl
private def chunk48 : List Nat := [4277424, 11617600, 5064824, 7948620, 5066416, 11620172, 6509404, 6115938, 6513832, 11101538, 8726316, 2958980, 8745848, 7959172, 8750768, 11634564]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check48 : chunk48.all goodRow = true := by rfl
private def chunk49 : List Nat := [10037548, 2959512, 10049372, 6117016, 10066600, 11115416, 10067120, 11640216, 1770256, 1114650, 1777326, 11476762, 8224428, 11370364, 8224942, 11501948]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check49 : chunk49.all goodRow = true := by rfl
private def chunk50 : List Nat := [9243408, 1116812, 9268080, 7432844, 9277100, 11374476, 9277614, 11506060, 9647416, 3749010, 9661808, 7433362, 9671852, 11376018, 1906302, 8328988]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check50 : chunk50.all goodRow = true := by rfl
private def chunk51 : List Nat := [1906830, 9378076, 1908395, 11149084, 5985406, 8344922, 6643326, 8347492, 6645419, 11167588, 10714494, 8354978, 10718606, 9407650, 10720148, 9802402]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check51 : chunk51.all goodRow = true := by rfl
private def chunk52 : List Nat := [11048852, 9803433, 1901328, 1114652, 1908398, 11476764, 4392208, 1115202, 4405840, 5323586, 4407456, 10568002, 6644384, 10576740, 6645422, 11495268]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check52 : chunk52.all goodRow = true := by rfl
private def chunk53 : List Nat := [10191752, 9011866, 10197152, 10590618, 10899280, 5328551, 10913672, 9012903, 3612970, 2826294, 3616886, 7811382, 3617414, 8860470, 7292750, 5195374]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check53 : chunk53.all goodRow = true := by rfl
private def chunk54 : List Nat := [7301238, 7825774, 9794934, 7828628, 9803441, 11573140, 11293006, 5197997, 11307398, 8882349, 984132, 4523278, 984654, 5179150, 2036292, 4526878]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check54 : chunk54.all goodRow = true := by rfl
private def chunk55 : List Nat := [2038950, 10951966, 6765892, 4537446, 6774940, 10314086, 6775974, 10970470, 10436932, 4538526, 10440014, 5196958, 10454406, 8881310, 10459548, 10328222]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check55 : chunk55.all goodRow = true := by rfl
private def chunk56 : List Nat := [11424078, 5197999, 11438470, 8882351, 2038436, 10820382, 2038952, 11083038, 6771548, 6115942, 6775976, 11101542, 8475996, 6116480, 8486052, 10845568]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check56 : chunk56.all goodRow = true := by rfl
private def chunk57 : List Nat := [9538198, 9931664, 9538724, 10849680, 11244950, 9933994, 2957368, 3744044, 2958984, 8988460, 7942456, 3747960, 7948624, 5326968, 7956848, 7432312]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check57 : chunk57.all goodRow = true := by rfl
private def chunk58 : List Nat := [7959176, 9007992, 9909560, 3749014, 9923952, 7433366, 9933996, 11376022, 11620176, 5328560, 11634568, 9012912]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem check58 : chunk58.all goodRow = true := by rfl
private def chunks : List (List Nat) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47, chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54, chunk55, chunk56, chunk57, chunk58]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
private theorem rows_eq : triples.toList = chunks.flatten.map unpack := by rfl

set_option maxRecDepth 6000 in
private theorem shape_check : triples.all (fun t => decide (Shape t)) = true := by
  rw [← Array.all_toList, rows_eq, List.all_map]
  change chunks.flatten.all goodRow = true
  rw [List.all_flatten]
  simp only [chunks, List.all_cons, List.all_nil, Bool.and_true, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47, check48, check49, check50, check51, check52, check53, check54, check55, check56, check57, check58]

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
  rw [RamseyLogic.CNF.eval, cnf, Array.all_map, Array.all_eq_false] at bad
  obtain ⟨j, hj, hjfalse⟩ := bad
  let t := triples[j]
  have h : RamseyLogic.CNF.Clause.eval (assignment D) [lit t.1, lit t.2.1, lit t.2.2] = false :=
    Bool.eq_false_iff.mpr hjfalse
  simp only [RamseyLogic.CNF.Clause.eval_cons, RamseyLogic.CNF.Clause.eval_nil,
    Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  have shape : Shape t := of_decide_eq_true ((Array.all_eq_true.mp shape_check) j hj)
  obtain ⟨ha, hb, hc, hab, hbc, hd, hfar, htwo⟩ := shape
  have d1 := directed_of_conflict D orientation t.1 h.1 ha
  have d2 := directed_of_conflict D orientation t.2.1 h.2.1 hb
  have d3 := directed_of_conflict D orientation t.2.2 h.2.2 hc
  exact ⟨_,_,_,_,d1,hab.symm ▸ d2,hbc.symm ▸ d3,hd,hfar,no_common htwo⟩

end RamseyGeometry
