import BtcLean.Impl.ISA.RV64.CoreSecp.FieldMultiply
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldZero
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Group
import BtcLean.Impl.ISA.Secp.Powers
import BtcLean.Impl.ISA.Secp.Program

/-!
  # The square root in Core on RV64

  Checked claims:
  * The linked function `secp256k1_fe_sqrt` raises its argument to the power `(p + 1) / 4` and
    compares the square of the result with the argument.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1 (fieldPrime)

set_option maxRecDepth 100000

/-- The function `secp256k1_fe_sqrt`. -/
def feSqrt : Function where
  entry := 0x6ab5fe
  number := 9
  objects := [{ reg := 11, words := 5, read := true, written := false },
    { reg := 10, words := 5, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 90
  result := some 10
  kept := saved
  code := feSqrtCode
  pools := [⟨0, 0x9b9c20, [.const 0x3ffffbfffff0bc]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [feMulInner.toCallee, feMulInnerSame.toCallee, feSqrInner.toCallee,
    feSqrInnerSame.toCallee, feImplNormalizesToZero.toCallee]
  joins := []

read_function feSqrt 20000


private def sqrtLinks : List Link :=
  [.sqr (five 0) (five 5),
    .mul (five 5) (five 0) (five 10),
    .sqr (five 10) (five 15),
    .mul (five 15) (five 0) (five 20),
    .sqr (five 20) (five 25),
    .sqr (five 25) (five 30),
    .sqr (five 30) (five 35),
    .mul (five 35) (five 20) (five 40),
    .sqr (five 40) (five 45),
    .sqr (five 45) (five 50),
    .sqr (five 50) (five 55),
    .mul (five 55) (five 20) (five 60),
    .sqr (five 60) (five 65),
    .sqr (five 65) (five 70),
    .mul (five 70) (five 10) (five 75),
    .sqr (five 75) (five 80),
    .sqr (five 80) (five 85),
    .sqr (five 85) (five 90),
    .sqr (five 90) (five 95),
    .sqr (five 95) (five 100),
    .sqr (five 100) (five 105),
    .sqr (five 105) (five 110),
    .sqr (five 110) (five 115),
    .sqr (five 115) (five 120),
    .sqr (five 120) (five 125),
    .sqr (five 125) (five 130),
    .mul (five 130) (five 75) (five 135),
    .sqr (five 135) (five 140),
    .sqr (five 140) (five 145),
    .sqr (five 145) (five 150),
    .sqr (five 150) (five 155),
    .sqr (five 155) (five 160),
    .sqr (five 160) (five 165),
    .sqr (five 165) (five 170),
    .sqr (five 170) (five 175),
    .sqr (five 175) (five 180),
    .sqr (five 180) (five 185),
    .sqr (five 185) (five 190),
    .sqr (five 190) (five 195),
    .sqr (five 195) (five 200),
    .sqr (five 200) (five 205),
    .sqr (five 205) (five 210),
    .sqr (five 210) (five 215),
    .sqr (five 215) (five 220),
    .sqr (five 220) (five 225),
    .sqr (five 225) (five 230),
    .sqr (five 230) (five 235),
    .sqr (five 235) (five 240),
    .sqr (five 240) (five 245),
    .mul (five 245) (five 135) (five 250),
    .sqr (five 250) (five 255),
    .sqr (five 255) (five 260),
    .sqr (five 260) (five 265),
    .sqr (five 265) (five 270),
    .sqr (five 270) (five 275),
    .sqr (five 275) (five 280),
    .sqr (five 280) (five 285),
    .sqr (five 285) (five 290),
    .sqr (five 290) (five 295),
    .sqr (five 295) (five 300),
    .sqr (five 300) (five 305),
    .sqr (five 305) (five 310),
    .sqr (five 310) (five 315),
    .sqr (five 315) (five 320),
    .sqr (five 320) (five 325),
    .sqr (five 325) (five 330),
    .sqr (five 330) (five 335),
    .sqr (five 335) (five 340),
    .sqr (five 340) (five 345),
    .sqr (five 345) (five 350),
    .sqr (five 350) (five 355),
    .sqr (five 355) (five 360),
    .sqr (five 360) (five 365),
    .sqr (five 365) (five 370),
    .sqr (five 370) (five 375),
    .sqr (five 375) (five 380),
    .sqr (five 380) (five 385),
    .sqr (five 385) (five 390),
    .sqr (five 390) (five 395),
    .sqr (five 395) (five 400),
    .sqr (five 400) (five 405),
    .sqr (five 405) (five 410),
    .sqr (five 410) (five 415),
    .sqr (five 415) (five 420),
    .sqr (five 420) (five 425),
    .sqr (five 425) (five 430),
    .sqr (five 430) (five 435),
    .sqr (five 435) (five 440),
    .sqr (five 440) (five 445),
    .sqr (five 445) (five 450),
    .sqr (five 450) (five 455),
    .sqr (five 455) (five 460),
    .sqr (five 460) (five 465),
    .sqr (five 465) (five 470),
    .mul (five 470) (five 250) (five 475),
    .sqr (five 475) (five 480),
    .sqr (five 480) (five 485),
    .sqr (five 485) (five 490),
    .sqr (five 490) (five 495),
    .sqr (five 495) (five 500),
    .sqr (five 500) (five 505),
    .sqr (five 505) (five 510),
    .sqr (five 510) (five 515),
    .sqr (five 515) (five 520),
    .sqr (five 520) (five 525),
    .sqr (five 525) (five 530),
    .sqr (five 530) (five 535),
    .sqr (five 535) (five 540),
    .sqr (five 540) (five 545),
    .sqr (five 545) (five 550),
    .sqr (five 550) (five 555),
    .sqr (five 555) (five 560),
    .sqr (five 560) (five 565),
    .sqr (five 565) (five 570),
    .sqr (five 570) (five 575),
    .sqr (five 575) (five 580),
    .sqr (five 580) (five 585),
    .sqr (five 585) (five 590),
    .sqr (five 590) (five 595),
    .sqr (five 595) (five 600),
    .sqr (five 600) (five 605),
    .sqr (five 605) (five 610),
    .sqr (five 610) (five 615),
    .sqr (five 615) (five 620),
    .sqr (five 620) (five 625),
    .sqr (five 625) (five 630),
    .sqr (five 630) (five 635),
    .sqr (five 635) (five 640),
    .sqr (five 640) (five 645),
    .sqr (five 645) (five 650),
    .sqr (five 650) (five 655),
    .sqr (five 655) (five 660),
    .sqr (five 660) (five 665),
    .sqr (five 665) (five 670),
    .sqr (five 670) (five 675),
    .sqr (five 675) (five 680),
    .sqr (five 680) (five 685),
    .sqr (five 685) (five 690),
    .sqr (five 690) (five 695),
    .sqr (five 695) (five 700),
    .sqr (five 700) (five 705),
    .sqr (five 705) (five 710),
    .sqr (five 710) (five 715),
    .sqr (five 715) (five 720),
    .sqr (five 720) (five 725),
    .sqr (five 725) (five 730),
    .sqr (five 730) (five 735),
    .sqr (five 735) (five 740),
    .sqr (five 740) (five 745),
    .sqr (five 745) (five 750),
    .sqr (five 750) (five 755),
    .sqr (five 755) (five 760),
    .sqr (five 760) (five 765),
    .sqr (five 765) (five 770),
    .sqr (five 770) (five 775),
    .sqr (five 775) (five 780),
    .sqr (five 780) (five 785),
    .sqr (five 785) (five 790),
    .sqr (five 790) (five 795),
    .sqr (five 795) (five 800),
    .sqr (five 800) (five 805),
    .sqr (five 805) (five 810),
    .sqr (five 810) (five 815),
    .sqr (five 815) (five 820),
    .sqr (five 820) (five 825),
    .sqr (five 825) (five 830),
    .sqr (five 830) (five 835),
    .sqr (five 835) (five 840),
    .sqr (five 840) (five 845),
    .sqr (five 845) (five 850),
    .sqr (five 850) (five 855),
    .sqr (five 855) (five 860),
    .sqr (five 860) (five 865),
    .sqr (five 865) (five 870),
    .sqr (five 870) (five 875),
    .sqr (five 875) (five 880),
    .sqr (five 880) (five 885),
    .sqr (five 885) (five 890),
    .sqr (five 890) (five 895),
    .sqr (five 895) (five 900),
    .sqr (five 900) (five 905),
    .sqr (five 905) (five 910),
    .sqr (five 910) (five 915),
    .mul (five 915) (five 475) (five 920),
    .sqr (five 920) (five 925),
    .sqr (five 925) (five 930),
    .sqr (five 930) (five 935),
    .sqr (five 935) (five 940),
    .sqr (five 940) (five 945),
    .sqr (five 945) (five 950),
    .sqr (five 950) (five 955),
    .sqr (five 955) (five 960),
    .sqr (five 960) (five 965),
    .sqr (five 965) (five 970),
    .sqr (five 970) (five 975),
    .sqr (five 975) (five 980),
    .sqr (five 980) (five 985),
    .sqr (five 985) (five 990),
    .sqr (five 990) (five 995),
    .sqr (five 995) (five 1000),
    .sqr (five 1000) (five 1005),
    .sqr (five 1005) (five 1010),
    .sqr (five 1010) (five 1015),
    .sqr (five 1015) (five 1020),
    .sqr (five 1020) (five 1025),
    .sqr (five 1025) (five 1030),
    .sqr (five 1030) (five 1035),
    .sqr (five 1035) (five 1040),
    .sqr (five 1040) (five 1045),
    .sqr (five 1045) (five 1050),
    .sqr (five 1050) (five 1055),
    .sqr (five 1055) (five 1060),
    .sqr (five 1060) (five 1065),
    .sqr (five 1065) (five 1070),
    .sqr (five 1070) (five 1075),
    .sqr (five 1075) (five 1080),
    .sqr (five 1080) (five 1085),
    .sqr (five 1085) (five 1090),
    .sqr (five 1090) (five 1095),
    .sqr (five 1095) (five 1100),
    .sqr (five 1100) (five 1105),
    .sqr (five 1105) (five 1110),
    .sqr (five 1110) (five 1115),
    .sqr (five 1115) (five 1120),
    .sqr (five 1120) (five 1125),
    .sqr (five 1125) (five 1130),
    .sqr (five 1130) (five 1135),
    .sqr (five 1135) (five 1140),
    .mul (five 1140) (five 250) (five 1145),
    .sqr (five 1145) (five 1150),
    .sqr (five 1150) (five 1155),
    .sqr (five 1155) (five 1160),
    .mul (five 1160) (five 20) (five 1165),
    .sqr (five 1165) (five 1170),
    .sqr (five 1170) (five 1175),
    .sqr (five 1175) (five 1180),
    .sqr (five 1180) (five 1185),
    .sqr (five 1185) (five 1190),
    .sqr (five 1190) (five 1195),
    .sqr (five 1195) (five 1200),
    .sqr (five 1200) (five 1205),
    .sqr (five 1205) (five 1210),
    .sqr (five 1210) (five 1215),
    .sqr (five 1215) (five 1220),
    .sqr (five 1220) (five 1225),
    .sqr (five 1225) (five 1230),
    .sqr (five 1230) (five 1235),
    .sqr (five 1235) (five 1240),
    .sqr (five 1240) (five 1245),
    .sqr (five 1245) (five 1250),
    .sqr (five 1250) (five 1255),
    .sqr (five 1255) (five 1260),
    .sqr (five 1260) (five 1265),
    .sqr (five 1265) (five 1270),
    .sqr (five 1270) (five 1275),
    .sqr (five 1275) (five 1280),
    .mul (five 1280) (five 135) (five 1285),
    .sqr (five 1285) (five 1290),
    .sqr (five 1290) (five 1295),
    .sqr (five 1295) (five 1300),
    .sqr (five 1300) (five 1305),
    .sqr (five 1305) (five 1310),
    .sqr (five 1310) (five 1315),
    .mul (five 1315) (five 10) (five 1320),
    .sqr (five 1320) (five 1325),
    .sqr (five 1325) (five 1330),
    .sqr (five 1330) (five 1335),
    .line (nodes [1345, 1348, 1346, 1347, 1349]) [(1, five 0), (-1, five 1335)],
    .zero 5 (nodes [1345, 1348, 1346, 1347, 1349]) (.node 1350)]

private theorem sqrtOuts : feSqrt.extract.outs = nodes [1330, 1331, 1332, 1333, 1334, 1350] := by
  decide +kernel

private theorem sqrtSteps : Extract.programmed feSqrt.extract (magnitude 8) 1350 sqrtLinks
    [(five 1330, magnitude 1)] [] = true := by decide +kernel

private theorem sqrtPowers :
    (five 1330, (fieldPrime + 1) / 4) ∈ powers [(five 0, 1)] sqrtLinks ∧
      (five 1335, (fieldPrime + 1) / 4 + (fieldPrime + 1) / 4) ∈
        powers [(five 0, 1)] sqrtLinks := by decide +kernel

/-- The function takes a square root. -/
theorem feSqrt_takesRoot {F : Calls} (calls : FieldCalls F) :
    TakesRoot (feSqrt.extract.eval F) := by
  intro a fit
  obtain ⟨w, trace, steps, bound, -⟩ := Extract.program sqrtSteps calls fit (by simp)
  have size : a.length = 5 := fit.length_eq
  have result := trace.result
  rw [Extract.result, sqrtOuts] at result
  have root : row (feSqrt.extract.eval F) 5 a = (five 1330).map (·.of w) :=
    congrArg (List.take 5) result
  have flag : feSqrt.extract.eval F a 5 = w 1350 := congrArg (·.getD 5 0) result
  have bound := bound _ (.head _)
  have base : (element a : Fp) = field w (five 0) := by
    have := coordinate_argument trace (k := 0) (by omega)
    rwa [coordinate, List.drop_zero, List.take_of_length_le (by omega)] at this
  have powersHold := powers_hold (b := field w (five 0)) sqrtLinks [(five 0, 1)]
    (List.forall_mem_singleton.mpr (pow_one _).symm) steps
  have first : field w (five 1330) = field w (five 0) ^ ((fieldPrime + 1) / 4) :=
    powersHold _ sqrtPowers.1
  have second : field w (five 1335) =
      (field w (five 0) ^ ((fieldPrime + 1) / 4)) ^ 2 := by
    rw [sq, ← pow_add]
    exact powersHold _ sqrtPowers.2
  rw [root, flag]
  refine ⟨bound, ?_, ?_⟩
  · rw [base]
    exact first
  · have line : field w (nodes [1345, 1348, 1346, 1347, 1349]) =
        field w (five 0) - field w (five 1335) := by
      have := steps (.line (nodes [1345, 1348, 1346, 1347, 1349])
        [(1, five 0), (-1, five 1335)]) (List.dropLast_subset _ (List.mem_of_getLast? rfl))
      rw [this]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg,
        Int.cast_one]
      ring
    have zero : w 1350 = if field w (nodes [1345, 1348, 1346, 1347, 1349]) = 0 then 1 else 0 :=
      steps (.zero 5 (nodes [1345, 1348, 1346, 1347, 1349]) (.node 1350)) (List.mem_of_getLast? rfl)
    rw [zero, line, second, base]
    simp only [sub_eq_zero]
    exact if_congr eq_comm rfl rfl

end BtcLean.Impl.ISA.RV64.CoreSecp
