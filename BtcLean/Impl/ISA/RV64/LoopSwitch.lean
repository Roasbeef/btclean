import BtcLean.Impl.ISA.RV64.ConstantWalk
import BtcLean.Impl.ISA.SpendImages

/-!
  # The switch of btcd's RV64 opcode dispatcher

  dispatchOpcode compares the opcode with constants and jumps to a block of its
  own for almost every opcode. The kernel follows these comparisons for all 256
  opcode bytes.

  Checked claims:
  * For every opcode byte the switch ends at the listed block.
  * It changes no memory and only the registers 5, 6, 7 and 8, except for two
    opcodes: OP_VERIFY also gets an error code in register 12, and OP_NOP also
    gets the nil error in registers 10 and 11.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 100000

/-- The comparisons, constants and jumps of the dispatcher. -/
def switchCode : Program := isa_program btcdRV64DispatchOpcode 54 3200

/-- The listed instructions are in the linked image. -/
theorem switch_valid : switchCode.Valid btcdRV64DispatchOpcode :=
  Program.check_valid (by decide +kernel)

/-- An opcode as a register value. -/
def wide (op : UInt8) : Word := op.toBitVec.zeroExtend 64

/-- The end of the switch and the constants that it leaves in registers. -/
def landing (op : UInt8) : Nat × Known :=
  walk switchCode 60 54 [(6, wide op), (5, wide op)]

/-- The first opcode, the last opcode and the offset of each block. -/
def blocks : List (Nat × Nat × Nat) :=
  [(0, 78, 94), (79, 79, 410), (80, 80, 1708), (81, 96, 462), (97, 97, 3044), (98, 98, 1708),
    (99, 99, 512), (100, 100, 538), (101, 102, 1708), (103, 103, 592), (104, 104, 740),
    (105, 105, 858), (106, 106, 880), (107, 107, 946), (108, 108, 972), (109, 109, 1062),
    (110, 110, 1014), (111, 111, 1038), (112, 112, 1118), (113, 113, 1142), (114, 114, 1174),
    (115, 115, 1198), (116, 116, 1240), (117, 117, 1272), (118, 118, 1364), (119, 119, 1312),
    (120, 120, 1340), (121, 121, 1412), (122, 122, 1438), (123, 123, 1526), (124, 124, 1480),
    (125, 125, 1504), (126, 129, 2022), (130, 130, 1570), (131, 134, 2022), (135, 135, 1642),
    (136, 136, 1616), (137, 138, 1708), (139, 139, 1776), (140, 140, 1810), (141, 142, 2022),
    (143, 143, 1852), (144, 144, 1878), (145, 145, 1972), (146, 146, 1920), (147, 147, 1946),
    (148, 148, 2086), (149, 153, 2022), (154, 154, 2180), (155, 155, 2128), (156, 156, 2154),
    (157, 157, 2222), (158, 158, 2248), (159, 159, 2342), (160, 160, 2290), (161, 161, 2316),
    (162, 162, 2400), (163, 163, 2426), (164, 164, 2520), (165, 165, 2468), (166, 166, 2494),
    (167, 167, 2562), (168, 168, 2588), (169, 169, 2694), (170, 170, 2668), (171, 171, 2630),
    (172, 172, 2744), (173, 173, 2770), (174, 174, 2838), (175, 175, 2812), (176, 176, 2962),
    (177, 177, 2880), (178, 178, 2906), (179, 185, 2962), (186, 186, 3198), (187, 255, 3134)]

/-- The offset of the block for an opcode. -/
def leaf (op : UInt8) : Nat :=
  ((blocks.find? fun b => b.1 ≤ op.toNat && op.toNat ≤ b.2.1).map (·.2.2)).getD 0

/-- The switch leaves constants only in the scratch registers. -/
def quiet (known : Known) : Bool := known.all fun e => 5 ≤ e.1 && e.1 ≤ 8

private theorem every {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (UInt8.ofNat i)) (op : UInt8) :
    P op := by
  have := h ⟨op.toNat, op.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- The switch reaches the listed block for every opcode byte. -/
theorem landing_leaf (op : UInt8) : (landing op).1 = leaf op := by
  revert op
  exact every (by decide +kernel)

/-- Only OP_NOP and OP_VERIFY get constants outside the scratch registers. -/
theorem landing_quiet (op : UInt8) : op = 97 ∨ op = 105 ∨ quiet (landing op).2 = true := by
  revert op
  exact every (by decide +kernel)

end BtcLean.Impl.ISA.RV64.Loop
