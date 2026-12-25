import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.X86.Opcode

/-!
  # The jump table of btcd's x86-64 opcode dispatcher

  dispatchOpcode reads the address of the block for an opcode from a table with
  256 entries. The kernel checks all of them against a short list.

  Checked claims:
  * For every opcode byte the table has the address of the listed block.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- An opcode as a register value. -/
def wide (op : UInt8) : Word := op.toBitVec.zeroExtend 64

/-- The first opcode, the last opcode and the offset of each block. -/
def blocks : List (Nat × Nat × Nat) :=
  [(0, 0, 61), (1, 78, 236), (79, 79, 432), (80, 80, 1547), (81, 96, 463), (97, 97, 2699),
    (98, 98, 1547), (99, 99, 495), (100, 100, 524), (101, 102, 1547), (103, 103, 555),
    (104, 104, 728), (105, 105, 866), (106, 106, 891), (107, 107, 954), (108, 108, 983),
    (109, 109, 1012), (110, 110, 1036), (111, 111, 1060), (112, 112, 1084), (113, 113, 1108),
    (114, 114, 1132), (115, 115, 1156), (116, 116, 1185), (117, 117, 1222), (118, 118, 1246),
    (119, 119, 1270), (120, 120, 1300), (121, 121, 1324), (122, 122, 1355), (123, 123, 1387),
    (124, 124, 1411), (125, 125, 1435), (126, 129, 1867), (130, 130, 1454), (131, 134, 1867),
    (135, 135, 1483), (136, 136, 1515), (137, 138, 1547), (139, 139, 1626), (140, 140, 1655),
    (141, 142, 1867), (143, 143, 1684), (144, 144, 1713), (145, 145, 1742), (146, 146, 1771),
    (147, 147, 1803), (148, 148, 1835), (149, 153, 1867), (154, 154, 1946), (155, 155, 1975),
    (156, 156, 2004), (157, 157, 2033), (158, 158, 2062), (159, 159, 2091), (160, 160, 2123),
    (161, 161, 2155), (162, 162, 2187), (163, 163, 2219), (164, 164, 2251), (165, 165, 2283),
    (166, 166, 2315), (167, 167, 2347), (168, 168, 2379), (169, 169, 2411), (170, 170, 2443),
    (171, 171, 2475), (172, 172, 2520), (173, 173, 2549), (174, 174, 2578), (175, 175, 2607),
    (176, 176, 2699), (177, 177, 2636), (178, 178, 2667), (179, 185, 2699), (186, 186, 2818),
    (187, 255, 2847)]

/-- The offset of the block for an opcode. -/
def leaf (op : UInt8) : Nat :=
  ((blocks.find? fun b => b.1 ≤ op.toNat && op.toNat ≤ b.2.1).map (·.2.2)).getD 0

private theorem every {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (UInt8.ofNat i)) (op : UInt8) :
    P op := by
  have := h ⟨op.toNat, op.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- The table has the address of the listed block for every opcode byte. -/
theorem target_leaf (op : UInt8) :
    Opcode.target op.toNat = btcdAMD64DispatchOpcodeBase + word (leaf op) := by
  revert op
  exact every (by decide +kernel)

end BtcLean.Impl.ISA.X86.Loop
