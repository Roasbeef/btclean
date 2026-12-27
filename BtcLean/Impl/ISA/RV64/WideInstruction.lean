import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The RV64 instructions that only block validation and cryptography use

  The Script proofs run on a machine whose decoder accepts just the forms of
  the Script code. The functions around it divide, shift words by a register,
  count references atomically, take locks and spill floating-point registers.
  These forms live in a second instruction type. The first one and the proofs about it
  stay as they are.

  A floating-point register is a slot of 64 bits behind the 32 integer
  registers. Moves between memory and these slots are modeled. So are the
  conversion of an integer to a double, the division of two doubles and the move of
  a double to an integer register. Core and btcd use them for their log lines.

  Checked claims:
  * The encodings of the linked binaries decode to the listed operations.
  * Neighboring encodings stay outside the decoder.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The operations beyond the ones of `Btcd.RiscV.Instruction`. -/
inductive Extra where
  | mulh (rd rs rt : Nat)
  | slti (rd rs : Nat) (imm : Word)
  | sllw (rd rs rt : Nat)
  | srlw (rd rs rt : Nat)
  | sraw (rd rs rt : Nat)
  | div (rd rs rt : Nat)
  | divu (rd rs rt : Nat)
  | rem (rd rs rt : Nat)
  | remu (rd rs rt : Nat)
  | divw (rd rs rt : Nat)
  | divuw (rd rs rt : Nat)
  | remw (rd rs rt : Nat)
  | remuw (rd rs rt : Nat)
  | amoaddw (rd rs rt : Nat)
  | lrw (rd rs : Nat)
  | scw (rd rs rt : Nat)
  | fld (rd rs : Nat) (imm : Word)
  | fsd (rs rt : Nat) (imm : Word)
  | flw (rd rs : Nat) (imm : Word)
  | fsw (rs rt : Nat) (imm : Word)
  | fdivd (rd rs rt : Nat)
  | fcvtdl (rd rs : Nat)
  | fmvxd (rd rs : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

private def bits (w lo n : Nat) : Nat := (w / 2^lo) % 2^n

private def sx (n v : Nat) : Word := (BitVec.ofNat n v).signExtend 64

/-- Decode the added 32-bit encodings. AMOADD.W has both ordering bits set, LR.W
only the acquire bit and SC.W only the release bit, as the Go compiler emits
them. The division of doubles takes its rounding mode from the control register,
which has the default mode, or names this mode itself. -/
def decode32 (w : Nat) : Option Extra :=
  let rd := bits w 7 5
  let a := bits w 15 5
  let b := bits w 20 5
  let imm := sx 12 (bits w 20 12)
  match bits w 0 7, bits w 12 3, bits w 25 7 with
  | 0x33, 1, 1 => some (.mulh rd a b)
  | 0x33, 4, 1 => some (.div rd a b)
  | 0x33, 5, 1 => some (.divu rd a b)
  | 0x33, 6, 1 => some (.rem rd a b)
  | 0x33, 7, 1 => some (.remu rd a b)
  | 0x3b, 1, 0 => some (.sllw rd a b)
  | 0x3b, 5, 0 => some (.srlw rd a b)
  | 0x3b, 5, 32 => some (.sraw rd a b)
  | 0x3b, 4, 1 => some (.divw rd a b)
  | 0x3b, 5, 1 => some (.divuw rd a b)
  | 0x3b, 6, 1 => some (.remw rd a b)
  | 0x3b, 7, 1 => some (.remuw rd a b)
  | 0x2f, 2, 3 => some (.amoaddw rd a b)
  | 0x2f, 2, 10 => if b = 0 then some (.lrw rd a) else none
  | 0x2f, 2, 13 => some (.scw rd a b)
  | 0x13, 2, _ => some (.slti rd a imm)
  | 0x07, 3, _ => some (.fld rd a imm)
  | 0x27, 3, _ => some (.fsd a b (sx 12 (bits w 25 7 * 32 + bits w 7 5)))
  | 0x07, 2, _ => some (.flw rd a imm)
  | 0x27, 2, _ => some (.fsw a b (sx 12 (bits w 25 7 * 32 + bits w 7 5)))
  | 0x53, 7, 13 => some (.fdivd rd a b)
  | 0x53, 0, 13 => some (.fdivd rd a b)
  | 0x53, 0, 105 => if b = 2 then some (.fcvtdl rd a) else none
  | 0x53, 0, 113 => if b = 0 then some (.fmvxd rd a) else none
  | _, _, _ => none

/-- Decode the compressed loads and stores of a floating-point double. -/
def decode16 (w : Nat) : Option Extra :=
  match bits w 0 2, bits w 13 3 with
  | 0, 1 => some (.fld (8 + bits w 2 3) (8 + bits w 7 3)
      (BitVec.ofNat 64 (bits w 5 2 * 64 + bits w 10 3 * 8)))
  | 0, 5 => some (.fsd (8 + bits w 7 3) (8 + bits w 2 3)
      (BitVec.ofNat 64 (bits w 5 2 * 64 + bits w 10 3 * 8)))
  | 2, 1 => some (.fld (bits w 7 5) 2
      (BitVec.ofNat 64 (bits w 2 3 * 64 + bits w 12 1 * 32 + bits w 5 2 * 8)))
  | 2, 5 => some (.fsd 2 (bits w 2 5)
      (BitVec.ofNat 64 (bits w 7 3 * 64 + bits w 10 3 * 8)))
  | _, _ => none

/-- One word of each arithmetic form, taken from the linked binaries. -/
theorem decode32_arithmetic :
    decode32 0x02533133 = none ∧ decode32 0x02533113 = none ∧
    decode32 0x02531333 = some (.mulh 6 6 5) ∧
    decode32 0x00033313 = none ∧ decode32 0x00032313 = some (.slti 6 6 0) ∧
    decode32 0x0105153b = some (.sllw 10 10 16) ∧
    decode32 0x00b8583b = some (.srlw 16 16 11) ∧
    decode32 0x41075fbb = some (.sraw 31 14 16) ∧
    decode32 0x02e34333 = some (.div 6 6 14) ∧
    decode32 0x0299d933 = some (.divu 18 19 9) := by decide

/-- One word of each remainder and word form. -/
theorem decode32_words :
    decode32 0x02e66633 = some (.rem 12 12 14) ∧
    decode32 0x036bfb33 = some (.remu 22 23 22) ∧
    decode32 0x02c7473b = some (.divw 14 14 12) ∧
    decode32 0x02b562bb = some (.remw 5 10 11) ∧
    decode32 0x02b552bb = some (.divuw 5 10 11) ∧
    decode32 0x02b572bb = some (.remuw 5 10 11) := by decide

/-- The atomic addition needs both ordering bits. -/
theorem decode32_atomic :
    decode32 0x06532faf = some (.amoaddw 31 6 5) ∧
    decode32 0x04532faf = none ∧ decode32 0x00532faf = none ∧
    decode32 0x06533faf = none := by decide

/-- The two instructions of a compare-and-swap loop, each with its own ordering
bit. LR.W has no second source. -/
theorem decode32_reserve :
    decode32 0x14052faf = some (.lrw 31 10) ∧ decode32 0x1a652faf = some (.scw 31 10 6) ∧
    decode32 0x14152faf = none ∧ decode32 0x10052faf = none ∧ decode32 0x18652faf = none ∧
    decode32 0x14053faf = none ∧ decode32 0x1a653faf = none := by decide

/-- The four ways to move a double between memory and a register. -/
theorem decode_doubles :
    decode32 0x81078407 = none ∧ decode32 0x8107b407 = some (.fld 8 15 (-2032)) ∧
    decode32 0x56c73027 = some (.fsd 14 12 1376) ∧
    decode16 0x2188 = some (.fld 10 11 0) ∧ decode16 0xa188 = some (.fsd 11 10 0) ∧
    decode16 0x2422 = some (.fld 8 2 8) ∧ decode16 0xa422 = some (.fsd 2 8 8) := by decide

/-- The moves of a single and the division of doubles. Other rounding modes and
the division of singles stay outside the decoder. -/
theorem decode_singles :
    decode32 0x5dc7a787 = some (.flw 15 15 1500) ∧
    decode32 0x0cf12c27 = some (.fsw 2 15 216) ∧
    decode32 0x1a857553 = some (.fdivd 10 10 8) ∧
    decode32 0x1a851553 = none ∧ decode32 0x18857553 = none := by decide

/-- The way of a ratio of two integers to an integer register. The conversions of
32-bit and of unsigned integers stay outside the decoder. -/
theorem decode_ratio :
    decode32 0xd2228053 = some (.fcvtdl 0 5) ∧
    decode32 0x1a008053 = some (.fdivd 0 1 0) ∧
    decode32 0xe2000553 = some (.fmvxd 10 0) ∧
    decode32 0xd2028053 = none ∧ decode32 0xd2328053 = none ∧
    decode32 0xe2001553 = none := by decide

end BtcLean.Impl.ISA.RV64.Wide
