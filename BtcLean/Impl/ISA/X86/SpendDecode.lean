import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Core's x86-64 caller through the first return

  Linear decoding includes cleanup blocks between the second EvalScript
  call and the return. Other branches reach later disjoint pieces of
  VerifyScript. Record those targets separately.

  Checked claims:
  * The first 873 bytes decode into 184 instructions ending in RET.
  * Both direct evaluation calls target the pinned EvalScript body.
  * Each jump within this prefix lands at a decoded instruction.
  * The linked P2SH copy decodes MOVQ and PUNPCKLQDQ targeting XMM0.
  * An unaligned MOVAPS store cannot retire.
-/

namespace BtcLean.Impl.ISA.X86
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages

/-- Decode the prefix through the first RET, checking every internal
jump and reporting the exits and absolute call addresses in order. -/
def verifyPrefix : Option (Nat × List Nat × List Int) := do
  let bytes := (coreAMD64VerifyScript.toList.take 873).toArray
  let ops ← sweep bytes 0 bytes.size
  let starts := ops.map (fun line => line.1)
  let mut dests := []
  let mut calls := []
  for (_, next, op) in ops do
    match op with
    | .jmpReg .. | .jmpMem .. => failure
    | .jmp d | .jcc _ d =>
      let dst := Int.ofNat next + d
      guard (0 ≤ dst)
      if dst.toNat < bytes.size then guard (starts.contains dst.toNat)
      else dests := dst.toNat :: dests
    | .call d => calls := (Int.ofNat (coreAMD64VerifyScriptBase.toNat + next) + d) :: calls
    | _ => pure ()
  guard (ops.getLast?.map (·.2.2) == some .ret)
  return (ops.length, dests.reverse, calls.reverse)

set_option maxRecDepth 16384 in
/-- Both evaluation calls reach the linked EvalScript. All jumps land
at instruction starts in the prefix or one of six later offsets. -/
theorem verify_prefix : verifyPrefix =
    some (184, [1144, 880, 1264, 1216, 911, 2912],
      [0x836e00, Int.ofNat coreAMD64EvalScriptBase.toNat, Int.ofNat coreAMD64EvalScriptBase.toNat,
       Int.ofNat coreAMD64SizedDeleteBase.toNat, Int.ofNat coreAMD64SizedDeleteBase.toNat,
       Int.ofNat coreAMD64SizedDeleteBase.toNat, Int.ofNat coreAMD64SizedDeleteBase.toNat]) := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- The linked P2SH copy moves RCX into XMM0 and duplicates its low 64 bits. -/
theorem verify_copy_registers :
    decodeAt coreAMD64VerifyScript 1345 = some (.movq 0 1, 5) ∧
    decodeAt coreAMD64VerifyScript 1353 = some (.punpcklqdq 0 0, 4) := by decide +kernel

-- REX.R extends only the destination and REX.B only the source.
example : decodeExact [0x66, 0x4d, 0x0f, 0x6e, 0xff] = some (.movq 15 15) ∧
    decodeExact [0x66, 0x41, 0x0f, 0x6c, 0xc7] = some (.punpcklqdq 0 15) ∧
    decodeExact [0x66, 0x44, 0x0f, 0x6c, 0xf8] = some (.punpcklqdq 15 0) := by decide +kernel

-- Reject unmodeled prefixes, RIP-relative memory sources and trailing bytes.
example : decodeExact [0x66, 0x48, 0x0f, 0x6c, 0xff] = none ∧
    decodeExact [0x66, 0x2e, 0x0f, 0x6e, 0xc1] = none ∧
    decodeExact [0x66, 0x2e, 0x0f, 0xef, 0xc0] = none ∧
    decodeExact [0x66, 0x48, 0x0f, 0xef, 0xc0] = none ∧
    decodeExact [0xf3, 0x48, 0x0f, 0x6e, 0xc1] = none ∧
    decodeExact [0x66, 0x48, 0x0f, 0x6e, 0x05, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x0f, 0x6c, 0x05, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x0f, 0x6c, 0xc0, 0x90] = none := by decide +kernel

/-- Unlike MOVUPS, MOVAPS requires a sixteen-byte aligned destination. -/
theorem movaps_unaligned (s : State) (n : Nat) (fs : Bool) (b i : Option Nat)
    (k : Nat) (disp : BitVec 64) (src : Nat)
    (bad : (addressOf s fs b i k disp).toNat % 16 ≠ 0) :
    execute (.movaps (.mem fs b i k disp) src) n s = none := by
  simp only [execute, bad, ↓reduceIte]

-- A truncated RIP-relative load, AH used as a low register, PXOR
-- with distinct registers and a truncated immediate all fail decoding.
example : decodeExact [0x0f, 0xb6, 0x05, 1, 2, 3] = none ∧
    decodeExact [0x0f, 0x94, 0xc4] = none ∧ decodeExact [0x08, 0xe1] = none ∧
    decodeExact [0x66, 0x0f, 0xef, 0xc1] = none ∧ decodeExact [0xc6, 0x01] = none := by
  decide +kernel

end BtcLean.Impl.ISA.X86
