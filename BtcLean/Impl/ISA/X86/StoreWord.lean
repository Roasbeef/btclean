import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # The x86-64 two-byte signature length store

  The PUSHDATA2 branch of CScript's signature builder uses the low
  word of R13 and an address in R12. REX.R and REX.B extend those
  registers independently. REX.W would override the word size.

  Checked claims:
  * The linked five-byte instruction selects R13W and the address in R12.
  * The earlier unextended word store still decodes. A truncated SIB,
    register target, RIP displacement or overriding REX.W is rejected.
  * The machine checks and writes exactly two bytes, preserving flags.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV (storeLE)

set_option maxRecDepth 65536 in
/-- The length store in the linked builder writes R13W to the address
held in R12 using a SIB byte without an index. -/
theorem storeWord_decode :
    decodeAt coreAMD64BuildSignatureScript 681 =
      some (.storeWord (.mem false (some 12) none 0 0) 13, 5) :=
  by decide +kernel

/-- The base and source extensions work independently and the earlier
stack-relative store still decodes. REX.W, additional prefixes, register
destinations, RIP-relative forms and truncated bytes fail closed. -/
theorem storeWord_forms :
    decodeExact [0x66, 0x89, 0x44, 0x24, 0x28] =
      some (.storeWord (.mem false (some 4) none 0 40) 0) ∧
    decodeExact [0x66, 0x41, 0x89, 0x2c, 0x24] =
      some (.storeWord (.mem false (some 12) none 0 0) 5) ∧
    decodeExact [0x66, 0x44, 0x89, 0x2c, 0x24] =
      some (.storeWord (.mem false (some 4) none 0 0) 13) ∧
    decodeExact [0x66, 0x47, 0x89, 0x2c, 0x64] =
      some (.storeWord (.mem false (some 12) (some 12) 1 0) 13) ∧
    decodeExact [0x66, 0x4d, 0x89, 0x2c, 0x24] = none ∧
    decodeExact [0x66, 0x2e, 0x45, 0x89, 0x2c, 0x24] = none ∧
    decodeExact [0x66, 0x45, 0x89, 0xec] = none ∧
    decodeExact [0x66, 0x45, 0x89, 0x2d, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x45, 0x89, 0x2c] = none ∧
    decodeExact [0x66, 0x45, 0x89] = none :=
  by decide +kernel

/-- The linked instruction permits exactly the two-byte write at R12.
Execution writes the little-endian word and advances the PC by five. -/
theorem storeWord_step (p : Permissions) (s : State) :
    let op := Instruction.storeWord (.mem false (some 12) none 0 0) 13
    (Allowed p s 5 op ↔ UserSpan p.writable (s.regs 12) 2) ∧
      execute op 5 s = some { s with
        pc := s.pc + 5
        mem := storeLE 2 s.mem (s.regs 12) (s.regs 13) } := by
  simp [Allowed, Operand.permitted, execute, addressOf]

end BtcLean.Impl.ISA.X86
