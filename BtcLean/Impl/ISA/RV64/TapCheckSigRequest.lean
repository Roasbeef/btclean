import BtcLean.Impl.ISA.RV64.CoreHelperTapCode

/-!
  # A call to RV64 EvalChecksig in tapscript

  The interpreter passes the two operands, the execution data, the flags,
  the checker, the version 3 and two result pointers. This module states
  what the registers and the memory must hold.

  Checked claims: none. The conditions name no fixed address of a caller's
  object.
-/

namespace BtcLean.Impl.ISA.RV64.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

/-- The stack range of the helper, below the caller's stack pointer. -/
abbrev low (E : HelperCall) : Word := E.sp - BitVec.ofNat 64 65536

/-- A range that is read after the stores to the stack, to the result byte
and to the budget. It is apart from all three. -/
def Far (E : HelperCall) (exec a : Word) (n : Nat) : Prop :=
  DisjointRead (low E) (65536 + 240) a n ∧ DisjointRead E.out 1 a n ∧
    DisjointRead (exec + 80#64) 8 a n

/-- The entry state `u` of the helper in tapscript. The signature and the
key are the operand vectors `E.sig` and `E.key`, with the bytes `sig` at
`sigAt` and `key` at `keyAt`. The budget is `weight`, the guard `guard`. -/
structure Request (p : Permissions) (u : State) (E : HelperCall) (exec sigAt keyAt table target
    guard : Word) (sig key : List UInt8) (weight : Int) : Prop where
  /-- The function entry. -/
  pc : u.pc = helperEntry
  /-- The stack pointer of the caller. -/
  top : u.regs 2 = E.sp + 240#64
  /-- The registers of the caller. -/
  kept : ∀ j ∈ saved, u.regs j = E.g j
  /-- The return address. -/
  link : u.regs 1 = E.back
  /-- It is an instruction address. -/
  even : E.back.toNat % 2 = 0
  /-- The code is mapped. -/
  linked : Linked p u.mem
  /-- The stack has room for the helper. -/
  room : Room p 65536 240 0 E.sp
  /-- The stack guard. -/
  seen : GuardSeen p u.mem (low E) (65536 + 240) E.cell guard
  /-- The guard is apart from the stores outside the stack. -/
  guardFar : DisjointRead E.out 1 E.cell 8 ∧ DisjointRead (exec + 80#64) 8 E.cell 8 ∧
    DisjointRead E.err 4 E.cell 8
  /-- The signature operand. -/
  sigArg : u.regs 10 = E.sig
  /-- Its header can be read. -/
  sigRead : DataAccess p.readable E.sig 8 ∧ DataAccess p.readable (E.sig + 8#64) 8
  /-- It is not on the stack of the helper. -/
  sigAway : DisjointRead (low E) (65536 + 240) E.sig 8 ∧
    DisjointRead (low E) (65536 + 240) (E.sig + 8#64) 8
  /-- Its first byte. -/
  sigFirst : readLE u.mem E.sig 8 = sigAt
  /-- Its end. -/
  sigLast : readLE u.mem (E.sig + 8#64) 8 = sigAt + word sig.length
  /-- A script element has at most 520 bytes. -/
  sigSmall : sig.length ≤ 520
  /-- The key operand. -/
  keyArg : u.regs 11 = E.key
  /-- Its header can be read. -/
  keyRead : DataAccess p.readable E.key 8 ∧ DataAccess p.readable (E.key + 8#64) 8
  /-- It is apart from the stores. -/
  keyFar : Far E exec E.key 8 ∧ Far E exec (E.key + 8#64) 8
  /-- Its first byte. -/
  keyFirst : readLE u.mem E.key 8 = keyAt
  /-- Its end. -/
  keyLast : readLE u.mem (E.key + 8#64) 8 = keyAt + word key.length
  /-- A script element has at most 520 bytes. -/
  keySmall : key.length ≤ 520
  /-- The execution data. -/
  execArg : u.regs 14 = exec
  /-- Its byte that says the budget is set can be read. -/
  initRead : DataAccess p.readable (exec + 74#64) 1
  /-- It is apart from the stores before the read. -/
  initFar : DisjointRead (low E) (65536 + 240) (exec + 74#64) 1 ∧
    DisjointRead E.out 1 (exec + 74#64) 1
  /-- The budget is set. -/
  init : readLE u.mem (exec + 74#64) 1 ≠ 0
  /-- The budget can be read and written. -/
  budgetArea : DataAccess p.readable (exec + 80#64) 8 ∧ DataAccess p.writable (exec + 80#64) 8
  /-- It is apart from the stores before the read. -/
  budgetFar : DisjointRead (low E) (65536 + 240) (exec + 80#64) 8 ∧
    DisjointRead E.out 1 (exec + 80#64) 8
  /-- Its store misses the stack of the helper. -/
  budgetStack : DisjointRead (exec + 80#64) 8 (low E) (65536 + 240)
  /-- The budget as a signed word. -/
  budget : readLE u.mem (exec + 80#64) 8 = BitVec.ofInt 64 weight
  /-- It is not negative and fits. -/
  weightRange : 0 ≤ weight ∧ weight < 2 ^ 63
  /-- The flags register. -/
  flagsArg : u.regs 15 = X86.Eval.Consensus.argument E.flags
  /-- The version is tapscript. -/
  versionArg : u.regs 17 = 3
  /-- The checker register. -/
  checkerArg : u.regs 16 = E.checker
  /-- The method table of the checker. -/
  method : readLE u.mem E.checker 8 = table
  /-- The table pointer can be read. -/
  methodRead : DataAccess p.readable E.checker 8
  /-- It is apart from the stores. -/
  methodFar : Far E exec E.checker 8
  /-- The entry of the Schnorr check. -/
  entry : readLE u.mem (table + 8#64) 8 = target
  /-- The table entry can be read. -/
  entryRead : DataAccess p.readable (table + 8#64) 8
  /-- It is apart from the stores. -/
  entryFar : Far E exec (table + 8#64) 8
  /-- The method is an instruction address. -/
  targetEven : target.toNat % 2 = 0
  /-- The status argument. -/
  errArg : readLE u.mem (E.sp + 240#64) 8 = E.err
  /-- It can be read. -/
  errRead : DataAccess p.readable (E.sp + 240#64) 8
  /-- It is not null. -/
  errSome : E.err ≠ 0
  /-- The status can be written. -/
  errWrite : DataAccess p.writable E.err 4
  /-- Its store misses the stack of the helper. -/
  errStack : DisjointRead E.err 4 (low E) (65536 + 240)
  /-- The result argument. -/
  outArg : readLE u.mem (E.sp + 248#64) 8 = E.out
  /-- It can be read. -/
  outRead : DataAccess p.readable (E.sp + 248#64) 8
  /-- The result can be written. -/
  outWrite : DataAccess p.writable E.out 1
  /-- Its store misses the stack of the helper. -/
  outStack : DisjointRead E.out 1 (low E) (65536 + 240)

end BtcLean.Impl.ISA.RV64.TapCheckSig
