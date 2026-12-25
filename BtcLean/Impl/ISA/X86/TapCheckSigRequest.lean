import BtcLean.Impl.ISA.X86.CheckSigFrame
import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # A call to x86-64 EvalChecksig in tapscript

  In tapscript the interpreter passes the same arguments as before, and the
  execution data in R8. The helper never asks for storage. It writes the
  result byte, the budget in the execution data, the status and two of its
  own stack arguments before the tail call of the Schnorr check. This
  module states what the memory must hold for these accesses.

  Checked claims:
  * The conditions name no fixed address of a caller's object.
-/

namespace BtcLean.Impl.ISA.X86.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig (Linked Room here)

/-- A range that is read after the stores to the stack, to the result byte
and to the budget. It is apart from all three. -/
def Far (sp out exec a : Word) (n : Nat) : Prop :=
  DisjointRead (sp - BitVec.ofNat 64 65536) 65720 a n ∧ DisjointRead out 1 a n ∧
    DisjointRead (exec + 80#64) 8 a n

/-- The entry state `u` of the helper in tapscript. The signature and the key
are the operand vectors at `vecSig` and `vecKey`, with the bytes `sig` at
`sigAt` and `key` at `keyAt`. The budget is `weight`. -/
structure Request (p : Permissions) (u : State) (sp vecSig sigAt vecKey keyAt exec err out
    checker table target : Word) (flags : Script.Flags) (sig key : List UInt8) (weight : Int) :
    Prop where
  /-- The function entry. -/
  pc : u.pc = here
  /-- The stack pointer addresses the return link. -/
  top : u.regs 4 = sp + 184#64
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The return address is a user address. -/
  user : (readLE u.mem (sp + 184#64) 8).toNat < 2 ^ 47
  /-- The code is mapped. -/
  linked : Linked p u.mem
  /-- The stack has room for the helper. -/
  room : Room p sp
  /-- The two stack arguments that the tail call replaces can be written. -/
  args : UserSpan p.writable (sp + 192#64) 8 ∧ UserSpan p.writable (sp + 200#64) 8
  /-- The stack guard can be read. -/
  tls : UserSpan p.readable (u.fsBase + 40#64) 8
  /-- It is apart from every store. -/
  guardFar : Far sp out exec (u.fsBase + 40#64) 8
  /-- So is the return link from the stores outside the stack. -/
  linkFar : DisjointRead out 1 (sp + 184#64) 8 ∧ DisjointRead (exec + 80#64) 8 (sp + 184#64) 8
  /-- The signature operand. -/
  sigArg : u.regs 7 = vecSig
  /-- Its header can be read. -/
  sigRead : UserSpan p.readable vecSig 8 ∧ UserSpan p.readable (vecSig + 8#64) 8
  /-- It is not on the stack of the helper. -/
  sigAway : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 vecSig 8 ∧
    DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (vecSig + 8#64) 8
  /-- Its first byte. -/
  sigFirst : readLE u.mem vecSig 8 = sigAt
  /-- Its end. -/
  sigLast : readLE u.mem (vecSig + 8#64) 8 = sigAt + word sig.length
  /-- A script element has at most 520 bytes. -/
  sigSmall : sig.length ≤ 520
  /-- The key operand. -/
  keyArg : u.regs 6 = vecKey
  /-- Its header can be read. -/
  keyRead : UserSpan p.readable vecKey 8 ∧ UserSpan p.readable (vecKey + 8#64) 8
  /-- It is apart from the stores. -/
  keyFar : Far sp out exec vecKey 8 ∧ Far sp out exec (vecKey + 8#64) 8
  /-- Its first byte. -/
  keyFirst : readLE u.mem vecKey 8 = keyAt
  /-- Its end. -/
  keyLast : readLE u.mem (vecKey + 8#64) 8 = keyAt + word key.length
  /-- A script element has at most 520 bytes. -/
  keySmall : key.length ≤ 520
  /-- The execution data. -/
  execArg : u.regs 8 = exec
  /-- Its byte that says the budget is set can be read. -/
  initRead : UserSpan p.readable (exec + 74#64) 1
  /-- It is apart from the stores before the read. -/
  initFar : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (exec + 74#64) 1 ∧
    DisjointRead out 1 (exec + 74#64) 1
  /-- The budget is set. -/
  init : readLE u.mem (exec + 74#64) 1 ≠ 0
  /-- The budget can be read and written. -/
  budgetArea : UserSpan p.readable (exec + 80#64) 8 ∧ UserSpan p.writable (exec + 80#64) 8
  /-- It is apart from the stores before the read. -/
  budgetFar : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (exec + 80#64) 8 ∧
    DisjointRead out 1 (exec + 80#64) 8
  /-- Its store misses the stack of the helper. -/
  budgetStack : DisjointRead (exec + 80#64) 8 (sp - BitVec.ofNat 64 65536) 65720
  /-- The budget as a signed word. -/
  budget : readLE u.mem (exec + 80#64) 8 = BitVec.ofInt 64 weight
  /-- It is not negative and fits. -/
  weightRange : 0 ≤ weight ∧ weight < 2 ^ 63
  /-- The flags register. -/
  flagsArg : ((u.regs 9).truncate 32).zeroExtend 64 = Eval.Consensus.argument flags
  /-- The version is tapscript. -/
  versionArg : readLE u.mem (sp + 200#64) 4 = 3
  /-- The checker argument. -/
  checkerArg : readLE u.mem (sp + 192#64) 8 = checker
  /-- The method table of the checker. -/
  method : readLE u.mem checker 8 = table
  /-- The table pointer can be read. -/
  methodRead : UserSpan p.readable checker 8
  /-- It is apart from the stores. -/
  methodFar : Far sp out exec checker 8
  /-- The entry of the Schnorr check. -/
  entry : readLE u.mem (table + 8#64) 8 = target
  /-- The table entry can be read. -/
  entryRead : UserSpan p.readable (table + 8#64) 8
  /-- It is apart from the stores. -/
  entryFar : Far sp out exec (table + 8#64) 8
  /-- The method lies in user memory. -/
  targetUser : target.toNat < 2 ^ 47
  /-- The status pointer. -/
  errArg : readLE u.mem (sp + 208#64) 8 = err
  /-- It is not null. -/
  errSome : err ≠ 0
  /-- The status can be written. -/
  errWrite : UserSpan p.writable err 4
  /-- It is apart from the stack, the link and the guard. -/
  errAway : DisjointRead err 4 (sp - BitVec.ofNat 64 65536) 65720 ∧
    DisjointRead err 4 (sp + 184#64) 8 ∧ DisjointRead err 4 (u.fsBase + 40#64) 8
  /-- The result pointer. -/
  outArg : readLE u.mem (sp + 216#64) 8 = out
  /-- The result can be written. -/
  outWrite : UserSpan p.writable out 1
  /-- Its store misses the stack of the helper. -/
  outStack : DisjointRead out 1 (sp - BitVec.ofNat 64 65536) 65720

end BtcLean.Impl.ISA.X86.TapCheckSig
