import BtcLean.Impl.ISA.X86.CheckSigCheckerCopy

/-!
  # The x86-64 signature checker object

  The interpreter calls the checker through an object with a method table.
  The object holds the transaction, the input index, the amount and the
  cached transaction digests.

  Checked claims:
  * The fields keep their values while a routine uses only its own storage.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.EvalImages

/-- A checker object of the caller with the standard ECDSA verifier. -/
structure CheckerObject (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (checker table tx index cache : Word) : Prop where
  /-- The object can be read. -/
  read : UserSpan p.readable checker 40
  /-- It is in use. -/
  own : H.Owned base checker 40
  /-- It is not on the stack. -/
  away : Apart S (checker, 40)
  /-- The method table. -/
  method : readLE base checker 8 = table
  /-- The transaction. -/
  tx : readLE base (checker + 8#64) 8 = tx
  /-- The input index. -/
  index : readLE base (checker + 20#64) 4 = index
  /-- The amount is not negative. -/
  amount : (readLE base (checker + 24#64) 8).toNat < 2 ^ 63
  /-- The cached digests. -/
  cache : readLE base (checker + 32#64) 8 = cache
  /-- The table entry of the verifier can be read. -/
  entryRead : UserSpan p.readable (table + 48#64) 8
  /-- It is in use. -/
  entryOwn : H.Owned base (table + 48#64) 8
  /-- It is not on the stack. -/
  entryAway : Apart S (table + 48#64, 8)
  /-- It names the standard verifier. -/
  entry : readLE base (table + 48#64) 8 = coreAMD64VerifyECDSASignatureBase

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {checker table tx index cache : Word} {mine : List (Word × Nat)} {k : Nat}

/-- A field keeps its value. -/
theorem CheckerObject.field (h : CheckerObject p H S base checker table tx index cache)
    (work : HeapWork H S base m mine k) (o n : Nat) (fit : o + n ≤ 40) :
    readLE m (checker + BitVec.ofNat 64 o) n = readLE base (checker + BitVec.ofNat 64 o) n :=
  work.read (h.own.field o n fit) (h.away.reads.field o n fit)

end BtcLean.Impl.ISA.X86.CheckSig
