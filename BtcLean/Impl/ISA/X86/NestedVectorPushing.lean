import BtcLean.Impl.ISA.X86.NestedVectorAsked

/-!
  # The record `Pushing`

  The state at the call of the push. The vector is in the frame and its block
  `cp` holds the redeem script.

  Checked claims: none. The module only states the type for `NestedVector`.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out stop out' dst new keep : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k pl version cap cap' : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}

/-- The state at the call of the push. The vector is in the frame and its block
`cp` holds the redeem script. -/
structure Pushing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (dst new : Word) (version : Nat) (keep out stop : Word)
    (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow)
    (cp : Word) (heap : Memory) (c : State) : Prop where
  /-- The call. -/
  call : Calling R.sp fs c.regs heap push (verifyEntry + 3225) c
  /-- The direction flag is clear. -/
  direction : c.directionFlag = false
  /-- The object. -/
  object : c.regs 7 = R.sp + 272#64
  /-- The vector. -/
  vector : c.regs 6 = R.sp + 208#64
  /-- The registers after it. -/
  after : ∀ v, CallSite R.sp fs c.regs (verifyEntry + 3225) v →
    NestedSite fs R out stop out' (verifyEntry + 3225) v
  /-- The block is not null. -/
  some : cp ≠ 0
  /-- It holds the redeem script. -/
  redeem : ShaReply.argument c.mem cp (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument c.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k c.mem (pushedCells R keep cp code.length ++
    nestCells R dst code.length version new program.length out' cap') out cap rows out' cap' rows'
    ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length)

end BtcLean.Impl.ISA.X86.ScriptHash
