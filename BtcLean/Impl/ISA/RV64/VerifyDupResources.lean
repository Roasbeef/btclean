import BtcLean.Impl.ISA.RV64.VerifyDupReturn
import BtcLean.Impl.ISA.Spend.Dup

/-!
  # Runtime services and checked calls for an RV64 OP_DUP spend

  The allocator first supplies a reader and a one-slot stack.
  The copy helper takes over during the second interpreter call.
  Both calls share one response function.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- The only heap services needed for one nonempty push and OP_DUP. -/
structure DupResources (p : Permissions) (live remaining : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word)
    (m : Memory) (first : List UInt8) : Prop where
  /-- The unlocking call has allocation, copy and reader release services. -/
  unlock : UnlockPayloadHeap p live fn move response bias sp guard r m first.length
  /-- The locking call starts with the earlier array and one occupied slot. -/
  lock : ∀ s t u buf fresh ptr,
    Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr first s t →
    Memset.Via p fn response [sp + 345, sp + 386] t u →
    EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u →
    Eval.Dup.Runtime p live response (bias + coreRV64EvalScriptBase)
      move (child sp) fresh ptr first u
  /-- The verifier releases both payloads and the new header array at its destructor. -/
  release : ∀ u v fresh ptr array addr start,
    DupPushed p live response bias move sp fresh ptr array addr first u v →
    CheckedTrace p v start → start.pc = bias + coreRV64VerifyScriptBase + 380 →
    StackReleases p remaining response (bias + coreRV64VerifyScriptBase) sp array 2
      [(ptr, first), (addr, first)] start

/-- The verifier reaches both actual interpreter calls, retains the
first item across the switch, tests the final top item and restores
the original caller with the reported verdict and status. -/
def DupRun (p : Permissions) (live remaining : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp low guard : Word) (r : Nat → Word)
    (m : Memory) (first : List UInt8) (ok : Bool) : Prop :=
  let base := bias + coreRV64VerifyScriptBase
  ∃ s t u v w buf fresh ptr array addr,
    Memset.Via p fn response [sp + 217, sp + 258] ⟨base, r, m⟩ s ∧
    EvalCall base sp guard r 224 (r 10) 216 s ∧
    Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr first s t ∧
    Memset.Via p fn response [sp + 345, sp + 386] t u ∧
    EvalCall base sp guard r 328 (r 11) 344 u ∧
    Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds u.mem fresh ptr (ptr + word first.length) first ∧
    DupPushed p live response bias move sp fresh ptr array addr first u v ∧
    CheckedTrace p v w ∧
    ThroughStack p remaining response base sp array 2 [(ptr, first), (addr, first)] w
      (Returned r remaining m sp low ok (pushStatus (Script.castToBool first) ok))

end BtcLean.Impl.ISA.RV64.Verify
