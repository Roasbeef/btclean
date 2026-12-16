import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralRoom

/-!
  # The x86-64 direct push through the fourth slot

  A 20-byte push uses the bulk path through the resolved memmove
  slot. The allocation counter and the reached operator-new link
  pick the fourth payload address before the transfer.

  Checked claims:
  * The checked interpreter performs a new allocation and the copy,
    then reaches +684 with four occupied slots.
  * The exact new allocation is fresh, including the two spill words.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

/-- The in-place path called the allocator and memmove, published
the commitment and reached the combined-depth test. -/
structure LiteralPush (hash : List UInt8) (array : Word) (items : Items)
    (ready placed : State) : Prop where
  /-- Only the reached allocator and bulk copy require responses. -/
  calls : SpareCalls permissions (spareLive (pushLive items) array 4)
    respond 0 move sp (reader 20) (payload 3) 20 ready placed
  /-- Neither prior data nor caller spill words alias the newly acquired payload. -/
  fresh : DataAllocation (spareLive (inserting live (reader 20) 20 items) array 4)
    permissions (payload 3) 20
  /-- The linked stores retain the old headers and publish the fourth. -/
  stack : SpareStack (pushLive items) sp (sp + 1984#64) array (reader 20)
    (payload 3) 3 4 20 ready.mem placed.mem hash
  /-- The two depths and the script pointer are ready for the checked comparison. -/
  test : SpareReady coreAMD64EvalScriptBase sp 0x6000 (registers 6) 3 placed
  /-- The same service has advanced the payload counter to four. -/
  supply : Supply placed.mem 4

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The selected push enters the actual spare-slot path, which
allocates a fourth payload and copies the read commitment to it. -/
theorem LiteralReady.push (h : LiteralReady hash array items loop ready)
    (slots : array = headers 4) (earlier : Earlier live items)
    (depth : items.length = 3) (size : hash.length = 20) :
    ∃ placed, LiteralPush hash array items ready placed := by
  subst array
  have layout := h.room depth size
  have start := h.via.2.2
  have atDepth : Supply ready.mem items.length := depth.symm ▸ start
  have runtime := inplace atDepth earlier (by omega)
    (show 20 ≤ 520 by decide) (show 20 ≤ 520 by decide) (show 4 ≤ 2000 by decide)
  have abi := runtime.1
  obtain ⟨pc, tls, ⟨top, bp, script⟩, _, success, opcode, _⟩ := h.via.2.1
  have run := Eval.Payload.sparePush (f := ready.flags) (fs := ready.fsBase)
    (response := respond) (fn := move)
    (token := ⟨20, hash⟩) layout top bp success h.frame.version h.active opcode
    (literalRead size) (by
      change Eval.Payload.SpareRuntime _ _ _ _ _ _ _ _ hash.length _ _
      rw [size, ← show ready.pc = 0 + coreAMD64EvalScriptBase + 533 from pc]
      exact abi)
  dsimp only at run
  rw [← show ready.pc = 0 + coreAMD64EvalScriptBase + 533 from pc] at run
  obtain ⟨ptr, placed, calls, space, test, stack⟩ := run
  simp only [size] at calls space
  rw [script, tls] at test
  obtain ⟨mid, alloc, transfer⟩ := id calls
  obtain ⟨rfl, next⟩ := start.payload (by decide) (.inr rfl) alloc
  rw [Eval.Payload.SpareViaCopy, ite_eq_right (by decide)] at transfer
  obtain ⟨back, copy, done⟩ := transfer
  exact ⟨placed, calls, runtime.fresh calls space, stack, test, (next.moved copy).path done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
