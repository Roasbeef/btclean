import BtcLean.Impl.ISA.RV64.EvalDupRuntime

/-!
  # RV64 EvalScript returns after one OP_DUP

  The selected input supplied a nonempty payload and filled the
  only slot. The locking script runs one opcode. Both the one-byte
  store and the library copy leave the duplicate equal to that item.

  Checked claims:
  * The checked interpreter reaches the growth helper, releases
    the temporary, checks the new depth and returns to its caller.
  * The main stack retains both copies and the caller's ABI.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays afterMove)

variable {dest addr : Word} {heap : Memory}

open Payload.Sequence (Store installed retained retainedCaller)
variable {v : State}

/-- The interpreter duplicates a single inherited nonempty payload,
checks the two-slot stack and returns with both items intact. -/
theorem returns_dup
    (ctx : Context p live m r bias fn sp guard canary data stop [0x76])
    (prior : Inherited p live m r [(buf, bytes)] slot 1)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (table : Text.Mapped (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + 156) 4)
    (lib : Payload.AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) fn sp slot buf
      bytes ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    ∃ dest addr back, Run p live response base fn sp slot buf dest addr bytes ⟨base, r, m⟩ back ∧
      Returns p back (Payload.Sequence.Success p live r sp dest 2 [(buf, bytes), (addr, bytes)]
        m) := by
  obtain ⟨ptr, t, path, h⟩ :=
    invoke ctx prior pos bound table apart reader read lib runtime.alloc runtime.move
  obtain ⟨dest, addr, u, calls, slots, fresh, grown⟩ :=
    h.insert ctx pos bound lib (runtime.insert ptr t path)
  obtain ⟨store, head, keep⟩ := h.stored ctx pos slots fresh grown
  obtain ⟨back, v, freed, trace, pc, held, intact, image⟩ :=
    h.discard ctx calls grown head (runtime.free ptr t dest addr u path calls store)
  exact ⟨dest, addr, back, ⟨ptr, t, u, path, calls, freed⟩,
    Returns.prepend trace (h.finish ctx store keep pc held intact image)⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
