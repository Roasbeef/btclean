import BtcLean.Impl.ISA.X86.EvalDupPlaced

/-!
  # The x86-64 OP_DUP handler on a full nonempty vector

  The current element count determines the old allocation, the
  address of the last header and the doubled capacity. A separate
  upper bound selects the ordinary loop branch after insertion.

  Checked claims:
  * For depths one through 999 the linked handler leaves the
    new payload after all original slots and reaches +723.
  * When the live set protects prior items, all old bytes survive
    the transfer and both linked releases.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove afterMove)
open Payload (withBuffer FullCalls)
open StackItems (withItems Items Contents Owned)

variable {count n : Nat} {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {bias fn sp low fs canary stack old ptr buf array fresh : Word} {live : Word → Prop}
  {response : State → Option State} {s t u : State} {bytes : List UInt8} {items : Items}

/-- From a full stack whose next depth is legal, the linked handler
returns to the loop with an independent payload after the old entries. -/
theorem handlerFull (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (room : count < 1000) (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (alt : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0)
    (runtime : HandlerRuntime p live response bias fn sp low fs stack old buf bytes.length
      ⟨site bias, r, f, m, fs⟩ count) :
    ∃ array fresh t, HandlerCalls p live response bias fn sp low fs stack old buf array fresh
        bytes.length ⟨site bias, r, f, m, fs⟩ t count ∧
      Room p live array fresh bytes.length count ∧
      Placed stack old array fresh count bytes m t.mem ∧ Effects live low sp stack m t.mem ∧
      t.pc = bias + coreAMD64EvalScriptBase + 723 ∧ t.fsBase = fs ∧ Live sp (r 12) t.regs := by
  obtain ⟨runtime, library, more, cleanup⟩ := runtime
  obtain ⟨ptr, t, path, alloc, call, kept, payload⟩ := invoke env top bp runtime library
  obtain ⟨array, fresh, u, growth, slots, data, _, post⟩ :=
    grow env path alloc call kept payload more
  have inserted : Inserted p live response bias fn sp low fs stack old buf ptr array fresh
      bytes.length ⟨site bias, r, f, m, fs⟩ u count := ⟨t, path, alloc, call, growth⟩
  obtain ⟨pc, tls, regs, survived, placed, header⟩ := relocated env call kept payload post
  obtain ⟨space, temp⟩ := replacement alloc slots data
  obtain ⟨bytesFree, scratchFree⟩ := free temp env.caller.frame
  obtain ⟨v, deleted, addr, thread, liveRegs, stable⟩ :=
    retire env pc tls regs survived header temp.1.1
      (cleanup ptr array fresh u inserted bytesFree scratchFree)
  have effects := survived.after stable
  have after := placed.after space env.depth.1 env.caller.output.1
    (env.caller.output.2.2.2.storeField 16 120 (by decide)) env.caller.frame stable
  obtain ⟨out, test, next, fsEq, held, same⟩ :=
    depthAt env addr thread liveRegs effects after.1 room alt last
  exact ⟨array, fresh, out, ⟨ptr, u, v, inserted, deleted, test⟩, space,
    same.symm ▸ after, same.symm ▸ effects, next, fsEq, held⟩

/-- With the caller and earlier payloads protected, the checked call
extends the ordered list, preserving ownership and the loop frame. -/
theorem handlerItems
    (env : Source p (withItems live items) m bias sp low fs canary stack old buf
      bytes items.length)
    (room : items.length < 1000) (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (alt : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0)
    (contents : Contents m old items)
    (owned : Owned live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (temp : Span live (sp + 736#64) 24)
    (obj : Span live stack 24)
    (runtime : HandlerRuntime p (withItems live items) response bias fn sp low fs stack old buf
      bytes.length ⟨site bias, r, f, m, fs⟩ items.length) :
    ∃ array fresh t,
      HandlerCalls p (withItems live items) response bias fn sp low fs stack old buf array fresh
        bytes.length ⟨site bias, r, f, m, fs⟩ t items.length ∧
      Output.Header t.mem stack array (array + word (24 * (items.length + 1)))
        (array + word (48 * items.length)) ∧
      Payload.Appended p live t.mem array (2 * items.length) (items ++ [(fresh, bytes)]) ∧
      Effects (withItems live items) low sp stack m t.mem ∧
      t.pc = bias + coreAMD64EvalScriptBase + 723 ∧ t.fsBase = fs ∧ Live sp (r 12) t.regs := by
  obtain ⟨array, fresh, t, via, space, placed, effects, done⟩ :=
    handlerFull env room top bp alt last runtime
  exact ⟨array, fresh, t, via, placed.1,
    placed.append space contents owned frame temp obj env.size.1 effects, effects, done⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
