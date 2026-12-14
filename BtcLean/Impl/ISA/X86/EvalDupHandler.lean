import BtcLean.Impl.ISA.X86.EvalDupDepth

/-!
  # Both deep copies in Core's x86-64 OP_DUP handler

  The first allocation holds a temporary copy. The vector-growth
  helper owns the second copy and doubles the old array.
  The caller then releases the temporary and checks the depth.

  Checked claims:
  * On a one-item stack the handler keeps the first payload and
    appends the second before rejoining the loop at +723.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

/-- The checked handler uses the actual temporary, then returns
from the growth helper on the same machine path. -/
def Inserted (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf ptr array fresh : Word) (n : Nat) (s u : State)
    (count : Nat := 1) : Prop :=
  ∃ t, ViaTemporary p live response bias fn sp old buf ptr n s t count ∧
    DataAllocation (beforeMove live old count) p ptr n ∧
    AtGrowth bias sp fs stack (s.regs 12) (lastSlot old count) t ∧
    FullCalls p (withBuffer live ptr n) response bias fn low old array ptr fresh count n t u

/-- After allocation and growth, the temporary can be released
once it and the callee's scratch space are outside the live set. -/
def HandlerRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf : Word) (n : Nat) (s : State) (count : Nat := 1) : Prop :=
  Allocator p live response bias sp old n s count ∧
    Library p live response bias fn sp low old n s.mem count ∧
    Grow p live response bias fn sp low fs stack old buf n s count ∧
    ∀ ptr array fresh u,
      Inserted p live response bias fn sp low fs stack old buf ptr array fresh n s u count →
      let keep := protectedAfter live low array fresh n count
      Span (fun x => ¬keep x) ptr n → Span (fun x => ¬keep x) (low + 16) 112 →
      Releases p keep response bias sp ptr n u

/-- The temporary release and the depth branch follow the two copies. -/
def HandlerCalls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf array fresh : Word) (n : Nat) (s t : State)
    (count : Nat := 1) : Prop :=
  ∃ ptr u v, Inserted p live response bias fn sp low fs stack old buf ptr array fresh n s u count ∧
    ViaDelete p (protectedAfter live low array fresh n count) response bias sp ptr n u v ∧
    CheckedTrace p v t

/-- The handler returns to the loop with the original item and a
fresh independent copy. It retains all the live caller data outside
the main header, temporary header and helper scratch area. -/
theorem handlerToDepth (env : Source p live m bias sp low fs canary stack old buf bytes)
    (away : DisjointRead stack 24 buf bytes.length) (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (alt : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0)
    (runtime : HandlerRuntime p live response bias fn sp low fs stack old buf bytes.length
      ⟨site bias, r, f, m, fs⟩) :
    ∃ array fresh t, HandlerCalls p live response bias fn sp low fs stack old buf array fresh
        bytes.length ⟨site bias, r, f, m, fs⟩ t ∧
      Room p live array fresh bytes.length ∧ Pair stack array buf fresh bytes t.mem ∧
      Effects live low sp stack m t.mem ∧ t.pc = bias + coreAMD64EvalScriptBase + 723 ∧
      t.fsBase = fs ∧ Live sp (r 12) t.regs := by
  obtain ⟨runtime, library, more, cleanup⟩ := runtime
  obtain ⟨ptr, t, path, alloc, call, kept, payload⟩ := invoke env top bp runtime library
  obtain ⟨array, fresh, u, growth, slots, data, _, post⟩ :=
    grow env path alloc call kept payload more
  have inserted : Inserted p live response bias fn sp low fs stack old buf ptr array fresh
      bytes.length ⟨site bias, r, f, m, fs⟩ u := ⟨t, path, alloc, call, growth⟩
  obtain ⟨pc, tls, regs, survived, pair, header⟩ := grown env away call kept payload post
  obtain ⟨space, temp⟩ := replacement alloc slots data
  obtain ⟨bytesFree, scratchFree⟩ := free temp env.caller.frame
  obtain ⟨v, deleted, addr, thread, liveRegs, stable⟩ :=
    retire env pc tls regs survived header temp.1.1
      (cleanup ptr array fresh u inserted bytesFree scratchFree)
  have effects := survived.after stable
  have both := pair.after space env.caller.output.1
    (env.caller.output.2.2.2.storeField 16 120 (by decide)) env.payload.2.1
    env.payload.2.2.1 env.caller.frame stable
  obtain ⟨out, test, next, fsEq, held, same⟩ := depth env addr thread liveRegs effects both alt last
  refine ⟨array, fresh, out, ⟨ptr, u, v, inserted, deleted, test⟩, space, ?_, ?_, next, fsEq, held⟩
  · rw [same]
    exact both
  rw [same]
  exact effects

end BtcLean.Impl.ISA.X86.Eval.Dup
