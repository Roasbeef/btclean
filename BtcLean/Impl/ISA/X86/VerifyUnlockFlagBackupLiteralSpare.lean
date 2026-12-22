import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralRead
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralPush

/-!
  # Keeping the backup during the fourth stack insertion

  The interpreter has a spare slot. The resolved allocation
  updates the private counter to four, writing only its own
  word. The subsequent bulk transfer uses the same live set.

  Checked claims:
  * The four-slot layout satisfies the checked spare insertion inputs.
  * The reached new and memmove requests protect the saved interval.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open StackItems (Items withRegion)
open Core.SequencePool (reader Earlier)
open BtcLean.Impl.ISA.EvalImages
open Eval.Payload (SpareInputs SpareRuntime spareLive)

variable {items : Items} {loop ready : State} {hash : List UInt8}

/-- Insertion keeps the reader, all earlier data and the entire
saved P2SH region through both external calls. -/
abbrev insertionLive (items : Items) := withRegion (pushLive items) vector 4096

/-- The pre-existing spare slot is below the reserved stack.
All previous input fields and spans remain available. -/
theorem insertionRoom {m : Memory}
    (h : SpareInputs permissions (pushLive items) m 0 sp (sp + 1984#64)
      (Core.SequencePool.headers 4) (reader 20) 3 4 20 hash) :
    SpareInputs permissions (insertionLive items) m 0 sp (sp + 1984#64)
      (Core.SequencePool.headers 4) (reader 20) 3 4 20 hash := by
  have add (x : Word) (prior : pushLive items x) : insertionLive items x := .inl prior
  exact ⟨h.image, h.exec, h.text.mono add, h.alloc, h.newExec,
    ⟨h.frame.1, h.frame.2.1, h.frame.2.2.mono add⟩,
    ⟨h.link.1, h.link.2.1, h.link.2.2.1.mono add, h.link.2.2.2⟩,
    ⟨h.object.1, h.object.2.1, h.object.2.2.1.mono add, h.object.2.2.2⟩,
    h.arg, h.minimal, h.alt, h.head, StackItems.extendFresh h.storage
      (separate (by decide) (by decide) (by decide)), h.depth, h.room, h.reader, h.size,
    h.source.1, h.source.2.1.mono add, h.source.2.2⟩

private theorem extra (items : Items) :
    Extended (spareLive (pushLive items) (Core.SequencePool.headers 4) 4)
      (spareLive (insertionLive items) (Core.SequencePool.headers 4) 4) :=
  Extended.region (keep := pushLive items) (more := insertionLive items)
    (fun _ h => h) (Core.SequencePool.headers 4) 96

private theorem stays {keep more : Word → Prop} (h : Extended keep more)
    (res : GetOp.Resumes keep s (give s 3)) : GetOp.Resumes more s (give s 3) := by
  refine ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, ?_⟩
  intro x hx
  rcases h x hx with old | saved
  · exact res.2.2.2.2 x old
  apply ite_eq_right
  intro write
  have upper := (Core.SequencePool.region (pointer := vector) (n := 4096)
    (by decide) saved).2
  have lower := (Core.SequencePool.region (pointer := tag) (n := 8) (by decide) write).1
  exact (not_le_of_gt (lt_of_lt_of_le upper (by decide))) lower

/-- The fourth payload and its resolved copy are available at the
reached requests while preserving the entire reserved interval. -/
theorem insertionRuntime (supply : Supply ready.mem 3)
    (earlier : Earlier live items) (depth : items.length = 3) :
    SpareRuntime permissions (insertionLive items) respond 0 move sp
      (Core.SequencePool.headers 4) 4 20 ready.mem ready := by
  have atDepth : Supply ready.mem items.length := depth.symm ▸ supply
  have runtime := (inplace atDepth earlier (by omega) (show 20 ≤ 520 by decide)
    (show 20 ≤ 520 by decide) (show 4 ≤ 2000 by decide)).1
  constructor
  · intro request trace pc mapped ex top align ret arg
    obtain ⟨t, reply, kept, alloc⟩ := runtime.1 request trace pc mapped ex top align ret arg
    rw [payloadAt pc top ret (.inr rfl) (supply.path trace).1, Option.some.injEq] at reply
    subst t
    exact ⟨_, payloadAt pc top ret (.inr rfl) (supply.path trace).1, stays (extra items) kept,
      (extra items).alloc alloc (by change (Core.SequencePool.payload 3).toNat + 20 ≤ _; decide)⟩
  intro bulk
  obtain ⟨loader, text, slot, gap, _⟩ := runtime.2 bulk
  exact ⟨loader, text.mono (fun _ h => .inl h), slot.mono (fun _ h => .inl h), gap,
    library _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
