import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralCalls
import BtcLean.Impl.ISA.X86.VerifyUnlockPushCommitment

/-!
  # Publishing the locking script's literal with flags intact

  This is the in-place insertion into slot three of the actual
  four-slot array. The source allocation stays with the reader.
  The newly allocated payload becomes the comparison operand.

  Checked claims:
  * The reached copy publishes the original twenty commitment bytes.
  * The reader, saved pair, caller flags and CHECKSIG inputs survive.
  * The actual depth check returns to +723 with four occupied slots.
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

open Core.SequencePool (reader Earlier)
open StackItems (Items)
open BtcLean.Impl.ISA.EvalImages
open Eval.Payload (spareLive)

variable {items : Items} {loop ready : State} {hash : List UInt8}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The spare insertion and depth check preserve all protected
caller reads while adding the actual commitment to the stack. -/
theorem pushLiteral
    (h : LiteralReady hash (Core.SequencePool.headers 4) items loop ready)
    (earlier : Earlier live items) (depth : items.length = 3) (size : hash.length = 20) :
    ∃ placed checked, LiteralPlaced hash (Core.SequencePool.headers 4) items
      loop ready placed checked ∧ LiteralKeeps ready.mem checked.mem := by
  have layout := h.room depth size
  have start := h.via.2.2
  have atDepth : Supply ready.mem items.length := depth.symm ▸ start
  have runtime := inplace atDepth earlier (by omega) (show 20 ≤ 520 by decide)
    (show 20 ≤ 520 by decide) (show 4 ≤ 2000 by decide)
  have abi := insertionRuntime start earlier depth
  obtain ⟨pc, tls, ⟨top, bp, script⟩, _, success, opcode, _⟩ := h.via.2.1
  have run := Eval.Payload.sparePush (f := ready.flags) (fs := ready.fsBase)
    (response := respond) (fn := move)
    (token := ⟨20, hash⟩) (insertionRoom layout) top bp success h.frame.version h.active opcode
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
  have ordinary := insertionCalls layout calls
  have fresh := runtime.fresh ordinary
    (StackItems.restrictFresh space (fun _ h => h.imp_left .inl))
  obtain ⟨base, kept⟩ := insertionStack (insertionRoom layout) stack
  have pushed : LiteralPush hash (Core.SequencePool.headers 4) items ready placed :=
    ⟨ordinary, fresh, base, test, (next.moved copy).path done⟩
  obtain ⟨checked, step⟩ := pushed.check h depth size
  exact ⟨placed, checked, step, by rw [step.mem]; exact kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
