import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashFrame

/-!
  # Calling the SHA constructor with the immediate digest still empty

  The returned allocator state has a clear direction flag. REP
  STOSQ clears 13 words of private context before the linked CALL.
  The previous key slot and original script register survive.

  Checked claims:
  * The constructor sees the original third slot and the empty output vector.
  * The checked clear and CALL retain the complete digest frame.
  * Both hash images, allocator and initial words remain mapped.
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

open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.EvalImages

variable {items : Items} {req out last ctor : State}

/-- The checked constructor entry keeps the caller's occupied
slots, digest space and initial vectors on one allocation path. -/
structure Invoked (items : Items) (v last ctor : State) : Prop where
  /-- The operator new request and response lead to the actual clear. -/
  via : ∃ req out, Allocated items v req out last
  /-- The clear and direct CALL push EvalScript +9555. -/
  path : Eval.Hash.Constructor permissions 0 sp last ctor
  /-- The six routines, constants and two heap services remain loaded. -/
  images : Images ctor.mem
  /-- The original FS base selects the guard. -/
  tls : ctor.fsBase = 0x6000
  /-- R13 still selects the key copy. -/
  slot : ctor.regs 13 = Core.SequencePool.headers 4 + 48
  /-- The original locking script register remains available. -/
  script : ctor.regs 12 = v.regs 12
  /-- The constructor can write all 104 bytes. -/
  write : UserSpan permissions.writable (sp + 1488#64) 104
  /-- The complete context contains thirteen zero words. -/
  zero : ∀ i : Nat, i < 13 → readLE ctor.mem (sp + 1488#64 + word (8 * i)) 8 = 0
  /-- The pending output vector has the expected start and limit. -/
  result : Output.Header ctor.mem (sp + 960#64) (reader 20) (reader 20 + 20) (reader 20 + 20)
  /-- The result bytes remain zero before hashing. -/
  bytes : ∀ i : Nat, i < 20 → ctor.mem (reader 20 + word i) = 0
  /-- The counter and resolved transfer are unchanged. -/
  supply : Supply ctor.mem 3

/-- The allocation response supplies a clear direction flag and
the embedded caller clears the SHA object before invoking its constructor. -/
theorem Allocated.invoke (h : Allocated items v req out last) (images : Images v.mem)
    (supply : Supply v.mem 3) : ∃ ctor, Invoked items v last ctor := by
  have onAlloc := images.path h.request.path
  have state := supply.path h.request.path
  rw [← h.mem] at onAlloc state
  have entry := onAlloc.path h.ready.path
  have ctx : UserSpan permissions.writable (last.regs 7) 104 := by
    rw [h.ready.dst]
    exact writable (by decide) (by decide)
  obtain ⟨ctor, path⟩ := Eval.Hash.Ready.constructor (bias := 0) h.ready entry.code
    (executable (by decide) (by decide +kernel)) entry.text.shaCtor
    (executable (by decide) (by decide +kernel)) h.top (direction h.request h.reply h.ready)
    ctx h.request.aligned h.request.read (writable (by decide) (by decide))
  obtain ⟨result, bytes⟩ := digestAtConstructor (digestSpaceOnly h.space) h.ready path
  rw [h.ready.dst] at ctx
  exact ⟨ctor, ⟨req, out, h⟩, path, entry.path path.path, path.tls.trans h.tls,
    path.regs.2.2.trans h.slot, path.regs.2.1.trans h.script, ctx, path.zeros ctx,
    result, bytes, (state.path h.ready.path).path path.path⟩

/-- Constructor and writer setup affect only ranges permitted by
the digest frame, starting at the selected OP_HASH160 handler. -/
theorem Invoked.frame (h : Invoked items v last ctor) {call : State}
    (keep : ShaFrame ctor.mem call.mem) : DigestFrame v.mem call.mem := by
  obtain ⟨req, out, allocated⟩ := h.via
  exact digestFrame allocated.request allocated.mem allocated.ready h.path keep

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
