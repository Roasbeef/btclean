import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupShaCall

/-!
  # The checked SHA constructor RET and Write CALL

  The constructor reads the eight initial words from the pinned
  image. The following caller computes the source and length from
  the third stack slot, using the active key after the RET.

  Checked claims:
  * The linked constructor returns with its initialized object and guard.
  * The next CALL passes the third slot's exact byte range to Write.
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

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open Eval.Hash (InitialAt invokeWrite writeCode_eq)

variable {items : StackItems.Items} {last ctor back : State} {key : List UInt8} {fresh : Word}

/-- The linked constructor executes through the RET to +9555
using the SHA constants still mapped by this caller. -/
theorem Invoked.construct (h : Invoked items v last ctor) : ∃ back, Constructed ctor back := by
  have step := h.path
  have ex := step.exec
  rw [step.pc] at ex
  have pc : ctor.pc = coreAMD64Sha256CtorBase + 0 := step.pc
  have run := Eval.Hash.returns_ctor (r := ctor.regs) (f := ctor.flags) (fs := ctor.fsBase)
    (ret := coreAMD64EvalScriptBase + 9555)
    h.images.text.shaCtor ex step.top step.arg h.images.sha (readable (by decide)) h.write
    (writable (by decide) (by decide)) (readable (by decide)) step.read
    (readable (by rw [h.tls]; decide)) step.link step.user
    (separate (by decide) (by decide) (by decide))
    (by rw [h.tls]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [h.tls]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [← pc] at run
  obtain ⟨before, back, path, ret, endAt, link, tls, top, bp, saved, obj, slot, _, _, df,
    mem⟩ := run
  rw [h.tls] at mem
  refine ⟨back, ⟨before, path, ret, endAt⟩, link, tls.trans h.tls,
    top.trans (BitVec.sub_add_cancel ..), bp.trans step.regs.1, saved.trans step.saved,
    obj, slot, ?_, mem, ?_⟩
  · unfold State.directionFlag dfSlot
    rw [df]
    exact step.direction
  rw [mem]
  exact Eval.Hash.initialAt ..

private theorem push {m : Memory} {a : Word} (h : InitialAt m (sp + 1488#64)) :
    InitialAt (Btcd.RiscV.storeLE 8 m (sp - 8) a) (sp + 1488#64) := by
  have gap := (Eval.Payload.spareLink sp).field 1488 104 (by decide)
  have same (i : Word) (hi : i.toNat + 8 ≤ 104) :
      DisjointRead (sp - 8) 8 (sp + 1488#64 + i) 8 := by simpa using gap.field i.toNat 8 hi
  unfold InitialAt
  rw [(same 0#64 (by decide)).read_store, (same 8#64 (by decide)).read_store,
    (same 16#64 (by decide)).read_store, (same 24#64 (by decide)).read_store,
    (same 96#64 (by decide)).read_store]
  exact h

/-- The 19-byte continuation reads the occupied key slot and
pushes +9574 before entering the mapped writer. -/
theorem Invoked.writeAt (h : Invoked items v last ctor)
    (done : Constructed ctor back) (input : ShaInput permissions sp (reader 20) fresh key back) :
    ∃ dst, WriteAt fresh key back dst := by
  have exec : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := Eval.preserve done.trace h.images.code exec
  have mapped := region_mapped image 9555 19
  have ex := region_span exec (by decide +kernel : 9555 + 19 ≤ coreAMD64EvalScript.size)
  rw [← writeCode_eq] at mapped ex
  obtain ⟨_, pc, tls, top, bp, saved, _, slot, clear, _, state⟩ := done
  have check := invokeWrite (r := back.regs) (f := back.flags) (fs := back.fsBase)
    (key := key) mapped ex top saved input.slot input.source.1
    (writable (by decide) (by decide)) (by decide)
  rw [← show back.pc = coreAMD64EvalScriptBase + 9555#64 + 0 from pc] at check
  obtain ⟨_, dst, run, target, fs, stack, arg, src, len, obj, base, script, keySlot, df, out⟩ :=
    check
  refine ⟨dst, run, target, fs.trans tls, stack, base.trans bp, obj.trans saved, ⟨script, keySlot⟩,
    ?_, arg, src, len, out, ?_, ?_⟩
  · unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  · rw [out]
    exact Scan.read_eight ..
  rw [out]
  exact push state

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
