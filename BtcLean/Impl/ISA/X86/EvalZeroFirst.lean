import BtcLean.Impl.ISA.X86.EvalZeroReader
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFrame

/-!
  # The first zero-length read from x86-64 EvalScript entry

  The interpreter initializes its frame and empty temporary vector before
  calling the linked reader. Its original stack object remains unallocated
  until the copy helper inserts the first item.

  Checked claims:
  * The reader returns to the active branch with the original opcode and advanced cursor.
  * The stack, null reader header, caller saves and zero operation count survive the call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r : Nat → Word} {base sp low fs err canary ret data stop : Word}
  {op : UInt8} {tail rest : List UInt8}

/-- When the first token has no payload, the reader returns its actual
opcode and byte count with the original caller and both headers intact. -/
theorem firstZero (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0)
    (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest)) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
      Frame p live r m low sp fs err ret stop t.mem ∧
      Output.Header t.mem (r 7) 0 0 0 ∧ Output.Header t.mem (sp + 288#64) 0 0 0 ∧
      t.regs 0 = 1 ∧ (readLE t.mem (sp + 112#64) 4).truncate 32 = -1 ∧
      readLE t.mem (sp + 180#64) 4 = word op.toNat ∧
      readLE t.mem (sp + 184#64) 8 = data + word (⟨op, []⟩ : Script.Token).byteSize) := by
  obtain ⟨valid, ⟨pc, rs, flags, mem, seg⟩, init, first, count, _, saved, frame⟩ :=
    firstIterationCounters (f := f) prog.ready prog.access prog.write prog.aligned prog.stack
      prog.version prog.arg prog.slot prog.caller prog.outputs prog.size prog.ptr prog.storage
      prog.object.1 small (by rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel])
      prog.view.live
  obtain ⟨atLoop, thread, ⟨top, bp, script⟩, refs, depth, active, minimal, cursor, last, slot,
    stack, ver, yes, null, alt, endAlt⟩ := first
  dsimp only at atLoop thread top bp script refs depth active minimal cursor last slot stack ver
  dsimp only at yes null alt endAlt count saved frame
  subst pc seg
  have view := prog.view.after (scriptAfter frame prog.script.1 prog.script.2)
  have layout := storageAfter frame prog.object.1 prog.object.2 prog.storage
  have image := preserve init prog.ready.text prog.ready.exec
  have code := region_mapped image 0 2048
  have fetch := region_span prog.ready.exec
    (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code fetch
  have h := prog.reader
  have reader : Reader p mem base sp fs data (op :: tail).length :=
    ⟨preserve init h.code h.exec, h.exec, h.safe, h.script, h.byte, h.read, h.write, h.key⟩
  have safe := prog.caller.2.1
  have child := env.after init ((frame _ _ safe).trans (pending_read m prog.caller.2.2.1))
  obtain ⟨_, t, run, addr, tls, regs, keep, ok, opcode, next, item⟩ :=
    readZero (f := flags) code prog.access prog.write top bp refs
      (by rw [script]; exact layout.endAt view) (by rw [script]; exact prog.size)
      (by rw [script]; exact prog.ptr) fetch reader view cursor prog.script.1 safe parse null child
  rw [script] at regs
  have same := keep.slot env.reserved env.copy.depth
  have key := env.copy.key
  have main := env.copy.output
  have outside := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
  refine ⟨valid, t, init.trans run, addr, tls, regs, ?_, ?_, item, ok, ?_, opcode, next⟩
  · refine ⟨saved.after (fun _ _ _ => same _ _ (by omega) (by omega) (by omega))
        (keep.external key.1 key.2.2.2.1 safe) (same _ _ (by decide) (by decide) (by decide)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := decide) only [References, same]
      exact refs
    · rw [same _ _ (by decide) (by decide) (by decide), depth]
    · rw [same _ _ (by decide) (by decide) (by decide), count]
    · rw [same _ _ (by decide) (by decide) (by decide), minimal, off]
    · exact (same _ _ (by decide) (by decide) (by decide)).trans last
    · exact (same _ _ (by decide) (by decide) (by decide)).trans slot
    · exact (same _ _ (by decide) (by decide) (by decide)).trans stack
    · rw [same _ _ (by decide) (by decide) (by decide), ver]
    · exact (same _ _ (by decide) (by decide) (by decide)).trans yes
    · exact (same _ _ (by decide) (by decide) (by decide)).trans alt
    · exact (same _ _ (by decide) (by decide) (by decide)).trans endAlt
    · intro a n region gap
      exact (keep.external region.1 region.2.1 gap).trans (frame a n gap)
    exact fun img exec _ => preserve (init.trans run) img exec
  · apply empty.after
    intro i hi
    have gap := outside.field i 8 hi
    exact (keep.external (main.1.field i 8 hi) (main.2.2.2.field i 8 hi) gap).trans
      ((frame _ _ gap).trans (pending_read m (apart.field i 8 hi)))
  rw [same _ _ (by decide) (by decide) (by decide), active]

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
