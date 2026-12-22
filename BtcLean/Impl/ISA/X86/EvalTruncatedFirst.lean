import BtcLean.Impl.ISA.X86.EvalTruncatedReader

/-!
  # A truncated first push from x86-64 EvalScript entry

  Both prevector layouts reach the same reader call. The reader only
  writes its own frame and outputs, leaving the interpreter's error
  pointer, empty auxiliary stack, canary and saved registers in place.

  Checked claims:
  * A failed initial read reaches the return site with its exact failed cursor.
  * The interpreter can retire the caller's original frame without releasing storage.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Truncated

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m out : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs err canary ret data stop : Word} {op : UInt8} {tail : List UInt8}

private theorem slot (keep : Output.Preserved (slots sp) 96 (sp + 288#64) 0 0 m out)
    (off : Word) (j : Nat) (hi : off.toNat + j ≤ 1856)
    (gap : off.toNat + j ≤ 180 ∨ 192 ≤ off.toNat)
    (header : off.toNat + j ≤ 288 ∨ 312 ≤ off.toNat) :
    readLE out (sp + off) j = readLE m (sp + off) j := by
  apply keep
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ _ => Nat.zero_le _⟩
  · simpa [slots] using (belowReader sp).field off.toNat j hi
  all_goals
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num [slots]
    omega

/-- A failed first read leaves the actual cursor, invalid opcode and
null temporary header at the interpreter's failure test. -/
def ReadFailure (p : Permissions) (m : Memory) (base sp fs err ret data : Word)
    (r : Nat → Word) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = base + 533 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 1840 ∧ t.regs 0 = 0 ∧
  readLE t.mem (sp + 180#64) 4 = 0xff ∧
  readLE t.mem (sp + 184#64) 8 = data + word (failedAdvance bytes) ∧
  Output.Header t.mem (sp + 288#64) 0 0 0 ∧
  ExitFrame p t.mem base sp fs ret err r ∧ AfterRead r m t.mem sp err

/-- A truncated first token in a readable base script of at most
10,000 bytes reaches the linked failure test with its caller intact. -/
theorem first (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (readable : UserSpan p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (bad : Script.Token.read op tail = none) :
    CheckedArrives p ⟨base, r, f, m, fs⟩
      (ReadFailure p m base sp fs err ret data r (op :: tail)) := by
  obtain ⟨valid, ⟨pc, rs, flags, mem, seg⟩, init, first, saved, frame⟩ :=
    firstIteration (f := f) prog.ready prog.access prog.write prog.aligned prog.stack
      prog.version prog.arg prog.slot prog.caller prog.outputs prog.size prog.ptr prog.storage
      prog.object.1 small (by rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel])
      prog.view.live
  obtain ⟨atLoop, thread, ⟨top, bp, script⟩, refs, _, _, _, cursor, _, status,
    _, _, yes, null, alt, endAlt⟩ := first
  dsimp only at atLoop thread top bp script refs cursor status yes null alt endAlt saved frame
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
  obtain ⟨_, safe, key, _, _, link, _⟩ := prog.caller
  obtain ⟨_, t, run, addr, tls, regs, keep, no, opcode, next, item⟩ :=
    read (f := flags) code prog.access prog.write top bp refs
      (by rw [script]; exact layout.endAt view) (by rw [script]; exact prog.size)
      (by rw [script]; exact prog.ptr) fetch reader view cursor prog.script.1 safe bad null readable
  have same := slot keep
  refine ⟨valid, t, init.trans run, addr, tls, regs.2.1, no, opcode, next, item, ?_, ?_⟩
  · refine ⟨preserve run image prog.ready.exec, prog.ready.exec, prog.access, prog.write,
      prog.stack, ?_, safe, prog.outputs.2.2, fun nz => ⟨key.2.2 nz, link.2.2 nz⟩,
      (same _ _ (by decide) (by decide) (by decide)).trans status,
      (same _ _ (by decide) (by decide) (by decide)).trans yes, item.1,
      (same _ _ (by decide) (by decide) (by decide)).trans alt,
      (same _ _ (by decide) (by decide) (by decide)).trans endAlt⟩
    exact saved.after (fun _ _ _ => same _ _ (by omega) (by omega) (by omega))
      (keep _ _ ⟨h.key.2, safe.storeField 288 24 (by decide), fun _ _ => Nat.zero_le _⟩)
      (same _ _ (by decide) (by decide) (by decide))
  intro a j child parent
  exact (keep _ _ ⟨clearSlots child parent, parent.storeField 288 24 (by decide),
    fun _ _ => Nat.zero_le _⟩).trans (frame _ _ parent)

end BtcLean.Impl.ISA.X86.Eval.Truncated
