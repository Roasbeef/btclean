import BtcLean.Impl.ISA.X86.EvalPayloadFirst

/-!
  # Reading a zero-length token in x86-64 EvalScript

  The interpreter supplies a nonnull vector with zero capacity. A successful
  read of an empty payload fits this vector, even when the length field
  spans several bytes. The checked reader therefore needs no allocation.

  Checked claims:
  * The linked call publishes the original opcode and advances by the token's encoded size.
  * The caller recovers the null vector, its script register and its other frame fields.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err canary data stop : Word}
  {op : UInt8} {tail rest : List UInt8}

/-- At the reader's return PC the cursor has skipped the entire empty
token, including its length bytes. The temporary vector stays null. -/
theorem readZero (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (refs : References m sp) (endAt : EndAt m (regs 12) stop)
    (size : UserSpan p.readable (regs 12 + 28) 4)
    (ptr : UserSpan p.readable (regs 12) 8)
    (ex : UserSpan p.executable base body.size)
    (reader : Reader p m base sp fs data (op :: tail).length)
    (view : ScriptRange m data stop (op :: tail))
    (cursor : readLE m (sp + 184#64) 8 = data)
    (script : DisjointRead sp 1848 data (op :: tail).length)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest))
    (empty : Output.Header m (sp + 288#64) 0 0 0)
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length) :
    CheckedArrives p ⟨base + 490, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (regs 12) t.regs ∧
      Kept live low sp m t.mem ∧ t.regs 0 = 1 ∧
      readLE t.mem (sp + 180#64) 4 = word op.toNat ∧
      readLE t.mem (sp + 184#64) 8 = data + word (⟨op, []⟩ : Script.Token).byteSize ∧
      Output.Header t.mem (sp + 288#64) 0 0 0) := by
  obtain ⟨valid, rs, flags, path, child, it, dst, vec, saved, obj, area, entry, link, clear,
      hdr, frame⟩ :=
    Reader.enter (f := f) mapped access top bp refs endAt size ptr ex reader view cursor empty
  have key : Output.Outside (slots sp) 88 (sp + 288#64) 0 0 (fs + 40) 8 :=
    ⟨⟨Output.narrow reader.key.2.1 (by decide), reader.key.2.2⟩,
      safe.storeField 288 24 (by decide), fun _ _ => Nat.zero_le _⟩
  have perm : GetOp.ReaderAccess p (base + 0xd3b0) fs rs data (op :: tail).length := by
    refine ⟨reader.exec, reader.key.1, ?_, ?_, ?_⟩ <;> rw [area]
    · exact reader.read
    · simpa [slots] using reader.write.field 0 88 (by decide)
    exact ⟨env.readable, access.field 184 8 (by decide), write.field 184 8 (by decide),
      write.field 180 4 (by decide)⟩
  have payload : Output.payload (op :: tail) = [] := by rw [Output.payload, Scan.read, parse]
  have space := vectorSpace reader write script
  obtain ⟨_, t, route, _, step, ret, thread, restored, keep, holds, outcome⟩ :=
    GetOp.checked_withRoom (f := flags) (cap := 0) (buf := 0) entry
      (by rw [area, vec]; exact space) hdr (by rw [payload]; exact le_rfl)
      (by rw [area, vec]; exact key) (by rw [area, vec, child]; exact (env.caller clear).2.2)
      perm (by
        rw [vec, BitVec.add_assoc]
        exact ⟨access.field 288 24 (by decide), write.field 296 8 (by decide)⟩)
      (by rw [payload]; exact ⟨by decide, fun _ h => by cases h⟩)
      (by rw [link]; exact (ex.2 533 (by decide +kernel)).1)
  rw [area, vec] at keep
  rw [vec, payload] at holds
  rw [ReadResult, Scan.read, parse, it, dst] at outcome
  obtain ⟨ok, opcode, next⟩ := outcome
  obtain ⟨rsp, _, rbp, script, _⟩ := restored
  refine ⟨valid, t, path.trans (route.tail step), ret.trans link, thread,
    ⟨?_, rbp.trans saved, script.trans obj⟩, ?_, ok, opcode, next, holds.1⟩
  · rw [rsp, child, BitVec.sub_add_cancel]
  exact kept env.copy.depth frame (fun _ _ h => keep _ _ h.2.2)

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
