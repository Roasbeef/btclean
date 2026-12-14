import BtcLean.Impl.ISA.X86.EvalDupDone

/-!
  # The linked x86-64 read after OP_DUP

  The live cursor after OP_DUP selects the back edge. The position
  store precedes the next checked GetScriptOp call, which can still
  use the nil reader vector.

  Checked claims:
  * The end pointer and a nonempty unread suffix suffice to reach
    +533 with the next width-one opcode and cursor advanced.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Copy (NopWrites)

set_option maxRecDepth 65536

variable {p : Permissions} {m out : Memory} {r : Nat → Word}
  {base sp fs err ret data stop : Word} {s t u : State} {tail : List UInt8}

/-- The loop increments the position before reading another width-one
opcode. The reader preserves the empty vector and advances the cursor. -/
theorem Dup.Done.readNext {op : UInt8}
    (done : Dup.Done p base sp fs err ret data stop r s)
    (layout : EndAt s.mem (r 6) stop) (obj : DisjointRead sp 1848 (r 6) 32)
    (size : UserSpan p.readable (r 6 + 28) 4) (ptr : UserSpan p.readable (r 6) 8)
    (reader : Reader p s.mem base sp fs data (op :: tail).length)
    (view : ScriptRange s.mem data stop (op :: tail))
    (gap : DisjointRead sp 1848 data (op :: tail).length)
    (kind : op = 0 ∨ 78 < op.toNat) :
    CheckedArrives p s (ReadOne base sp fs (r 6) data op (increment s.mem sp)) := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := s
  obtain ⟨addr, tls, ⟨top, bp, script⟩, frame, fields, cursor, last, _, _, _, empty⟩ := done
  dsimp only at addr tls top bp script frame fields cursor last empty reader layout view
  subst pc seg
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← body_eq] at code ex
  have continuing : (readLE heap (sp + 184#64) 8).toNat <
      (readLE heap (sp + 144#64) 8).toNat := by rw [cursor, last]; exact view.live
  obtain ⟨initial, ⟨pc, rs, fl, mem, seg⟩, step, next, same, thread, keep⟩ :=
    advance (f := flags) (fs := fs) code bp frame.access frame.write
      (frame.exec.2 8080 (by decide +kernel)).1 ex
  dsimp only at next same thread keep
  rw [ite_eq_left continuing] at next
  subst pc mem seg
  have pos : Framed heap (increment heap sp) sp 1848 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have cur : readLE (increment heap sp) (sp + 184#64) 8 = data := by
    simp (disch := decide) only [increment, DisjointRead.read_field, cursor]
  have reader' := {reader with code := preserve step reader.code reader.exec}
  have refs : References (increment heap sp) sp := by
    simp (disch := decide) only [References, increment, DisjointRead.read_field]
    exact fields.1
  have hdr : Output.Header (increment heap sp) (sp + 288#64) 0 0 0 := by
    simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] at empty ⊢
    simp (disch := decide) only [increment, DisjointRead.read_field]
    exact empty
  have atObj := (keep 12 (by decide)).trans script
  obtain ⟨_, t, run, result⟩ :=
    readOne (fs := fs) (f := fl) (preserve step code ex) frame.access frame.write
      ((keep 4 (by decide)).trans top) ((keep 5 (by decide)).trans bp) refs
      (by rw [atObj]; exact layout.after pos obj) (by rw [atObj]; exact size)
      (by rw [atObj]; exact ptr) ex reader' (view.after fun _ => pos.byte gap) cur kind hdr
  rw [atObj] at result
  exact ⟨initial, t, step.trans run, result⟩

end BtcLean.Impl.ISA.X86.Eval
