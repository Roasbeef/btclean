import BtcLean.Impl.ISA.RV64.EvalProgram

/-!
  # RV64 token reads after a prefix

  Later iterations need the end pointer reconstructed from the
  original prevector. The byte comes from the remaining script.
  Its offset can differ from both loop counters.

  Checked claims:
  * Reads outside the two frames and initialization stores retain
    the original script and header.
  * At any such cursor the linked reader consumes OP_0 or a byte
    above OP_PUSHDATA4 and preserves the position and count.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r : Nat → Word}
  {m heap saved : Memory} {p : Permissions} {i pos count : Nat}
  {op : UInt8} {bytes tail : List UInt8} {t : State}

private theorem originalScript (prog : Program p m base sp guard canary r data stop bytes)
    (frame : AfterRead r m heap sp) : ScriptRange heap data stop bytes := by
  apply prog.view.after
  intro j hj
  have fits : j + 1 ≤ bytes.length := by omega
  have same := (frame _ _ (prog.reader.script.1.field j 1 fits)
    (prog.script.1.field j 1 fits)).trans (pending_read m (prog.script.2.field j 1 fits))
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

private theorem originalStorage (prog : Program p m base sp guard canary r data stop bytes)
    (frame : AfterRead r m heap sp) (apart : DisjointRead (sp + -112) 112 (r 11) 32) :
    Storage heap (r 11) data bytes.length := by
  have same (j k : Nat) (fits : j + k ≤ 32) :
      readLE heap (r 11 + word j) k = readLE m (r 11 + word j) k :=
    (frame _ _ (apart.field j k fits) (prog.object.1.field j k fits)).trans
      (pending_read m (prog.object.2.field j k fits))
  have ptr : readLE heap (r 11) 8 = readLE m (r 11) 8 := by
    simpa [word] using same 0 8 (by decide)
  unfold Storage
  erw [ptr, same 28 4 (by decide)]
  exact prog.storage

/-- The remaining script at any nonempty cursor supplies the linked
reader's bytes, end pointer, protected frame and saved guard. -/
theorem readerAt (prog : Program p m base sp guard canary r data stop bytes)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length)
    (run : CheckedTrace p ⟨base, r, m⟩ t)
    (frame : AfterRead r m t.mem sp) (exit : ExitFrame p saved t.mem base sp guard canary r)
    (suffix : bytes.drop i = op :: tail) :
    Reader p t.mem base sp guard (data + word i) (op :: tail).length ∧
      EndAt t.mem (r 11) stop ∧ ScriptRange t.mem (data + word i) stop (op :: tail) := by
  have len := congrArg List.length suffix
  rw [List.length_drop, List.length_cons] at len
  have fit : i + (op :: tail).length ≤ bytes.length := by simp only [List.length_cons]; omega
  have view := originalScript prog frame
  have atEnd := (originalStorage prog frame apart).endAt view
  have rest := view.drop (k := i) (by omega)
  rw [suffix] at rest
  have h := prog.reader
  have reader : Reader p t.mem base sp guard (data + word i) (op :: tail).length :=
    ⟨run.mapped h.code h.exec.2, h.exec, h.safe,
      clearSlots (h.script.1.field _ _ fit) (prog.script.1.field _ _ fit),
      ⟨Nat.mod_one _, readable.field i 1 (by omega)⟩, h.read, h.write,
      ⟨h.cell.1, exit.check.2.1, h.cell.2.2⟩, h.key⟩
  exact ⟨reader, atEnd, rest⟩

/-- From the interpreter entry trace and a cursor at byte i, the next
reader call loads the original script byte, updates the cursor and
preserves the counts and the caller's frame. -/
theorem readAt (prog : Program p m base sp guard canary r data stop bytes)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length)
    (run : CheckedTrace p ⟨base, r, m⟩ t)
    (waiting : Waiting base sp (data + word i) stop pos count r t)
    (frame : AfterRead r m t.mem sp) (exit : ExitFrame p saved t.mem base sp guard canary r)
    (suffix : bytes.drop i = op :: tail) (kind : op = 0 ∨ 78 < op.toNat) :
    CheckedArrives p t (fun u =>
      DecodedAt base sp (data + word i) stop pos count op r u ∧
      AfterRead r m u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨reader, atEnd, rest⟩ := readerAt prog apart readable run frame exit suffix
  exact readToken waiting frame exit prog.write prog.size prog.ptr reader atEnd rest kind

end BtcLean.Impl.ISA.RV64.Eval
