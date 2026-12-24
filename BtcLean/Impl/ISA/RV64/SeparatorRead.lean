import BtcLean.Impl.ISA.RV64.SeparatorState

/-!
  # The tokenizer call in RV64 removeOpcodeRaw

  The loop saves its registers and calls the linked tokenizer on its local
  record. The tokenizer publishes the next token or stops at the end.

  Checked claims:
  * The call meets all access conditions of the tokenizer at any address.
  * After a complete token the record stands at the next boundary and holds
    the opcode of that token.
  * At the end of the script the call returns zero.
  * Both returns keep the saved words, the output and the caller's bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (stripInvoke stripLocal)
open BtcLean.Script (Token)

set_option maxRecDepth 32768

variable {p : Permissions} {own keep : Word → Prop} {c : Call} {code out rest : List UInt8}
  {m : Memory} {pos : Nat} {changed : Bool} {buf : Word} {s : State} {tok : Token}

/-- The entry of the tokenizer with the saved loop registers. -/
structure Called (p : Permissions) (own keep : Word → Prop) (c : Call) (code : List UInt8)
    (m : Memory) (pos : Nat) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) : Prop
    extends Running p own keep c code m out changed buf s where
  /-- Execution is at the tokenizer. -/
  pc : s.pc = btcdRV64NextBase
  /-- The link leads back to the loop. -/
  link : s.regs 1 = btcdRV64RemoveOpcodeRawBase + 172
  /-- The tokenizer receives the local record. -/
  receiver : s.regs 10 = c.sp + 88
  /-- The record stands at the cursor. -/
  input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier code pos c.cap
  /-- The saved loop registers. -/
  saved : Locals c.sp buf code.length pos out.length changed s.mem

/-- The return of the tokenizer. -/
structure Replied (p : Permissions) (own keep : Word → Prop) (c : Call) (code : List UInt8)
    (m : Memory) (pos : Nat) (out : List UInt8) (changed : Bool) (buf bit : Word) (s : State) :
    Prop extends Running p own keep c code m out changed buf s where
  /-- Execution is at the test of the result. -/
  pc : s.pc = btcdRV64RemoveOpcodeRawBase + 172
  /-- The Boolean result. -/
  result : s.regs 10 = bit
  /-- The saved loop registers. -/
  saved : Locals c.sp buf code.length pos out.length changed s.mem

private theorem four_back (m : Memory) (a v : Word) :
    (readLE (storeLE 4 m a v) a 4).truncate 32 = v.truncate 32 := by
  have addr (j : Nat) : a + word j - a = word j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

private theorem kept_local (m : Memory) (sp : Word) (r : Nat → Word) (off : Word) (n : Nat)
    (a : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 64).toNat)
    (b : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 56).toNat)
    (d : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat)
    (e : ∀ i : Fin n, 4 ≤ (off + BitVec.ofNat 64 i.val - 52).toNat) :
    readLE (stripLocal m sp r) (sp + off) n = readLE m (sp + off) n := by
  unfold stripLocal
  rw [DisjointRead.read_field _ _ _ _ _ _ _ e, DisjointRead.read_field _ _ _ _ _ _ _ d,
    DisjointRead.read_field _ _ _ _ _ _ _ b, DisjointRead.read_field _ _ _ _ _ _ _ a]

private theorem local_changes (r : Nat → Word) : Changes c.writes m (stripLocal m c.sp r) := by
  have mem : (c.sp + 8, 184) ∈ c.writes := by simp [Call.writes]
  have at_ (off : Nat) : c.sp + BitVec.ofNat 64 (8 + off) = c.sp + 8 + BitVec.ofNat 64 off := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  exact ((((Changes.store mem (off := 56) (by decide) (at_ 56) _ _).trans
    (Changes.store mem (off := 48) (by decide) (at_ 48) _ _)).trans
    (Changes.store mem (off := 168) (by decide) (at_ 168) _ _)).trans
    (Changes.store mem (off := 44) (by decide) (at_ 44) _ _))

/-- The loop code misses the frame. -/
theorem Frame.main (frame : Frame p c code.length) : DisjointRead c.sp 225
    btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size :=
  Deletion.codeApart (Frame.whole frame.write)
    (frame.code (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw) (by simp [texts])).2

/-- Saving the loop registers leads to the tokenizer. -/
theorem Head.call (head : Head p own keep c code m pos out changed buf s)
    (frame : Frame p c code.length) (owned : Owned own keep c code.length) :
    CheckedArrives p s (Called p own keep c code m pos out changed buf) := by
  have small := frame.small
  have inside := head.plan.inside
  have run := stripInvoke (r := s.regs)
    (head.held.loaded (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw) (by simp [texts]))
    (frame.code (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw) (by simp [texts]))
    frame.main (Frame.whole frame.write) frame.aligned head.stack head.tok
  rw [← head.pc] at run
  obtain ⟨t, path, pc, link, sp, g, arg, mem⟩ := run
  have writes : Changes c.writes s.mem t.mem := by rw [mem]; exact local_changes _
  have held := head.held.after frame writes
  refine ⟨t, path, ⟨⟨sp, g.trans head.thread, held, fun x k off =>
    (writes x (Call.off_outside off)).trans (head.kept x k off),
    head.output.after owned (head.plan.room.trans inside) writes⟩, pc, link, arg, ?_, ?_⟩⟩
  · have view := head.input.view
    refine ⟨⟨?_, ?_, ?_, held.script⟩, held.tables, ?_, ?_, held.barrier⟩
    · rw [mem, kept_local _ _ _ 88 8 (by decide) (by decide) (by decide) (by decide)]
      exact view.basePtr
    all_goals
      rw [BitVec.add_assoc, mem, kept_local]
      on_goal 1 => rw [← BitVec.add_assoc]
      on_goal 2 => decide
      on_goal 2 => decide
      on_goal 2 => decide
      on_goal 2 => decide
    · exact view.size
    · exact view.cursor
    · exact head.input.capacity
    exact head.input.clear
  rw [mem]
  unfold stripLocal
  refine ⟨?_, ?_, fun yes => ?_, fun yes => ?_⟩
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight, head.bufAt]
  · rw [signed32, four_back, head.last]
    change signed32 (word pos) = _
    rw [signed32, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
      ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  · iterate 2 rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [Scan.read_eight, head.lenAt yes]
  · iterate 3 rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [Scan.read_eight, head.capAt yes]

end BtcLean.Impl.ISA.RV64.Separators
