import BtcLean.Impl.ISA.RV64.ExecuteParseSlice
import BtcLean.Impl.ISA.RV64.MultisigCode
import BtcLean.Impl.ISA.RV64.MultisigWalked

/-!
  # The script code of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * The opcode starts with the script after the last executed
    OP_CODESEPARATOR.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp keys sigs : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e : Nat} {flags : Script.Flags}
  {script : List UInt8} {start : Memory} {s : State} {recs : List Word}

/-- The opcode computes the script code. -/
theorem Popped.load {spent : Nat} (at_ : Popped p H I sp depth c flags start keys sigs spent recs s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) :
    CheckedArrives p s fun t => ∃ src cap, t.pc = btcdRV64OpCheckMultiSigBase + 1344 ∧
      (t.regs 2 = sp ∧ t.regs 27 = c.thread ∧ t.regs 10 = c.vm) ∧ t.regs 7 = 24 ∧
      (t.regs 5 = src ∧ t.regs 6 = word (script.drop cur.sep).length ∧ t.regs 8 = word cap) ∧
      Walked p H I sp depth c flags start keys sigs recs src cap (script.drop cur.sep) spent
        (poppedWords c keys sigs) t.mem := by
  obtain ⟨pc, ⟨stack, thread, self⟩, paused, tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread self paused tables
  subst pc
  have f := paused.frame
  have fixed2 := env.fixed.2.1
  have early (off : Nat) (fits : off + 8 ≤ 72) : readLE m (c.vm + 304 + BitVec.ofNat 64 off) 8 =
      readLE start (c.vm + 304 + BitVec.ofNat 64 off) 8 := f.read (fixed2.field off 8 fits)
  have fits := frame.fits
  obtain ⟨span, one, two, three⟩ := env.record
  have own := span.mono fun _ h => h.2
  have row : cur.table + 24 * word cur.index = cur.record := by
    rw [SigParse.Cursor.record, BitVec.mul_comm]
  have head (off : Nat) (inner : off + 8 ≤ 296) :
      readLE m (c.vm + BitVec.ofNat 64 off) 8 = readLE start (c.vm + BitVec.ofNat 64 off) 8 :=
    f.read (env.fixed.1.field off 8 inner)
  have small := frame.small
  have count := word_nat (n := cur.count) (by have := fits.inside; omega)
  have sepNat := word_nat (n := cur.sep) (by have := fits.cut; omega)
  have capNat := word_nat (n := cur.cap) (by have := fits.room; omega)
  have sizeNat := word_nat (n := script.length) (by omega)
  obtain ⟨t, path, pc1, sp1, g1, t5, t6, t8, t10, t7, mem1⟩ :=
    loadScript (r := r) (env.seat f frame) stack self
      ((head 136 (by decide)).trans env.scripts.2) ((head 152 (by decide)).trans env.place.1)
      ((head 128 (by decide)).trans env.scripts.1) ((head 168 (by decide)).trans env.place.2)
      (by rw [count, word_nat (by have := fits.inside; omega)]; exact fits.inside.1) row
      (span.mono fun _ h => h.1) fits.aligned
      ((by simpa using f.read (own.field 0 8 (by decide)) :
        readLE m cur.record 8 = readLE start cur.record 8).trans one)
      ((f.read (own.field 8 8 (by decide))).trans two)
      ((f.read (own.field 16 8 (by decide))).trans three)
      (by rw [sepNat, sizeNat]; exact fits.cut)
  have rest : (script.drop cur.sep).length = script.length - cur.sep := List.length_drop
  have cut := fits.cut
  have cap := fits.room
  refine ⟨t, path, t.regs 5, cur.cap - cur.sep, pc1, ⟨sp1, g1.trans thread, t10⟩, t7,
    ⟨rfl, ?_, ?_⟩, mem1 ▸ paused, mem1 ▸ tables, ?_⟩
  · rw [t6, rest, word, word, word, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) cut]
  · rw [t8, word, word, word, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  rw [Execute.slice_start (by omega) (by omega)] at t5
  rw [mem1]
  have slice : Span (fun x => p.readable x ∧ I x) (t.regs 5) (script.length - cur.sep) ∧
      Deletion.Stored (t.regs 5) (script.drop cur.sep) m := by
    by_cases end_ : cur.sep = cur.cap
    · have none : script.length - cur.sep = 0 := by omega
      refine ⟨by rw [none]; exact ⟨(t.regs 5).isLt.le, fun j no => absurd no (Nat.not_lt_zero _)⟩,
        fun j no => ?_⟩
      omega
    have differ : word cur.sep ≠ word cur.cap := fun eq => end_ (by
      have := congrArg BitVec.toNat eq
      omega)
    rw [ite_eq_right differ] at t5
    rw [t5]
    have inner := env.code.1.field cur.sep (script.length - cur.sep) (by omega)
    refine ⟨inner, fun j hj => ?_⟩
    rw [rest] at hj
    refine (f.same _ (inner.2 j hj).2).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (env.code.2 _ (by omega)).trans (by simp)
  refine ⟨?_, slice.2, fun rec one => ?_, by omega, by omega⟩
  · rw [rest]
    exact Source.input f (slice.1.mono fun _ h => h.1) (slice.1.mono fun _ h => h.2)
  rw [rest]
  exact fun j hj => (tables.blocks rec one).own.apart _ (slice.1.2 j hj).2

end BtcLean.Impl.ISA.RV64.Multisig
