import BtcLean.Impl.ISA.RV64.MultisigAsking
import BtcLean.Impl.ISA.RV64.MultisigEmpty
import BtcLean.Impl.ISA.RV64.ScriptNumber

/-!
  # The walk of btcd's RV64 opcodeCheckMultiSig holds a pair

  With a signature that is not empty the opcode writes the slices of the pair
  and the hash type to its frame. Then it asks if an earlier pass has parsed
  the signature.

  Checked claims:
  * Every run from the loaded pair reaches one of the two places after the
    test with these words in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Seen Turn)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the test of the record. -/
structure Holding (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost i j : Nat) (rec : Word) (key sig : Item)
    (method : UInt8) (s : State) : Prop where
  /-- The place depends on byte 25 of the record. -/
  pc : s.pc = if readLE s.mem (rec + 25) 1 = 0 then btcdRV64OpCheckMultiSigBase + 1690 else
    btcdRV64OpCheckMultiSigBase + 1678
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The registers of the walk. -/
  walking : Walking sp c.vm src (word code.length) (word cap) keys sigs (word c.keys.length)
    (word c.sigs.length) (word i) (word (c.sigs.length - i)) (word (c.keys.length - j)) s.regs
  /-- The key. -/
  slice : s.regs 22 = key.ptr ∧ s.regs 23 = word key.bytes.length ∧ s.regs 13 = word key.cap
  /-- The record of the signature. -/
  record : s.regs 19 = rec
  /-- The number of used keys, with this one. -/
  used : s.regs 20 = word j
  /-- The signature without its hash type. -/
  der : s.regs 24 = sig.ptr ∧ s.regs 21 = word (sig.bytes.length - 1) ∧ s.regs 28 = word sig.cap
  /-- The hash type. -/
  kind : readLE s.mem (sp + 84) 4 = method.toBitVec.zeroExtend 64
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start keys sigs recs src cap code cost
    (holdWords c keys sigs src cap code.length i j key sig) s.mem

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost i j : Nat} {flags : Script.Flags} {script code : List UInt8}
  {start : Memory} {recs : List Word} {key sig : Item} {s : State} {method : UInt8}

/-- Four bytes hold the low half of a word. -/
private theorem read_low (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have low := readLE_store32 m a v
  have high : ((readLE (storeLE 4 m a v) a 4).truncate 32).zeroExtend 64 =
      readLE (storeLE 4 m a v) a 4 := by
    simp only [readLE]
    generalize storeLE 4 m a v = heap
    bv_decide
  rw [← high, low]

/-- A byte keeps its value. -/
private theorem wide_byte (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
  bv_decide

/-- The hash type is the last byte of the signature. -/
theorem last_byte (last : sig.bytes.getLast? = some method) :
    ∃ lt : sig.bytes.length - 1 < sig.bytes.length, sig.bytes[sig.bytes.length - 1] = method := by
  rw [List.getLast?_eq_getElem?] at last
  exact List.getElem?_eq_some_iff.mp last

/-- From the loaded pair to the end of the test. -/
theorem Loaded.hold
    (at_ : Loaded p H I sp depth c flags start keys sigs recs src cap code cost i j rec key sig s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (last : sig.bytes.getLast? = some method) :
    CheckedArrives p s (Holding p H I sp depth c flags start keys sigs recs src cap code cost i j
      rec key sig method) := by
  obtain ⟨pc, thread, walk, keyAt, record, used, size, h⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc thread walk keyAt record used size h
  have ne : sig.bytes ≠ [] := fun none => by rw [none] at last; cases last
  rw [ite_eq_right ne] at pc
  subst pc
  obtain ⟨lt, value⟩ := last_byte last
  have mem := List.mem_of_getElem? turn.record
  have t := h.tables
  have block := t.blocks rec mem
  have held := t.held i rec sig turn.record turn.sig
  have sigAt := env.sig_at turn
  have caps := sigAt.2.2
  have less : word sig.bytes.length + -1 = word (sig.bytes.length - 1) := by
    rw [show sig.bytes.length = sig.bytes.length - 1 + 1 by omega, word_pred]
    rfl
  have f := h.paused.frame
  have tail := sigAt.1.2 _ lt
  have lastFar : DisjointRead sp 520 (sig.ptr + word (sig.bytes.length - 1)) 1 := by
    have := f.held.apart (off := 0) (n := 520) (b := sig.ptr + word (sig.bytes.length - 1)) (k := 1)
      ⟨by have := (sig.ptr + word (sig.bytes.length - 1)).isLt; omega, fun i hi => by
        obtain rfl := Nat.lt_one_iff.mp hi
        rw [show sig.ptr + word (sig.bytes.length - 1) + BitVec.ofNat 64 0 = _ from
          BitVec.add_zero _]
        exact f.off _ tail.2⟩ (show 0 + 520 ≤ 648 by decide)
    simpa [word] using this
  have byte : readLE m (sig.ptr + word (sig.bytes.length - 1)) 1 =
      method.toBitVec.zeroExtend 64 := by
    rw [ScriptNumber.read_one, f.same _ tail.2, sigAt.2.1 _ lt, value]
  obtain ⟨u, path, pc1, g1, walk1, u13, u19, u20, u21, u22, u23, u24, -, u28, mem1⟩ :=
    walkHold (r := r) (env.seat f frame) walk record size block.own.read block.align
      (t.away rec mem).flip (by simpa using held.slice.1) held.slice.2.2 rfl (by rw [less])
      tail.1 lastFar byte
  rw [less] at u21 mem1
  rw [keyAt.1, keyAt.2.1, keyAt.2.2] at mem1
  have next := h.puts (q := holdWords c keys sigs src cap code.length i j key sig) frame mem1
    rfl rfl
  have flag : readLE u.mem (rec + 25) 1 = readLE m (rec + 25) 1 := by
    obtain ⟨_, spent⟩ := h.paused.puts (q := holdWords c keys sigs src cap code.length i j key sig)
      (n := 520) frame mem1 rfl (by decide) rfl
    exact spent.read (block.own.safe.field 25 1 (by decide))
      ((block.clear_low h.paused.lower (.frame (by decide))).field 25 1 (by decide))
  refine ⟨u, path, by rw [flag]; exact pc1, g1.trans thread, walk1,
    ⟨u22.trans keyAt.1, u23.trans keyAt.2.1, u13.trans keyAt.2.2⟩, u19, u20.trans used,
    ⟨u24, u21, u28⟩, ?_, next⟩
  rw [mem1]
  exact (read_low _ _ _).trans (wide_byte _)

end BtcLean.Impl.ISA.RV64.Multisig
