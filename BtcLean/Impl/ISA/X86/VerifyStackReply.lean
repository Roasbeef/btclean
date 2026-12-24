import BtcLean.Impl.ISA.X86.VerifyStackCheckSig
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanData

/-!
  # The x86-64 interpreter when EvalChecksig returns a decision

  EvalChecksig has compared the signature and stored one byte. This module
  states what the interpreter may rely on after the return, and collects the
  linked data for the rest of the opcode.

  Checked claims:
  * Only scratch memory, the operation count and the decision have changed.
  * Every linked image and constant above the stack still has its contents.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers Earlier reader)
open VerifyWitness (low)
open KeyHash (flagMemory flagRegisters booleanData)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m heap : Memory} {empty : Bool} {s c z w : State} {a : Word}
  {capacity next k : Nat} {ok : Bool}

/-- The lowest stack byte that EvalChecksig may write. -/
def helperLow : Word := sp - 65760#64

/-- The number of bytes from there to the interpreter's frame. -/
def helperSize : Nat := (sp - helperLow).toNat

/-- From the opcode's dispatch to the reply, every read below the helper's
heap blocks keeps its value. The exceptions are the helper's stack, the
status word and three slots of the interpreter's frame. -/
def ReplyReads (m heap : Memory) : Prop :=
  ∀ a k, a.toNat + k ≤ 0x4500000 → DisjointRead helperLow helperSize a k →
    DisjointRead (registers 9) 4 a k → DisjointRead (sp + 56) 8 a k →
    DisjointRead (sp + 100) 4 a k → DisjointRead (sp + 178) 1 a k → readLE heap a k = readLE m a k

/-- The state `w` after the helper has returned with its decision. The state
`c` is the one after the opcode was read. -/
structure Reply (ok : Bool) (c w : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : w.pc = coreAMD64EvalScriptBase + 13704
  /-- The helper let the operation continue. -/
  success : (w.regs 0).truncate 8 = 1
  /-- The interpreter can read the decision from its own frame. -/
  byte : readLE w.mem (sp + 178) 1 = if ok then 1 else 0
  /-- The four stack arguments are still in place. -/
  top : w.regs 4 = sp - 32
  /-- The interpreter's frame and script object are in their registers. -/
  frame : w.regs 5 = sp + 1840 ∧ w.regs 12 = registers 6
  /-- The thread base is unchanged. -/
  tls : w.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : w.directionFlag = false
  /-- All other memory is intact. -/
  reads : ReplyReads c.mem w.mem

/-- Bytes that agree one by one give the same image. -/
theorem mapped_of_reads {heap : Memory} {code : Array (BitVec 8)} (old : Mapped a code m)
    (same : ∀ i < code.size, readLE heap (a + word i) 1 = readLE m (a + word i) 1) :
    Mapped a code heap := by
  intro i hi
  have eq := same i hi
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  exact (by simpa [BitVec.zeroExtend, BitVec.truncate, word] using
    congrArg (BitVec.truncate 8) eq : heap (a + BitVec.ofNat 64 i) = _).trans (old i hi)

private theorem loaded (m : Memory) (empty : Bool)
    (hi : 0x50000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000) :
    readLE (flagMemory m empty sig pk) a k =
      readLE (memory (supplied := ⟨Core.SequenceWitness.install m empty⟩) pk) a k :=
  Core.SplitScript.frame (memory (supplied := ⟨Core.SequenceWitness.install m empty⟩) pk) sig a k
    (Core.SplitScript.apart ⟨by omega, .inr (by omega)⟩)

/-- The constants for both decisions are in the caller's memory. -/
theorem constants (m : Memory) (empty : Bool) (small : pk.length ≤ 10000) :
    KeyHash.BooleanData (flagMemory m empty sig pk) := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨⟨⟨yes, data⟩, no, _⟩, _⟩ := booleanData small
  refine ⟨⟨?_, ?_⟩, ?_, by simp⟩
  · simp (disch := decide) only [Core.Output.Header, loaded]
    exact yes
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    have eq := loaded (sig := sig) (pk := pk) (a := truthByte + word 0) (k := 1) m empty (by decide)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    exact (by simpa [BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq :
        flagMemory m empty sig pk (truthByte + word 0) = _).trans (data _ hi)
  simp (disch := decide) only [Core.Output.Header, loaded]
  exact no

/-- A slot of the interpreter's frame outside the three exceptions. -/
theorem ReplyReads.slot (h : ReplyReads m heap) (off : Word) (n : Nat) (fit : off.toNat + n ≤ 2640)
    (one : off.toNat + n ≤ 56 ∨ 64 ≤ off.toNat) (two : off.toNat + n ≤ 100 ∨ 104 ≤ off.toNat)
    (three : off.toNat + n ≤ 178 ∨ 179 ≤ off.toNat) :
    readLE heap (sp + off) n = readLE m (sp + off) n := by
  have base : sp.toNat = 0x275c0 := rfl
  have loc : (sp + off).toNat = sp.toNat + off.toNat := by
    rw [BitVec.toNat_add]
    omega
  have first : (sp + 56).toNat = sp.toNat + 56 := rfl
  have second : (sp + 100).toNat = sp.toNat + 100 := rfl
  have third : (sp + 178).toNat = sp.toNat + 178 := rfl
  have low : helperLow.toNat + helperSize = sp.toNat := by decide
  have err : (registers 9).toNat + 4 ≤ sp.toNat := by decide
  exact h _ _ (by omega) (separate (by decide) (by omega) (by omega))
    (separate (by decide) (by omega) (by omega)) (separate (by decide) (by omega) (by omega))
    (separate (by decide) (by omega) (by omega)) (separate (by decide) (by omega) (by omega))

/-- Everything above the stack page and below the reader buffers is intact. -/
theorem ReplyReads.above (h : ReplyReads m heap) (lo : 0x50000 ≤ a.toNat)
    (hi : a.toNat + k ≤ 0x4500000) :
    readLE heap a k = readLE m a k := by
  have gap {b : Word} {n : Nat} (low : b.toNat + n ≤ 0x50000) : DisjointRead b n a k :=
    separate (by omega) (by omega) (.inl (low.trans lo))
  exact h a k hi (gap (by decide)) (gap (by decide)) (gap (by decide)) (gap (by decide))
    (gap (by decide))

/-- The linked images and constants have their original contents. -/
theorem ReplyReads.static (h : ReplyReads c.mem heap)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (at' : Handled flags pk token capacity items next s c z)
    (hi : 0x50000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000) :
    readLE heap a k = readLE (flagMemory m empty sig pk) a k := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, record, _⟩ := lock.call
  have gap {b : Word} {n : Nat} (low : b.toNat + n ≤ 0x50000) : DisjointRead b n a k :=
    separate (by omega) (by omega) (.inl (low.trans hi.1))
  have span : Span live a k := held hi.2
  rw [h.above hi.1 (by omega), at'.point.frame.prior a k
      (by rw [dst]; exact ⟨span.mono moreLive, gap (by decide), gap (by decide)⟩)
      (gap (by decide)), record,
    Eval.pending_read _ ⟨gap (by decide), gap (by decide), fun _ => gap (by decide)⟩]
  exact lock.frame.1 a k ⟨span, gap (by decide), gap (by decide),
    fun _ => gap (by decide)⟩

/-- An image of the caller's memory is still loaded. -/
theorem ReplyReads.image {code : Array (BitVec 8)} (h : ReplyReads c.mem heap)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (at' : Handled flags pk token capacity items next s c z)
    (old : Mapped a code (flagMemory m empty sig pk))
    (hi : 0x50000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x4000000) : Mapped a code heap :=
  mapped_of_reads old fun i less => h.static lock at' (by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
