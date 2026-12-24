import BtcLean.Impl.ISA.X86.VerifyStackExit

/-!
  # What the x86-64 locking interpreter leaves in the verifier's memory

  The interpreter, the signature helper and the pool write to their own
  stack frames and blocks. The verifier's frame, its copy of the first stack
  and the caller's memory stay as they were at the interpreter's entry.

  Checked claims:
  * All reads outside those writes agree with the entry of the interpreter.
  * The caller's memory agrees with the loaded image.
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

open KeyHash (flagMemory)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m heap : Memory} {empty : Bool} {s b c t z w out : State} {a p q : Word}
  {capacity next k cap : Nat} {ok : Bool}

/-- The caller's memory and the region of the saved stack. -/
def Settled (a : Word) (k : Nat) : Prop :=
  a.toNat + k ≤ 0x4000000 ∨ 0x4300000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4390000

/-- Reads agree outside the interpreter's stack, the main stack's header, the
execution data and the status word. -/
def Quiet (m heap : Memory) : Prop :=
  ∀ a k, Settled a k → DisjointRead helperLow (helperSize + 1848) a k →
    DisjointRead (sp + 1984#64) 24 a k → DisjointRead (sp + 2304#64) 40 a k →
    DisjointRead (registers 9) 4 a k → readLE heap a k = readLE m a k

/-- The bytes between the status word and the end of the interpreter's frame. -/
private theorem frameSlot {a : Word} {k : Nat}
    (frame : DisjointRead helperLow (helperSize + 1848) a k)
    (off n : Nat) (fit : off + n ≤ 1848) : DisjointRead (sp + BitVec.ofNat 64 off) n a k := by
  have := frame.storeField (helperSize + off) n (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc,
    show helperLow + BitVec.ofNat 64 helperSize = sp from by decide] at this

/-- The run from the interpreter's entry to the helper's return. -/
theorem ReplyReads.quiet (h : ReplyReads c.mem heap) (lock : Lock flags pk capacity items m s)
    (at' : Handled flags pk token capacity items next s c t) : Quiet s.mem heap := by
  intro a k settled frame head record status
  have few := at'.most
  have place := Core.SequencePool.headers_nat few
  have low : a.toNat + k ≤ 0x4500000 := by unfold Settled at settled; omega
  have slot := frameSlot frame
  have whole : DisjointRead sp 1848 a k := by simpa using slot 0 1848 (by decide)
  have span : Span lockLive a k := by
    apply RV64.EngineWitness.interval (by omega)
    intro x lo hi
    rcases settled with old | copy
    · exact .inl (lt_of_lt_of_le hi old)
    refine .inr ?_
    rw [BitVec.toNat_sub]
    have : backup.toNat = 0x4300000 := rfl
    have : RV64.VerifySplitFixture.StackBackup.regionSize = 0x90000 := rfl
    omega
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, data, _⟩ := lock.call
  have scratch : DisjointRead VerifyWitness.low 136 a k := by
    have := frame.storeField (helperSize - 136) 136 (by decide)
    rwa [show helperLow + BitVec.ofNat 64 (helperSize - 136) = VerifyWitness.low from
      by decide] at this
  rw [h a k low (fun i hi => le_trans (by omega) (frame i hi)) status
      (slot 56 8 (by decide)) (slot 100 4 (by decide)) (slot 178 1 (by decide)),
    at'.point.frame.prior a k (by rw [dst]; exact ⟨span, scratch, head⟩) whole, data,
    Eval.pending_read _ ⟨?_, ?_, fun _ => status⟩]
  · have := record.storeField 36 4 (by decide)
    exact this
  have := record.storeField 33 1 (by decide)
  exact this

/-- The interpreter's link slot is in the same range. -/
theorem linkSlot {a : Word} {k : Nat} (frame : DisjointRead helperLow (helperSize + 1848) a k) :
    DisjointRead (sp - 8) 8 a k := by
  have := frame.storeField (helperSize - 8) 8 (by decide)
  rwa [show helperLow + BitVec.ofNat 64 (helperSize - 8) = sp - 8 from by decide] at this

/-- The whole run from the interpreter's entry to its return. -/
theorem Exited.quiet (h : Exited cap z out) (decided : Decided ok next b z)
    (popped : Popped signature key p q next w b) (reply : Reply ok c w)
    (lock : Lock flags pk capacity items m s)
    (at' : Handled flags pk token capacity items next s c t) : Quiet s.mem out.mem := by
  intro a k settled frame head record status
  have few := at'.most
  have place := Core.SequencePool.headers_nat few
  have low : a.toNat + k ≤ 0x4500000 := by unfold Settled at settled; omega
  have link := linkSlot frame
  have finish : DisjointRead (sp + 1984#64 + 8) 8 a k := head.storeField 8 8 (by decide)
  have pool {x : Word} {n : Nat} (lo : 0x4000000 ≤ x.toNat) (hi : x.toNat + n ≤ 0x4300000) :
      DisjointRead x n a k := by
    unfold Settled at settled
    exact separate (by omega) (by omega) (by omega)
  rw [h.reads a k (by omega) link (frameSlot frame 108 4 (by decide)) status,
    decided.reads a k link finish (pool (by omega) (by omega)) (pool (by decide) (by decide)),
    popped.reads a k link finish]
  exact reply.reads.quiet lock at' a k settled frame head record status

/-- Reads below the pool that avoid all stack frames return the loaded bytes. -/
theorem Quiet.source (h : Quiet s.mem heap)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (fit : a.toNat + k ≤ 0x4000000) (frame : DisjointRead helperLow (helperSize + 2632) a k)
    (status : DisjointRead (registers 9) 4 a k) :
    readLE heap a k = readLE (flagMemory m empty sig pk) a k := by
  have slot (off : Nat) (n : Nat) (fit : off + n ≤ 2632) :
      DisjointRead (sp + BitVec.ofNat 64 off) n a k := by
    have := frame.storeField (helperSize + off) n (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc,
      show helperLow + BitVec.ofNat 64 helperSize = sp from by decide] at this
  have scratch : DisjointRead VerifyWitness.low 136 a k := by
    have := frame.storeField (helperSize - 136) 136 (by decide)
    rwa [show helperLow + BitVec.ofNat 64 (helperSize - 136) = VerifyWitness.low from
      by decide] at this
  have whole : DisjointRead sp 2632 a k := by simpa using slot 0 2632 (by decide)
  rw [h a k (.inl fit) (fun i hi => le_trans (by omega) (frame i hi)) (slot 1984 24 (by decide))
    (slot 2304 40 (by decide)) status]
  exact lock.frame.1 a k ⟨held fit, scratch, whole, fun _ => status⟩

/-- The linked images are still loaded. -/
theorem Quiet.image {code : Array (BitVec 8)} (h : Quiet s.mem heap)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (old : Mapped a code (flagMemory m empty sig pk))
    (hi : 0x50000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x4000000) : Mapped a code heap := by
  refine mapped_of_reads old fun i less => ?_
  have loc : (a + word i).toNat = a.toNat + i := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have low : helperLow.toNat + (helperSize + 2632) ≤ 0x50000 := by decide
  have err : (registers 9).toNat + 4 ≤ 0x50000 := by decide
  exact h.source lock (by omega) (separate (by omega) (by omega) (.inl (by omega)))
    (separate (by omega) (by omega) (.inl (by omega)))

/-- A field of the verifier's frame above both headers. -/
theorem Quiet.slot (h : Quiet m heap) (off : Word) (n : Nat) (fit : off.toNat + n ≤ 2640)
    (lo : 1848 ≤ off.toNat) (one : off.toNat + n ≤ 1984 ∨ 2008 ≤ off.toNat)
    (two : off.toNat + n ≤ 2304 ∨ 2344 ≤ off.toNat) :
    readLE heap (sp + off) n = readLE m (sp + off) n := by
  have base : sp.toNat = helperLow.toNat + helperSize := by decide
  have top : sp.toNat + 2640 ≤ 0x50000 := by decide
  have loc : (sp + off).toNat = sp.toNat + off.toNat := by
    rw [BitVec.toNat_add]
    omega
  have first : (sp + 1984#64).toNat = sp.toNat + 1984 := by decide
  have second : (sp + 2304#64).toNat = sp.toNat + 2304 := by decide
  have err : (registers 9).toNat + 4 ≤ sp.toNat := by decide
  exact h _ _ (.inl (by omega)) (separate (by omega) (by omega) (.inl (by omega)))
    (separate (by omega) (by omega) (by omega)) (separate (by omega) (by omega) (by omega))
    (separate (by omega) (by omega) (.inl (by omega)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
