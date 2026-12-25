import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreRoom
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.RV64.GetOpNull
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # GetScriptOp in the signature check on RV64

  FindAndDelete and the signature hash read the script one opcode at a
  time. They pass an iterator and an opcode variable in their own frames
  and no buffer for the data.

  Checked claims:
  * The reader returns the Lean token of the remaining bytes.
  * Only the iterator, the opcode and the stack below the caller change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Counts.value)

variable {p : Permissions} {m : Memory} {g : Nat → Word} {sp ptr back cell guard : Word}
  {u : State} {bytes : List UInt8} {depth size : Nat} {it op : Word}

/-- The slots that one call may change. -/
def readSlots (iter code : Word) : List (Word × Nat) :=
  [(18446744073709551504#64, 112), (iter, 8), (code, 4)]

/-- The iterator, the opcode and the reader's frame lie in the caller's
stack range and do not overlap. -/
def ReadFrame (depth size : Nat) (iter code : Word) : Prop :=
  (∀ q ∈ readSlots iter code, (q.1 + BitVec.ofNat 64 depth).toNat + q.2 ≤ depth + size) ∧
  iter.toNat % 8 = 0 ∧ code.toNat % 4 = 0 ∧
  (∀ i : Fin 4, 8 ≤ (code + BitVec.ofNat 64 i.val - iter).toNat) ∧
  (∀ i : Fin 8, 112 ≤ (iter + BitVec.ofNat 64 i.val - 18446744073709551504#64).toNat) ∧
  ∀ i : Fin 4, 112 ≤ (code + BitVec.ofNat 64 i.val - 18446744073709551504#64).toNat

instance (depth size : Nat) (iter code : Word) : Decidable (ReadFrame depth size iter code) := by
  unfold ReadFrame
  infer_instance

/-- The table entry of the stack guard, relative to the reader. -/
theorem readGuard : coreRV64GetOpBase + 0x6b153e#64 = guardSlot := by decide

/-- One token of the bytes at `ptr` is read. -/
theorem readToken (fits : ReadFrame depth size it op) (code : Linked p u.mem)
    (call : Calling sp g m coreRV64GetOpBase back u) (even : back.toNat % 2 = 0)
    (room : Room p depth size 0 sp)
    (seen : GuardSeen p u.mem (sp - BitVec.ofNat 64 depth) (depth + size) cell guard)
    (iter : u.regs 10 = sp + it) (dst : u.regs 12 = sp + op) (null : u.regs 13 = 0)
    (stop : u.regs 11 = ptr + word bytes.length) (cursor : readLE u.mem (sp + it) 8 = ptr)
    (gap : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) ptr bytes.length)
    (read : Span p.readable ptr bytes.length) (small : bytes.length < 2 ^ 31)
    (ends : ptr.toNat + bytes.length < 2 ^ 64)
    (data : ShaReply.argument u.mem ptr (word bytes.length) = bytes) :
    ∃ v, CheckedTrace p u v ∧ CallSite sp g back v ∧
      Changes (spots sp (readSlots it op)) u.mem v.mem ∧
      Core.ReadResult bytes ptr (readLE v.mem (sp + it) 8) (readLE v.mem (sp + op) 4)
        (v.regs 10) := by
  obtain ⟨parts, alignIt, alignOp, itOp, scratchIt, scratchOp⟩ := fits
  have low := parts _ List.mem_cons_self
  have one := parts _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have two := parts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only at low one two
  have ex := (code .read).2
  have image := (code .read).1
  simp only [Code.base, Code.image] at ex image
  have link := call.link
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  have above {o : Word} {n : Nat} {a : Word} {k : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) a n)
      (fit : (o + BitVec.ofNat 64 depth).toNat + k ≤ depth + size) :
      DisjointRead (sp + o) k a n := by
    have := away.storeField (o + BitVec.ofNat 64 depth).toNat k fit
    rwa [show sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (o + BitVec.ofNat 64 depth).toNat =
      sp + o by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
          BitVec.sub_add_cancel]] at this
  have area : GetOp.area r = ⟨sp + 18446744073709551504#64, sp + it, sp + op⟩ := by
    rw [GetOp.area, top, iter, dst]
    rfl
  have clear {a : Word} {n : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) a n) :
      (GetOp.area r).Clear 112 a n := by
    rw [area]
    exact ⟨above away low, above away one, above away two⟩
  have guardAt : GetOp.guardAddress coreRV64GetOpBase m1 = cell := by
    rw [GetOp.guardAddress, show coreRV64GetOpBase + 0x6b153e = guardSlot from readGuard]
    exact seen.slot
  have span : (ptr + word bytes.length).toNat = ptr.toNat + bytes.length := by
    rw [BitVec.toNat_add, Counts.value (by omega), Nat.mod_eq_of_lt ends]
  have entry : (GetOp.area r).Entry 112 coreRV64GetOpBase coreRV64GetOp m1 ptr (r 11) bytes := by
    refine ⟨?_, ?_, ?_, clear fun i lt => ?_, image, clear gap, ⟨?_, small, fun i lt => ?_⟩, ?_⟩
    · rw [area]
      exact DisjointRead.atOffsets sp scratchIt
    · rw [area]
      exact DisjointRead.atOffsets sp scratchOp
    · rw [area]
      exact DisjointRead.atOffsets sp itOp
    · exact writeApart room.write ex.2 i lt
    · rw [stop, span]
    · exact slice_byte data lt
    · rw [area]
      exact cursor
  have access : GetOp.ReaderAccess p coreRV64GetOpBase r m1 ptr bytes.length := by
    refine ⟨ex, ?_, ?_, ?_, ?_, ?_, read, ?_, ?_, ?_⟩
    · rw [readGuard]
      exact seen.slotRead
    · rw [guardAt]
      exact seen.read
    · rw [area]
      exact room.span _ _ (by omega)
    · rw [area]
      exact room.own _ _ low
    · rw [area]
      exact room.even _ 8 (by decide)
    · rw [iter]
      exact room.load _ _ (by omega) ⟨by decide, alignIt⟩
    · rw [iter]
      exact room.store _ _ one ⟨by decide, alignIt⟩
    · rw [dst]
      exact room.store _ _ two ⟨by decide, alignOp⟩
  have got : DisjointRead (GetOp.area r).sp 112 (coreRV64GetOpBase + 0x6b153e) 8 := by
    rw [area, show coreRV64GetOpBase + 0x6b153e = guardSlot from readGuard]
    exact above seen.slotGap low
  obtain ⟨b, v, path, -, last, pc, regs, same, result⟩ := GetOp.checked_getScriptOp entry got
    (by rw [guardAt]; exact clear seen.gap) access (by rw [link]; exact even_link even) null
  refine ⟨v, path.tail last, ⟨pc.trans link, regs.2.1.trans top, ?_⟩, ?_, ?_⟩
  · rw [saved_all] at kept ⊢
    obtain ⟨-, -, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := regs
    simp [*]
  · intro x gap
    have one (r) (mem : r ∈ spots sp (readSlots it op)) : DisjointRead r.1 r.2 x 1 := by
      intro i lt
      obtain rfl : i = 0 := by omega
      simpa using gap r mem
    have eq := same x 1 (by
      rw [area]
      exact ⟨one (sp + 18446744073709551504#64, 112) (by simp [spots, readSlots]),
        one (sp + it, 8) (by simp [spots, readSlots]),
        one (sp + op, 4) (by simp [spots, readSlots])⟩)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · rwa [iter, dst] at result

end BtcLean.Impl.ISA.RV64.CoreSpend
