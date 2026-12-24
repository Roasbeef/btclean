import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.GetOpNull
import BtcLean.Impl.ISA.X86.HeapCall

/-!
  # Reading one opcode inside the x86-64 deletion

  FindAndDelete steps through the script code with GetScriptOp. The
  iterator and the opcode are locals of its own frame. No payload is
  requested.

  Checked claims:
  * The call returns the reference token result for any script suffix.
  * It changes only the stack below the call and the two locals.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {m : Memory} {g : Nat → Word} {fs sp ptr back : Word} {u : State}
  {bytes : List UInt8} {depth : Nat}

/-- The slots that one call may change. -/
def readerSpots : List (Word × Nat) :=
  [(18446744073709551520#64, 96), (72, 8), (68, 4)]

/-- One token of the suffix `bytes` at `ptr` is read. -/
theorem readToken (code : Linked p u.mem)
    (call : Calling sp fs g m coreAMD64GetOpBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (room : StackRoom p 4112 192 0 sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 (fs + 40#64) 8)
    (iter : u.regs 7 = sp + 72#64) (dst : u.regs 2 = sp + 68#64) (null : u.regs 1 = 0)
    (stop : u.regs 6 = ptr + word bytes.length) (cursor : readLE u.mem (sp + 72#64) 8 = ptr)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 ptr bytes.length)
    (read : UserSpan p.readable ptr bytes.length) (small : bytes.length < 2 ^ 31)
    (data : ShaReply.argument u.mem ptr (word bytes.length) = bytes) :
    ∃ v, CheckedTrace p u v ∧ CallSite sp fs g back v ∧
      Changes (spots sp readerSpots) u.mem v.mem ∧
      Core.ReadResult bytes ptr (readLE v.mem (sp + 72#64) 8) (readLE v.mem (sp + 68#64) 4)
        (v.regs 0) := by
  have link := call.link
  have ex := (code .read).2
  have image := (code .read).1
  simp only [Code.base, Code.image] at ex image
  obtain ⟨pc, r, f, m1, fs1⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  have low : r 4 - 88 = sp + 18446744073709551520#64 := by
    rw [top, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have above {o : Word} {n : Nat} {a : Word} {k : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 a n)
      (fit : (o + BitVec.ofNat 64 4112).toNat + k ≤ 4304) : DisjointRead (sp + o) k a n := by
    have := away.storeField (o + BitVec.ofNat 64 4112).toNat k fit
    rwa [show sp - BitVec.ofNat 64 4112 + BitVec.ofNat 64 (o + BitVec.ofNat 64 4112).toNat =
      sp + o by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
          BitVec.sub_add_cancel]] at this
  have clear {a : Word} {n : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 a n) : (GetOp.area r).Clear 88 a n := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [GetOp.area, low]
      exact above away (by decide)
    · simp only [GetOp.area, iter]
      exact above away (by decide)
    · simp only [GetOp.area, dst]
      exact above away (by decide)
  have top2 : r 4 = sp + 18446744073709551608#64 := top.trans (linkSlot_eq ..)
  have area : GetOp.area r = ⟨sp + 18446744073709551520#64, sp + 72#64, sp + 68#64⟩ := by
    rw [GetOp.area, low, iter, dst]
  have count := Counts.value (n := bytes.length) (by omega)
  have span : (ptr + word bytes.length).toNat = ptr.toNat + bytes.length := by
    rw [BitVec.toNat_add, count, Nat.mod_eq_of_lt]
    by_cases none : bytes.length = 0
    · have := ptr.isLt
      omega
    · have low := (read.2 0 (by omega)).1
      simp only [BitVec.add_zero] at low
      omega
  have entry : (GetOp.area r).Entry 88 coreAMD64GetOpBase coreAMD64GetOp m1 ptr (r 6) bytes := by
    refine ⟨?_, ?_, ?_, clear fun i lt => ?_, image, clear gap, ⟨?_, small, fun i lt => ?_⟩, ?_⟩
    · rw [area]
      exact DisjointRead.atOffsets sp (by decide)
    · rw [area]
      exact DisjointRead.atOffsets sp (by decide)
    · rw [area]
      exact DisjointRead.atOffsets sp (by decide)
    · exact (UserSpan.apart (n := 4304) room.write ex) i lt
    · rw [stop, span]
    · exact slice_byte data lt
    · rw [area]
      exact cursor
  have caller : (GetOp.area r).Clear 88 (r 4) 8 := by
    rw [area, top2]
    exact ⟨DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide),
      DisjointRead.atOffsets sp (by decide)⟩
  have access : GetOp.ReaderAccess p coreAMD64GetOpBase fs1 r ptr bytes.length := by
    refine ⟨ex, tls, ?_, ?_, ⟨read, ?_, ?_, ?_⟩⟩ <;> rw [area]
    · exact room.load _ _ (by decide)
    · exact room.store _ _ (by decide)
    · exact room.load _ _ (by decide)
    · exact room.store _ _ (by decide)
    · exact room.store _ _ (by decide)
  obtain ⟨b, v, path, -, last, result⟩ := GetOp.checked_getScriptOp (f := f) entry (clear away)
    caller access (by rw [link]; exact user) null
  have path : CheckedTrace p _ v := path.tail last
  obtain ⟨pc, tls2, ⟨r4, r3, r5, r12, r13, r14, r15⟩, same, result⟩ := result
  refine ⟨v, path, ⟨pc.trans link, ?_, ?_, tls2, path.direction.trans df⟩, ?_, ?_⟩
  · rw [r4, top, BitVec.sub_add_cancel]
  · rw [calleeSaved_all] at kept ⊢
    exact ⟨r3.trans kept.1, r5.trans kept.2.1, r12.trans kept.2.2.1, r13.trans kept.2.2.2.1,
      r14.trans kept.2.2.2.2.1, r15.trans kept.2.2.2.2.2⟩
  · intro x gap
    have one (r) (mem : r ∈ spots sp readerSpots) : DisjointRead r.1 r.2 x 1 := by
      intro i lt
      obtain rfl : i = 0 := by omega
      simpa using gap r mem
    have eq := same x 1 (by
      rw [area]
      exact ⟨fun i lt => le_trans (show 88 ≤ 96 by decide)
          (one (sp + 18446744073709551520#64, 96) (by simp [spots, readerSpots]) i lt),
        one (sp + 72#64, 8) (by simp [spots, readerSpots]),
        one (sp + 68#64, 4) (by simp [spots, readerSpots])⟩)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · rwa [iter, dst] at result

end BtcLean.Impl.ISA.X86.CheckSig
