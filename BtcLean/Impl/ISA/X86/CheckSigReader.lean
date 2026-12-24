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
def readSlots (iter code : Word) : List (Word × Nat) :=
  [(18446744073709551520#64, 96), (iter, 8), (code, 4)]

/-- The iterator, the opcode and the call lie in the caller's frame and do
not overlap. -/
def ReadFrame (depth size : Nat) (iter code : Word) : Prop :=
  (∀ q ∈ readSlots iter code, (q.1 + BitVec.ofNat 64 depth).toNat + q.2 ≤ depth + size) ∧
  96 ≤ (iter - 18446744073709551520#64).toNat ∧ 96 ≤ (code - 18446744073709551520#64).toNat ∧
  (∀ i : Fin 4, 8 ≤ (code + BitVec.ofNat 64 i.val - iter).toNat) ∧
  (∀ i : Fin 8, 96 ≤ (iter + BitVec.ofNat 64 i.val - 18446744073709551520#64).toNat) ∧
  (∀ i : Fin 4, 96 ≤ (code + BitVec.ofNat 64 i.val - 18446744073709551520#64).toNat) ∧
  (∀ i : Fin 8, 8 ≤ (18446744073709551608#64 + BitVec.ofNat 64 i.val - iter).toNat) ∧
  ∀ i : Fin 8, 4 ≤ (18446744073709551608#64 + BitVec.ofNat 64 i.val - code).toNat

instance (depth size : Nat) (iter code : Word) : Decidable (ReadFrame depth size iter code) := by
  unfold ReadFrame
  infer_instance

/-- The arguments of one call meet the entry conditions of the reader. -/
theorem reader_entry {size : Nat} {it op : Word} (fits : ReadFrame depth size it op)
    (code : Linked p u.mem)
    (call : Calling sp fs g m coreAMD64GetOpBase back u) (room : StackRoom p depth size 0 sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) (fs + 40#64) 8)
    (iter : u.regs 7 = sp + it) (dst : u.regs 2 = sp + op)
    (stop : u.regs 6 = ptr + word bytes.length) (cursor : readLE u.mem (sp + it) 8 = ptr)
    (gap : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) ptr bytes.length)
    (read : UserSpan p.readable ptr bytes.length) (small : bytes.length < 2 ^ 31)
    (data : ShaReply.argument u.mem ptr (word bytes.length) = bytes) :
    GetOp.area u.regs = ⟨sp + 18446744073709551520#64, sp + it, sp + op⟩ ∧
      u.regs 4 = sp + 18446744073709551608#64 ∧
      (GetOp.area u.regs).Entry 88 coreAMD64GetOpBase coreAMD64GetOp u.mem ptr (u.regs 6) bytes ∧
      (GetOp.area u.regs).Clear 88 (fs + 40) 8 ∧ (GetOp.area u.regs).Clear 88 (u.regs 4) 8 ∧
      GetOp.ReaderAccess p coreAMD64GetOpBase fs u.regs ptr bytes.length := by
  obtain ⟨parts, -, -, itOp, scratchIt, scratchOp, linkIt, linkOp⟩ := fits
  have low96 := parts _ List.mem_cons_self
  have one := parts _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have two := parts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only at low96 one two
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
      (away : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) a n)
      (fit : (o + BitVec.ofNat 64 depth).toNat + k ≤ depth + size) :
      DisjointRead (sp + o) k a n := by
    have := away.storeField (o + BitVec.ofNat 64 depth).toNat k fit
    rwa [show sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (o + BitVec.ofNat 64 depth).toNat =
      sp + o by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
          BitVec.sub_add_cancel]] at this
  have clear {a : Word} {n : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) a n) :
      (GetOp.area r).Clear 88 a n := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [GetOp.area, low]
      exact above away (by omega)
    · simp only [GetOp.area, iter]
      exact above away one
    · simp only [GetOp.area, dst]
      exact above away two
  have top2 : r 4 = sp + 18446744073709551608#64 := top.trans (linkSlot_eq ..)
  have area : GetOp.area r = ⟨sp + 18446744073709551520#64, sp + it, sp + op⟩ := by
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
  refine ⟨area, top2, ⟨?_, ?_, ?_, clear fun i lt => ?_, image, clear gap,
    ⟨?_, small, fun i lt => ?_⟩, ?_⟩, clear away, ?_, ⟨ex, tls, ?_, ?_, ⟨read, ?_, ?_, ?_⟩⟩⟩
  · rw [area]
    exact DisjointRead.atOffsets sp fun i => le_trans (show 88 ≤ 96 by decide) (scratchIt i)
  · rw [area]
    exact DisjointRead.atOffsets sp fun i => le_trans (show 88 ≤ 96 by decide) (scratchOp i)
  · rw [area]
    exact DisjointRead.atOffsets sp itOp
  · exact (UserSpan.apart (n := depth + size) room.write ex) i lt
  · rw [stop, span]
  · exact slice_byte data lt
  · rw [area]
    exact cursor
  · rw [area, top2]
    exact ⟨DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp linkIt,
      DisjointRead.atOffsets sp linkOp⟩
  all_goals rw [area]
  · exact room.load _ _ (by omega)
  · exact room.store _ _ (by omega)
  · exact room.load _ _ (by omega)
  · exact room.store _ _ one
  · exact room.store _ _ two

/-- One token of the suffix `bytes` at `ptr` is read. -/
theorem readTokenAt {size : Nat} {it op : Word} (fits : ReadFrame depth size it op)
    (code : Linked p u.mem)
    (call : Calling sp fs g m coreAMD64GetOpBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (room : StackRoom p depth size 0 sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) (fs + 40#64) 8)
    (iter : u.regs 7 = sp + it) (dst : u.regs 2 = sp + op) (null : u.regs 1 = 0)
    (stop : u.regs 6 = ptr + word bytes.length) (cursor : readLE u.mem (sp + it) 8 = ptr)
    (gap : DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) ptr bytes.length)
    (read : UserSpan p.readable ptr bytes.length) (small : bytes.length < 2 ^ 31)
    (data : ShaReply.argument u.mem ptr (word bytes.length) = bytes) :
    ∃ v, CheckedTrace p u v ∧ CallSite sp fs g back v ∧
      Changes (spots sp (readSlots it op)) u.mem v.mem ∧
      Core.ReadResult bytes ptr (readLE v.mem (sp + it) 8) (readLE v.mem (sp + op) 4)
        (v.regs 0) := by
  obtain ⟨area, -, entry, guard, caller, access⟩ := reader_entry fits code call room tls away iter
    dst stop cursor gap read small data
  have link := call.link
  obtain ⟨pc, r, f, m1, fs1⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  obtain ⟨b, v, path, -, last, result⟩ := GetOp.checked_getScriptOp (f := f) entry guard
    caller access (by rw [link]; exact user) null
  have path : CheckedTrace p _ v := path.tail last
  obtain ⟨pc, tls2, ⟨r4, r3, r5, r12, r13, r14, r15⟩, same, result⟩ := result
  refine ⟨v, path, ⟨pc.trans link, ?_, ?_, tls2, path.direction.trans df⟩, ?_, ?_⟩
  · rw [r4, top, BitVec.sub_add_cancel]
  · rw [calleeSaved_all] at kept ⊢
    exact ⟨r3.trans kept.1, r5.trans kept.2.1, r12.trans kept.2.2.1, r13.trans kept.2.2.2.1,
      r14.trans kept.2.2.2.2.1, r15.trans kept.2.2.2.2.2⟩
  · intro x gap
    have one (r) (mem : r ∈ spots sp (readSlots it op)) : DisjointRead r.1 r.2 x 1 := by
      intro i lt
      obtain rfl : i = 0 := by omega
      simpa using gap r mem
    have eq := same x 1 (by
      rw [area]
      exact ⟨fun i lt => le_trans (show 88 ≤ 96 by decide)
          (one (sp + 18446744073709551520#64, 96) (by simp [spots, readSlots]) i lt),
        one (sp + it, 8) (by simp [spots, readSlots]),
        one (sp + op, 4) (by simp [spots, readSlots])⟩)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · rwa [iter, dst] at result

/-- The slots that one call from FindAndDelete may change. -/
def readerSpots : List (Word × Nat) := readSlots 72#64 68#64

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
        (v.regs 0) :=
  readTokenAt (by decide) code call df user room tls away iter dst null stop cursor gap read
    small data

end BtcLean.Impl.ISA.X86.CheckSig
