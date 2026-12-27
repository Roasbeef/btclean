import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.WireIntegers

/-!
  # The size of an integer in encoding/binary on x86-64

  BinaryWrite asks intDataSize how many bytes the value needs. The function
  jumps through a table that is indexed by the hash of the type.

  Checked claims:
  * Every run with one of these types returns the number of bytes of a value and
    changes only two spill slots.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer)

set_option maxRecDepth 32768

/-- The hash in the type descriptor. -/
theorem Integer.hash_eq {m : Memory} (n : Integer)
    (h : Mapped (Integer.type n).1 (Integer.type n).2 m) :
    readLE m ((Integer.type n).1 + 16) 4 = (Integer.hash n) := by
  cases n <;>
    exact (readText (by decide +kernel) h 16 4 (by decide +kernel)).trans (by decide +kernel)

namespace Size

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64BinaryDataSizeBase

/-- The routine has no frame of its own. -/
abbrev layout : Layout := ⟨0, 16⟩

variable {p : Permissions} {H : GoHeap} {n : Integer} {sp g link : Word} {depth : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine spills its arguments and looks at the type. -/
theorem enter (h : Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryDataSize)) (user : Canonical p)
    (run : Runs here (sp + word 0) g s) (type : s.regs 0 = (Integer.type n).1) :
    CheckedArrives p s fun u => Runs (here + 19) sp g u ∧
      u.regs 0 = (Integer.type n).1 ∧
      Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have stack : s.regs 4 = sp := run.stack.trans (BitVec.add_zero sp)
  have run : Runs here sp g s := ⟨run.pc, stack, run.thread, run.low, run.high⟩
  refine from_pc run.pc ?_
  go_step text run []
  go_spill user code k text 8 8
  go_step text run []
  go_spill user code k text 16 8
  go_step text run [type]
  rw [ite_eq_right (by cases n <;> decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, stack, run.thread, run.low, run.high⟩, type, k⟩

/-- The jump table leads to the case of the type. -/
theorem select (h : Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryDataSize)) (user : Canonical p)
    (desc : Constant p I start (Integer.type n)) (cell : Constant p I start (Integer.size n))
    (run : Runs (here + 19) sp g s) (type : s.regs 0 = (Integer.type n).1) :
    CheckedArrives p s fun u => Runs (Integer.sized n) sp g u ∧ u.regs 0 = (Integer.type n).1 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have hash := Integer.hash_eq n (desc.now h.frame)
  have read := user.read (desc.1.field 16 4 (by cases n <;> decide))
  have slot : readLE s.mem (Integer.size n).1 8 = (Integer.sized n) := by
    cases n <;> exact (readText (by decide +kernel) (cell.now h.frame) 0 8
      (by decide +kernel)).trans (by decide +kernel)
  have cell := user.read cell.1
  dsimp only at text ex
  refine from_pc run.pc ?_
  cases n
  · have type : s.regs 0 = btcdAMD64Uint32TypeBase := type
    have hash : readLE s.mem (btcdAMD64Uint32TypeBase + 16) 4 = 0x16d806e3 := hash
    have slot : readLE s.mem btcdAMD64BinarySizeUint32Base 8 = here + 588 := slot
    go_step text run [type, hash]
    refine ⟨read, cell, ?_, _, .refl, ⟨slot, run.stack, run.thread, run.low, run.high⟩, type, rfl⟩
    change (readLE s.mem btcdAMD64BinarySizeUint32Base 8).toNat < _
    rw [slot]
    decide
  · have type : s.regs 0 = btcdAMD64Int32TypeBase := type
    have hash : readLE s.mem (btcdAMD64Int32TypeBase + 16) 4 = 0x9412c3fa := hash
    have slot : readLE s.mem btcdAMD64BinarySizeInt32Base 8 = here + 38 := slot
    go_step text run [type, hash]
    refine ⟨read, cell, ?_, _, .refl, ⟨slot, run.stack, run.thread, run.low, run.high⟩, type, rfl⟩
    change (readLE s.mem btcdAMD64BinarySizeInt32Base 8).toNat < _
    rw [slot]
    decide
  have type : s.regs 0 = btcdAMD64Int64TypeBase := type
  have hash : readLE s.mem (btcdAMD64Int64TypeBase + 16) 4 = 0x66292243 := hash
  have slot : readLE s.mem btcdAMD64BinarySizeInt64Base 8 = here + 406 := slot
  go_step text run [type, hash]
  refine ⟨read, cell, ?_, _, .refl, ⟨slot, run.stack, run.thread, run.low, run.high⟩, type, rfl⟩
  change (readLE s.mem btcdAMD64BinarySizeInt64Base 8).toNat < _
  rw [slot]
  decide

/-- Every case returns the number of bytes. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryDataSize)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (Integer.sized n) sp g s)
    (type : s.regs 0 = (Integer.type n).1) :
    CheckedArrives p s fun u => Runs link (sp + word 8) g u ∧ u.regs 0 = word n.width ∧
      u.regs 3 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem sp 8 = link := by
    have holds := k.holds (0, 8, link) (.head _)
    dsimp only at holds
    rwa [show sp + word 0 = sp from BitVec.add_zero sp] at holds
  have last : UserSpan p.readable sp 8 := by simpa [word] using k.get user 0 8 (by decide)
  refine from_pc run.pc ?_
  cases n
  · have type : s.regs 0 = btcdAMD64Uint32TypeBase := type
    change CheckedArrives p ⟨here + 588, _, _, _, _⟩ _
    go_step text run [type]
    rw [ite_eq_right (by decide)]
    go_step text run [link']
    exact ⟨last, canonical, rfl, rfl, run.thread, run.low, run.high⟩
  · have type : s.regs 0 = btcdAMD64Int32TypeBase := type
    change CheckedArrives p ⟨here + 38, _, _, _, _⟩ _
    go_step text run [type]
    rw [ite_eq_left (by decide)]
    go_step text run [link']
    exact ⟨last, canonical, rfl, rfl, run.thread, run.low, run.high⟩
  have type : s.regs 0 = btcdAMD64Int64TypeBase := type
  change CheckedArrives p ⟨here + 406, _, _, _, _⟩ _
  go_step text run [type]
  rw [ite_eq_left (by decide)]
  go_step text run [link']
  exact ⟨last, canonical, rfl, rfl, run.thread, run.low, run.high⟩

end Size

variable {p : Permissions} {lib : Library} {H : GoHeap} {n : Integer} {depth : Nat}
  {I : Word → Prop} {start : Memory} {s : State}

/-- Every run with one of the integers returns the number of its bytes. -/
theorem size_run
    (enter : GoEnter p H depth 24 Size.here btcdAMD64BinaryDataSize I start s) (user : Canonical p)
    (code : Linked p I start (Size.here, btcdAMD64BinaryDataSize))
    (desc : Constant p I start (Integer.type n)) (cell : Constant p I start (Integer.size n))
    (type : s.regs 0 = (Integer.type n).1) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = word n.width ∧ t.regs 3 = 0 ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] 0 s.mem t.mem) s := by
  have k := Kept.opening (L := Size.layout) (d := depth) enter (Nat.zero_add _).le (by decide)
  have down : s.regs 4 - word 0 = s.regs 4 := BitVec.sub_zero _
  have run : Runs Size.here (s.regs 4 - word 0 + word 0) (s.regs 14) s := by
    rw [BitVec.sub_add_cancel]
    exact enter.run
  refine Served.block (Size.enter k code user run type) fun t ⟨run, t0, k⟩ => ?_
  refine Served.block (Size.select k.rebase code user desc cell run t0) fun u ⟨run, u0, um⟩ => ?_
  have h : Kept p H Size.layout _ _ depth I start u.mem [(0, 8, _)] 0 u.mem := um ▸ k.rebase
  refine Served.block (Size.leave h code user enter.canonical run u0)
    fun v ⟨run, v0, v3, vm⟩ => .done ⟨?_, v0, v3, ?_⟩
  · rw [down] at run
    exact run
  rw [vm, um]
  exact k.close enter (Nat.zero_le _)

end BtcLean.Impl.ISA.X86.Wire
