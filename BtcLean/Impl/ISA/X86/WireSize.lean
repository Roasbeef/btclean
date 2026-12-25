import BtcLean.Impl.ISA.BinaryWriterImages
import BtcLean.Impl.ISA.X86.ExecuteWireTagJump
import BtcLean.Impl.ISA.X86.GoPrologue

/-!
  # The size of a uint32 in encoding/binary on x86-64

  BinaryWrite asks intDataSize how many bytes the value needs. The function
  jumps through a table that is indexed by the hash of the type.

  Checked claims:
  * Every run with a uint32 returns four and changes only two spill slots.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The hash in the type descriptor of uint32. -/
theorem uint32_hash {m : Memory} (h : Mapped btcdAMD64Uint32TypeBase btcdAMD64Uint32Type m) :
    readLE m (btcdAMD64Uint32TypeBase + 16) 4 = 0x16d806e3 :=
  (readText (by decide +kernel) h 16 4 (by decide +kernel)).trans (by decide +kernel)

namespace Size

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64BinaryDataSizeBase

/-- The routine has no frame of its own. -/
abbrev layout : Layout := ⟨0, 16⟩

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine spills its arguments and jumps to the case of uint32. -/
theorem enter (h : Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryDataSize)) (user : Canonical p)
    (run : Runs here (sp + word 0) g s) (type : s.regs 0 = btcdAMD64Uint32TypeBase) :
    CheckedArrives p s fun u => Runs (here + 19) sp g u ∧
      u.regs 0 = btcdAMD64Uint32TypeBase ∧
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
  rw [ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, stack, run.thread, run.low, run.high⟩, type, k⟩

/-- The case of uint32 returns four. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(0, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryDataSize)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 588) sp g s)
    (type : s.regs 0 = btcdAMD64Uint32TypeBase) :
    CheckedArrives p s fun u => Runs link (sp + word 8) g u ∧ u.regs 0 = 4 ∧ u.regs 3 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem sp 8 = link := by
    have holds := k.holds (0, 8, link) (.head _)
    dsimp only at holds
    rwa [show sp + word 0 = sp from BitVec.add_zero sp] at holds
  refine from_pc run.pc ?_
  go_step text run [type]
  rw [ite_eq_right (by decide)]
  go_step text run [link']
  exact ⟨by simpa [word] using k.get user 0 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

end Size

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth : Nat} {I : Word → Prop}
  {start : Memory} {s : State}

/-- Every run with a uint32 returns four. -/
theorem size_run
    (enter : GoEnter p H depth 24 Size.here btcdAMD64BinaryDataSize I start s) (user : Canonical p)
    (code : Linked p I start (Size.here, btcdAMD64BinaryDataSize))
    (desc : Constant p I start (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type))
    (cell : Constant p I start (btcdAMD64BinarySizeUint32Base, btcdAMD64BinarySizeUint32))
    (type : s.regs 0 = btcdAMD64Uint32TypeBase) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = 4 ∧ t.regs 3 = 0 ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] 0 s.mem t.mem) s := by
  have k := Kept.opening (L := Size.layout) (d := depth) enter (Nat.zero_add _).le (by decide)
  have down : s.regs 4 - word 0 = s.regs 4 := BitVec.sub_zero _
  have run : Runs Size.here (s.regs 4 - word 0 + word 0) (s.regs 14) s := by
    rw [BitVec.sub_add_cancel]
    exact enter.run
  refine Served.block (Size.enter k code user run type) fun t ⟨run, t0, k⟩ => ?_
  have slot : readLE t.mem btcdAMD64BinarySizeUint32Base 8 = Size.here + 588 :=
    (readText (by decide +kernel) (cell.now k.frame) 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  have jump := Execute.wireTagJump (r := t.regs) (f := t.flags) (fs := t.fsBase)
    (code.now k.frame) code.1 (user.read (desc.1.field 16 4 (by decide))) (user.read cell.1) t0
    (uint32_hash (desc.now k.frame)) slot
  refine Served.block (from_pc run.pc jump) fun u
    ⟨upc, u4, _, u14, _, u46, u47, u0, um⟩ => ?_
  have h : Kept p H Size.layout _ _ depth I start u.mem [(0, 8, _)] 0 u.mem := um ▸ k.rebase
  refine Served.block (Size.leave h code user enter.canonical ⟨upc, u4.trans run.stack,
    u14.trans run.thread, u46.trans run.low, u47.trans run.high⟩ (u0.trans t0))
    fun v ⟨run, v0, v3, vm⟩ => .done ⟨?_, v0, v3, ?_⟩
  · rw [down] at run
    exact run
  rw [vm, um]
  exact k.close enter (Nat.zero_le _)

end BtcLean.Impl.ISA.X86.Wire
