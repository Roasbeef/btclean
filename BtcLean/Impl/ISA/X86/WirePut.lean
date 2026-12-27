import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.WireBench
import BtcLean.Impl.ISA.X86.WireIntegers
import BtcLean.Impl.ISA.X86.WireNumber

/-!
  # The little-endian PutUint32 and PutUint64 on x86-64

  Each method stores one word into a slice of four or eight bytes.

  Checked claims:
  * Every run stores the bytes in wire order and returns.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Integer Port)

set_option maxRecDepth 32768

namespace Put

/-- The linked address of PutUint32. -/
abbrev here : Word := btcdAMD64PutUint32Base

/-- The frame of the routine holds only the saved frame pointer. -/
abbrev layout : Layout := ⟨8, 16⟩

variable {p : Permissions} {H : GoHeap} {w : Port} {sp g b link : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- PutUint32 stores the word and returns. -/
theorem store {v : Word}
    (h : Bench p H layout w sp g depth I start first [(8, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64PutUint32)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs here (sp + word 8) g s) (own : (b, 4) ∈ w.owns)
    (receiver : s.regs 0 ≠ 0) (r3 : s.regs 3 = b) (r1 : s.regs 1 = 4)
    (value : (s.regs 6).setWidth 32 = v.setWidth 32) :
    CheckedArrives p s fun u => Runs link (sp + word 16) g u ∧
      Stored b (encodeBitVecLE 4 (v.setWidth 32)) u.mem ∧
      Bench p H layout w sp g depth I start first [(8, 8, link)] cost msg u.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [run.stack, show sp + word 8 - 8 = sp + word 0 from below_frame sp 0]
  refine Kept.spill user k code 0 8 (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  simp only [show sp + word 0 = sp from BitVec.add_zero sp]
  go_step text run []
  go_spill user code k text 24 8
  go_step text run []
  rw [ite_eq_right (by simpa using receiver)]
  go_step text run [r1]
  rw [ite_eq_right (by decide)]
  go_step text run [r3]
  refine h.fill user k code own stored_nil (encodeBitVecLE 4 (v.setWidth 32))
    (encodeBitVecLE_length 4 _)
    (add_zero_word b).symm (number32 (x := ⟨v.setWidth 32⟩) (by simpa using value)) (by decide)
    (by decide)
    fun q h k text stored => ?_
  go_step text run [known% k 8 8 link]
  exact ⟨by simpa [word] using k.get user 0 8 (by decide), k.get user 8 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, stored, h⟩

/-- PutUint64 stores the word and returns. -/
theorem store64 {v : Word}
    (h : Bench p H layout w sp g depth I start first [(8, 8, link)] cost msg s.mem)
    (code : Linked p I start (btcdAMD64PutUint64Base, btcdAMD64PutUint64)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs btcdAMD64PutUint64Base (sp + word 8) g s)
    (own : (b, 8) ∈ w.owns) (receiver : s.regs 0 ≠ 0) (r3 : s.regs 3 = b) (r1 : s.regs 1 = 8)
    (value : s.regs 6 = v) :
    CheckedArrives p s fun u => Runs link (sp + word 16) g u ∧
      Stored b (encodeBitVecLE 8 v) u.mem ∧
      Bench p H layout w sp g depth I start first [(8, 8, link)] cost msg u.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [run.stack, show sp + word 8 - 8 = sp + word 0 from below_frame sp 0]
  refine Kept.spill user k code 0 8 (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  simp only [show sp + word 0 = sp from BitVec.add_zero sp]
  go_step text run []
  go_spill user code k text 24 8
  go_step text run []
  rw [ite_eq_right (by simpa using receiver)]
  go_step text run [r1]
  rw [ite_eq_right (by decide)]
  go_step text run [r3]
  refine h.fill user k code own stored_nil (encodeBitVecLE 8 v)
    (encodeBitVecLE_length 8 _)
    (add_zero_word b).symm (number64 (x := ⟨v⟩) value) (by decide) (by decide)
    fun q h k text stored => ?_
  go_step text run [known% k 8 8 link]
  exact ⟨by simpa [word] using k.get user 0 8 (by decide), k.get user 8 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, stored, h⟩

end Put

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {n : Integer} {b v : Word}
  {depth : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of the method for one of the integers stores its bytes and returns. -/
theorem put_run (enter : GoEnter p H depth 24 (Integer.put n).1 (Integer.put n).2 I start s)
    (user : Canonical p)
    (code : Linked p I start (Integer.put n)) (deep : 8 ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 24⟩ I w msg s.mem) (own : (b, n.width) ∈ w.owns)
    (receiver : s.regs 0 ≠ 0) (r3 : s.regs 3 = b) (r1 : s.regs 1 = word n.width)
    (value : (s.regs 6).setWidth (8 * n.width) = v.setWidth (8 * n.width)) :
    Served p lib (fun t => Back s t ∧ Stored b (n.encode v) t.mem ∧
      Wired p H w 16 0 msg s t) s := by
  obtain ⟨sp, _, run, bench, close⟩ := Bench.place (L := Put.layout) (d := 0) enter desk
    (show 8 + 0 ≤ depth by omega) (by decide)
  have block : CheckedArrives p s fun u => Runs (readLE s.mem (s.regs 4) 8) (sp + word 16)
      (s.regs 14) u ∧ Stored b (n.encode v) u.mem ∧
      Bench p H Put.layout w sp (s.regs 14) 0 I start s.mem
        [(8, 8, readLE s.mem (s.regs 4) 8)] 0 msg u.mem := by
    cases n
    · exact Put.store bench code user enter.canonical run own receiver r3 r1 value
    · exact Put.store bench code user enter.canonical run own receiver r3 r1 value
    exact Put.store64 bench code user enter.canonical run own receiver r3 r1
      (by simpa [Wire.Integer.width] using value)
  exact Served.block block fun t ⟨run, stored, h⟩ =>
    .done ⟨(close h run).1, stored, (close h run).2⟩

end BtcLean.Impl.ISA.X86.Wire
