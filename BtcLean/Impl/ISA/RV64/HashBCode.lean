import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.RV64.BufferFrame
import BtcLean.Impl.ISA.RV64.HashStubs
import BtcLean.Impl.ISA.TaprootImages

/-!
  # The code of chainhash.HashB on RV64

  HashB takes an array of 32 bytes from the heap, calls sha256.Sum256 for its
  argument and copies the digest from its frame to the array.

  Checked claims:
  * Each block ends at a call with the registers of that call, or at the
    return with a slice of the array.
-/

namespace BtcLean.Impl.ISA.RV64.HashB

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.RV64.Stub (newJump new_stub singleJump single_stub)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64HashBBase

/-- The frame of the function and its three argument slots. -/
abbrev layout : Layout := ⟨72, 24⟩

/-- The saved argument. -/
abbrev saved (ptr len cap link : Word) : Fields :=
  [(96, 8, cap), (80, 8, ptr), (88, 8, len), (0, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g o ptr len cap link : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The function saves its argument and asks for an array of 32 bytes. -/
theorem alloc (b : On [] cost s.mem) (code : Linked p I start (here, btcdRV64HashB))
    (jump : Linked p I start newJump) (run : Runs here (sp + word 72) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = ptr) (r11 : s.regs 11 = len)
    (r12 : s.regs 12 = cap) :
    CheckedArrives p s fun u => On (saved ptr len cap link) cost u.mem ∧
      Enters btcdRV64NewObjectBase (here + 56) sp g u.mem u ∧
      u.regs 10 = btcdRV64Bytes32TypeBase := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 72 72 back
  rv_step text run [r11]
  desk_put code b text 88 len rfl
  rv_step text run [r10]
  desk_put code b text 80 ptr rfl
  rv_step text run [r12]
  desk_put code b text 96 cap rfl
  rv_step text run []
  refine from_pc (a := newJump.1) (by dsimp only; decide) ?_
  refine new_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, rfl, run.thread⟩, rfl, rfl⟩,
    show here + 2218544#64 = btcdRV64Bytes32TypeBase by decide⟩

/-- The function hashes its argument. -/
theorem digest (b : On (saved ptr len cap link) cost s.mem)
    (code : Linked p I start (here, btcdRV64HashB)) (jump : Linked p I start singleJump)
    (run : Runs (here + 56) sp g s) (r10 : s.regs 10 = o) :
    CheckedArrives p s fun u => On [(64, 8, o), (0, 8, link)] cost u.mem ∧
      Enters btcdRV64Sha256Base (here + 68) sp g u.mem u ∧ u.regs 10 = ptr ∧ u.regs 11 = len ∧
      u.regs 12 = cap := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  desk_put code b text 64 o rfl
  rv_step text run [slot% b 80 8 ptr, slot% b 88 8 len, slot% b 96 8 cap]
  desk_forget b [(64, 8, o), (0, 8, link)]
  refine ⟨b.kept.load 80 (by decide) rfl, b.kept.load 88 (by decide) rfl,
    b.kept.load 96 (by decide) rfl, ?_⟩
  refine from_pc (a := singleJump.1) (by dsimp only; decide) ?_
  refine single_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The function copies the digest to the array and returns a slice of it. -/
theorem leave (b : On [(64, 8, o), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64HashB)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 68) sp g s) (own : GoOwned p H ⟨sp, depth, layout.top⟩ I o 32 s.mem)
    (free : ∀ i, i < 32 → ¬H.live first (o + word i)) :
    CheckedArrives p s fun u => Runs link (sp + word 72) g u ∧
      On [(64, 8, o), (0, 8, link)] cost u.mem ∧ H.Grown 0 s.mem u.mem ∧
      ShaReply.argument u.mem o 32 = ShaReply.argument s.mem (sp + word 8) 32 ∧
      u.regs 10 = o ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have part := code.part (sub := ByteLoop.fromLow) 78 (by decide) (by decide) (by decide +kernel)
  refine from_pc run.pc ?_
  rv_step text 78 run [slot% b 64 8 o]
  refine ⟨b.kept.load 64 (by decide) rfl, ?_⟩
  refine from_pc (a := here + word 78) rfl ?_
  refine CheckedArrives.next (b.send (off := 8) (o := o) part (ByteLoop.roundLow part.1) rfl rfl
    (by rw [BitVec.add_assoc]; rfl) run.stack run.thread (by decide) own free)
    fun u ⟨run, keep, b, grown, same⟩ => ?_
  have text := code.now b.kept.frame
  dsimp only at text same grown
  have ⟨saved, access⟩ := b.kept.saved (link := link) (by field_mem)
  refine from_pc (a := here + 150#64) (run.pc.trans (by decide)) ?_
  rv_step text run [slot% b 64 8 o, saved, even]
  exact ⟨b.kept.load 64 (by decide) rfl, access, ⟨rfl, rfl, run.thread⟩, b, grown, same, trivial,
    trivial⟩

end BtcLean.Impl.ISA.RV64.HashB
