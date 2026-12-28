import BtcLean.Impl.ISA.RV64.TagHashCode

/-!
  # The code of TaggedHash around the SHA-256 calls on RV64

  After the reset TaggedHash writes the digest of the tag twice and then the
  message to its SHA-256 state. It closes the state and copies the result to a
  new hash.

  Checked claims:
  * Every block between two calls runs, for a list of one message.
-/

namespace BtcLean.Impl.ISA.RV64.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.RV64.Stub (newJump new_stub)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g a list link : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The function feeds the digest of the tag to the state for the first time. -/
theorem feed (b : On l cost s.mem) (code : Linked p I start (here, btcdRV64TaggedHash))
    (jump : Linked p I start writeJump) (run : Runs (here + 504) sp g s) :
    CheckedArrives p s fun u => On l cost u.mem ∧ u.mem = s.mem ∧
      Enters btcdRV64ShaWriteBase (here + 518) sp g u.mem u ∧ u.regs 10 = sp + word 152 ∧
      u.regs 11 = sp + word 64 ∧ u.regs 12 = 32 ∧ u.regs 13 = 32 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 648 run []
  refine from_pc (a := writeJump.1) (by dsimp only; decide) ?_
  refine write_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, rfl, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The function feeds the digest of the tag to the state once more. -/
theorem again (b : On l cost s.mem) (code : Linked p I start (here, btcdRV64TaggedHash))
    (jump : Linked p I start writeJump) (run : Runs (here + 518) sp g s) :
    CheckedArrives p s fun u => On l cost u.mem ∧ u.mem = s.mem ∧
      Enters btcdRV64ShaWriteBase (here + 532) sp g u.mem u ∧ u.regs 10 = sp + word 152 ∧
      u.regs 11 = sp + word 64 ∧ u.regs 12 = 32 ∧ u.regs 13 = 32 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  refine from_pc (a := writeJump.1) (by dsimp only; decide) ?_
  refine write_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, rfl, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The function feeds the only message to the state. -/
theorem message {v : Nat → Word}
    (b : On (state v ++ [(328, 8, list), (336, 8, 1), (0, 8, link)]) cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (jump : Linked p I start writeJump)
    (run : Runs (here + 532) sp g s) (even : list.toNat % 8 = 0)
    (row : Source p H ⟨sp, depth, layout.top⟩ first list 24) :
    CheckedArrives p s fun u =>
      On (state v ++ [(280, 8, list), (144, 8, 0), (336, 8, 1), (0, 8, link)]) cost u.mem ∧
      Enters btcdRV64ShaWriteBase (here + 562) sp g u.mem u ∧ u.regs 10 = sp + word 152 ∧
      u.regs 11 = readLE first list 8 ∧ u.regs 12 = readLE first (list + word 8) 8 ∧
      u.regs 13 = readLE first (list + word 16) 8 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [slot% b 328 8 list]
  refine ⟨b.kept.load 328 (by decide) rfl, ?_⟩
  refine from_pc (a := here + 570#64) rfl ?_
  rv_step text run [slot% b 336 8 1]
  refine ⟨b.kept.load 336 (by decide) rfl, ?_⟩
  rw [ite_eq_left (by decide)]
  refine from_pc (a := here + 540#64) rfl ?_
  rv_step text run []
  desk_put code b text 144 0 rfl
  rv_step text run []
  desk_put code b text 280 list rfl
  have r0 := b.field row 0 8 (by decide)
  have r1 := b.field row 8 8 (by decide)
  have r2 := b.field row 16 8 (by decide)
  rw [show list + word 0 = list from BitVec.add_zero list] at r0
  rv_step text run [r0]
  have field (off : Nat) (fits : off + 8 ≤ 24) (step : off % 8 = 0) :
      DataAccess p.readable (list + word off) 8 := by
    refine ⟨?_, row.1.field off 8 fits⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have f0 := field 0 (by decide) rfl
  rw [show list + word 0 = list from BitVec.add_zero list] at f0
  desk_forget b (state v ++ [(280, 8, list), (144, 8, 0), (336, 8, 1), (0, 8, link)])
  refine ⟨f0, field 8 (by decide) rfl, field 16 (by decide) rfl, ?_⟩
  refine from_pc (a := writeJump.1) (by dsimp only; decide) ?_
  refine write_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, r1, r2⟩

/-- There is no other message, so the function closes the state. -/
theorem close (b : On [(280, 8, list), (144, 8, 0), (336, 8, 1), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (jump : Linked p I start sumJump)
    (run : Runs (here + 562) sp g s) :
    CheckedArrives p s fun u => On [(0, 8, link)] cost u.mem ∧ u.mem = s.mem ∧
      Enters btcdRV64ShaSumBase (here + 588) sp g u.mem u ∧ u.regs 10 = sp + word 152 ∧
      u.regs 11 = 0 ∧ u.regs 12 = 0 ∧ u.regs 13 = 0 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [slot% b 280 8 list, slot% b 144 8 0, slot% b 336 8 1]
  refine ⟨b.kept.load 280 (by decide) rfl, b.kept.load 144 (by decide) rfl,
    b.kept.load 336 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by decide)]
  refine from_pc (a := here + 576#64) rfl ?_
  rv_step text run []
  desk_forget b [(0, 8, link)]
  refine from_pc (a := sumJump.1) (by dsimp only; decide) ?_
  refine sum_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, rfl, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The function saves the slice with the digest and asks for a new hash. -/
theorem alloc (b : On [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (jump : Linked p I start newJump)
    (run : Runs (here + 588) sp g s) :
    CheckedArrives p s fun u =>
      On [(136, 8, s.regs 12), (128, 8, s.regs 11), (272, 8, s.regs 10), (0, 8, link)] cost
        u.mem ∧
      Enters btcdRV64NewObjectBase (here + 606) sp g u.mem u ∧ u.regs 10 = GoType.hash.base := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  desk_put code b text 272 (s.regs 10) rfl
  rv_step text run []
  desk_put code b text 128 (s.regs 11) rfl
  rv_step text run []
  desk_put code b text 136 (s.regs 12) rfl
  rv_step text run []
  refine from_pc (a := newJump.1) (by dsimp only; decide) ?_
  refine new_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + 2461568#64 = btcdRV64SingleTypeBase by decide⟩

/-- The function copies the digest to the new hash. -/
theorem fill {src size room : Word}
    (b : On [(136, 8, room), (128, 8, size), (272, 8, src), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (run : Runs (here + 606) sp g s) :
    CheckedArrives p s fun u => On [(288, 8, s.regs 10), (0, 8, link)] cost u.mem ∧
      Enters btcdRV64HashSetBytesBase (here + 618) sp g u.mem u ∧ u.regs 10 = s.regs 10 ∧
      u.regs 11 = src ∧ u.regs 12 = size := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  desk_put code b text 288 (s.regs 10) rfl
  rv_step text run [slot% b 272 8 src, slot% b 128 8 size, slot% b 136 8 room]
  desk_forget b [(288, 8, s.regs 10), (0, 8, link)]
  exact ⟨b.kept.load 272 (by decide) rfl, b.kept.load 128 (by decide) rfl,
    b.kept.load 136 (by decide) rfl, _, .refl, b,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The function returns the address of the hash, because the copy had no
error. -/
theorem leave (b : On [(288, 8, a), (0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 618) sp g s) (ok : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      Runs link (sp + word 296) g u ∧ u.regs 10 = a ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨saved, access⟩ := b.kept.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [ok]
  rw [ite_eq_left (by decide)]
  refine from_pc (a := here + 628#64) rfl ?_
  rv_step text run [slot% b 288 8 a, saved, even]
  exact ⟨b.kept.load 288 (by decide) rfl, access, ⟨rfl, rfl, run.thread⟩, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.TagHash
