import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStores
import BtcLean.Impl.ISA.X86.KeyHashCalls

/-!
  # The blocks of payToPubKeyHashScript on x86-64

  For a program of 20 bytes the function writes `DUP HASH160 DATA_20` to a new
  object, moves it to a larger array, appends the program there, and appends
  `EQUALVERIFY CHECKSIG` in a buffer of its frame.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
-/

namespace BtcLean.Impl.ISA.X86.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64PayToPubKeyHashScriptBase

/-- Its frame and its argument slots. -/
abbrev layout : Layout := ⟨136, 24⟩

variable {p : Permissions} {H : GoHeap} {sp g link src o : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {out : List UInt8}

/-- The function opens its frame and asks for an object of three bytes. -/
theorem enters (h : Kept p H layout sp g depth I start first [(136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 136) g s) (r0 : s.regs 0 = src)
    (r3 : s.regs 3 = 20) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(144, 8, src), (136, 8, link)] cost m ∧
      Enters btcdAMD64NewObjectBase (here + 54) sp g m u ∧ u.regs 0 = btcdAMD64Bytes3TypeBase := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code h text run 136 128 8 [(136, 8, link)]
  have down : ∀ a : Word, a + (word 128 + -128) = a := fun a => by
    rw [word]
    exact BitVec.add_zero a
  simp only [r0, down]
  go_put user code h text 144 8 src rfl
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    by change _ + _ = _; decide⟩

/-- The function writes the first three bytes and asks for a longer array. -/
theorem heads (h : Kept p H layout sp g depth I start first [(144, 8, src), (136, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 54) sp g s) (r0 : s.regs 0 = o)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I o 3 s.mem)
    (free : ∀ i, i < 3 → ¬H.live first (o + word i)) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(144, 8, src), (136, 8, link)] cost m ∧
      Enters btcdAMD64GrowSliceBase (here + 90) sp g m u ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I o 3 m ∧ Stored o [0x76, 0xa9, 0x14] m ∧
      u.regs 0 = o ∧ (u.regs 3 = 23 ∧ u.regs 1 = 3 ∧ u.regs 7 = 20) ∧
      u.regs 6 = btcdAMD64ByteTypeBase := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  refine h.extend user code own free (out := []) (fun i hi => by cases hi) [0x76] rfl
    (BitVec.add_zero o).symm (fun i hi => ?_) (by decide) (by decide) fun m1 h text own held => ?_
  · obtain rfl : i = 0 := by simpa using hi
    rfl
  go_step text run [r0]
  refine h.extend user code own free held [0xa9, 0x14] rfl rfl (fun i hi => ?_) (by decide)
    (by decide) fun m2 h text own held => ?_
  · have : i = 0 ∨ i = 1 := by
      simp at hi
      omega
    rcases this with rfl | rfl <;> rfl
  go_step text run [r0]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, own, held, r0,
    ⟨rfl, rfl, rfl⟩, by change _ + _ = _; decide⟩

/-- The function asks memmove to append the program. -/
theorem moves (h : Kept p H layout sp g depth I start first [(144, 8, src), (136, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 90) sp g s) (r0 : s.regs 0 = o) (r1 : s.regs 1 = 24) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(80, 8, 24), (120, 8, o), (136, 8, link)] cost m ∧
      Enters btcdAMD64MemmoveBase (here + 122) sp g m u ∧ u.regs 0 = o + word 3 ∧
      u.regs 3 = src ∧ u.regs 1 = word 20 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_put user code h text 120 8 o rfl
  go_step text run [r1]
  go_put user code h text 80 8 24 rfl
  go_step text run [r0, known% h 144 8 src]
  refine ⟨h.get user 144 8 (by decide), ?_⟩
  go_forget h [(80, 8, 24), (120, 8, o), (136, 8, link)]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The array has no room for the last two bytes, so the function asks for the
buffer in its frame. -/
theorem buffers (h : Kept p H layout sp g depth I start first
      [(80, 8, 24), (120, 8, o), (136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 122) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64GrowSliceBufBase (here + 184) sp g s.mem u ∧ u.regs 0 = o ∧
      (u.regs 3 = 25 ∧ u.regs 1 = 24 ∧ u.regs 7 = 2) ∧ u.regs 6 = btcdAMD64ByteTypeBase ∧
      u.regs 8 = sp + word 88 ∧ u.regs 9 = 32 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 80 8 24]
  refine ⟨h.get user 80 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [known% h 120 8 o]
  exact ⟨h.get user 120 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- The function writes the last two bytes and asks for a copy on the heap. -/
theorem tails (h : Kept p H layout sp g depth I start first [(136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 184) sp g s) (r0 : s.regs 0 = sp + word 88)
    (r3 : s.regs 3 = 25) (r1 : s.regs 1 = 32) (held : Stored (sp + word 88) out s.mem)
    (size : out.length = 23) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(136, 8, link)] cost m ∧
      Enters btcdAMD64MoveSliceNoScanBase (here + 232) sp g m u ∧
      Stored (sp + word 88) (out ++ [0x88, 0xac]) m ∧
      (u.regs 0 = 1 ∧ u.regs 3 = sp + word 88 ∧ u.regs 1 = 25 ∧ u.regs 7 = 32) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have place : (25 : Word) + (sp + word 88 + -2) = sp + word 111 := by
    rw [word, word]
    bv_decide
  have whole : sp + 144 - sp = 144 := by bv_decide
  have inside : sp + word 88 - sp = 88 := by
    rw [word]
    bv_decide
  have value : (-21368 : BitVec 16).zeroExtend 64 = (0xac88 : Word) := by decide
  go_step text run [r0, r3, place, value]
  have next : sp + word 111 = sp + word 88 + word out.length := by
    rw [size, BitVec.add_assoc]
    rfl
  have held := stored_append (v := 0xac88) (chunk := [0x88, 0xac]) (k := 2) held rfl
    (fun i hi => by
      have : i = 0 ∨ i = 1 := by
        simp at hi
        omega
      rcases this with rfl | rfl <;> rfl) (by omega)
  rw [← next] at held
  have k := (h.save (w := 0xac88) 111 2 (of_decide_eq_true rfl) (by decide) rfl).forget
    (l' := [(136, 8, link)]) fun _ => .tail _
  refine ⟨h.grant user 111 2 (by decide), ?_⟩
  have text := code.now k.frame
  go_step text run [r0, r3, r1, whole, inside]
  rw [ite_eq_right (by decide)]
  go_step text run [r0, r3, r1]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, held, rfl, rfl, rfl, rfl⟩

/-- The function returns the slice. -/
theorem leaves (h : Kept p H layout sp g depth I start first [(136, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 232) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧ u.regs 7 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  have up : ∀ a : Word, a - (-128 : Word) = a + word 128 := fun a => by
    rw [word]
    bv_decide
  have next : sp + word 128 + 8 = sp + word 136 := BitVec.add_assoc _ _ _
  have last : sp + word 128 + 16#64 = sp + word 144 := BitVec.add_assoc _ _ _
  have back : readLE s.mem (sp + word 136) 8 = link := h.holds (136, 8, link) (.head _)
  simp only [up, next, last, back]
  exact ⟨h.get user 128 8 (by decide), h.get user 136 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.KeyHash
