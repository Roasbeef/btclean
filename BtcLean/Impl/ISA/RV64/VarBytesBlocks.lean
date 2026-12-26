import BtcLean.Impl.ISA.RV64.WireHeld
import BtcLean.Impl.ISA.RV64.WireWriters

/-!
  # The blocks of WriteVarBytes on RV64

  WriteVarBytes gets a buffer, defers its return and passes its arguments to
  WriteVarBytesBuf.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.VarBytes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs Enters Layout)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64WriteVarBytesBase

/-- The frame of the routine and its six argument slots. -/
abbrev layout : Layout := ⟨176, 48⟩

/-- The arguments of the routine: the writer and a slice of `n` bytes at
`src`. -/
structure Input where
  /-- The method table. -/
  tab : Word
  /-- The digest. -/
  digest : Word
  /-- The bytes. -/
  src : Word
  /-- Their number. -/
  n : Nat
  /-- The capacity of the slice. -/
  cap : Word

/-- The arguments in their registers. The writers ignore the protocol
version. -/
def Input.Args (a : Input) (s : State) : Prop :=
  s.regs 10 = a.tab ∧ s.regs 11 = a.digest ∧ s.regs 13 = a.src ∧ s.regs 14 = word a.n ∧
    s.regs 15 = a.cap

/-- The arguments that the routine saves. -/
abbrev saved (a : Input) (link : Word) : Fields :=
  [(224, 8, a.cap), (184, 8, a.tab), (192, 8, a.digest), (208, 8, a.src), (216, 8, word a.n),
    (0, 8, link)]

/-- The words of the frame while the body runs. The closure of the deferred
function starts at the offset 104. -/
abbrev armed (sp chan b : Word) (a : Input) (link : Word) : Fields :=
  [(168, 8, sp + word 104), (120, 8, b), (136, 8, 8), (128, 8, 8), (112, 8, chan),
    (104, 8, btcdRV64WriteVarBytesDeferBase)] ++ saved a link

variable {p : Permissions} {H : GoHeap} {S : Spot} {b link chan : Word} {a : Input} {s : State}

/-- The first load names the channel by its distance. -/
theorem cell_at : here + (76#64 + (8220672 + -340)) = btcdRV64BinarySerializer := by decide

/-- The second load names the channel by its distance. -/
theorem cell_again : here + (146#64 + (8220672 + -410)) = btcdRV64BinarySerializer := by decide

/-- The instructions name the deferred function by its distance. -/
theorem defer_at : here + 264#64 = btcdRV64WriteVarBytesDeferBase := by decide

/-- The routine saves its arguments. -/
theorem enter (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes))
    (run : Runs here (S.sp + word 176) S.g s) (back : s.regs 1 = link) (args : a.Args s) :
    CheckedArrives p s fun u => Runs (here + 68) S.sp S.g u ∧
      Held p H layout S s.mem (saved a link) u.mem := by
  obtain ⟨r10, r11, r13, r14, r15⟩ := args
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 176 128 back
  rv_step text run []
  wire_lose code k text 168 8
  rv_step text run []
  wire_lose code k text 200 4
  rv_step text run [r14]
  wire_put code k text 216 (word a.n) rfl
  rv_step text run [r13]
  wire_put code k text 208 a.src rfl
  rv_step text run [r11]
  wire_put code k text 192 a.digest rfl
  rv_step text run [r10]
  wire_put code k text 184 a.tab rfl
  rv_step text run [r15]
  wire_put code k text 224 a.cap rfl
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, k⟩

/-- The routine asks the pool for a buffer. The header of the slice goes to the
offset 144. -/
theorem ask (h : Held p H layout S s.mem (saved a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes))
    (jump : Linked p S.I S.start (btcdRV64SelectRecvTrampolineBase, btcdRV64SelectRecvTrampoline))
    (run : Runs (here + 68) S.sp S.g s)
    (cell : Span (fun x => p.readable x ∧ S.I x) btcdRV64BinarySerializer 8) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem (saved a link) m ∧
      Enters btcdRV64SelectRecvBase (here + 96) S.sp S.g m u ∧ u.regs 10 = S.sp + word 144 ∧
      u.regs 11 = readLE S.start btcdRV64BinarySerializer 8 := by
  have ex := code.1
  have hop := jump.1
  have k := h
  have text := k.now code
  dsimp only at text ex hop
  refine from_pc run.pc ?_
  rv_step text run []
  wire_lose code k text 87 1
  rv_step text run []
  wire_lose code k text 88 8
  rv_step text run []
  wire_lose code k text 96 8
  rv_step text run []
  rw [cell_at]
  have chan : readLE _ btcdRV64BinarySerializer 8 = readLE S.start btcdRV64BinarySerializer 8 :=
    k.kept.frame.read (cell.mono fun _ h => h.2)
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  simp only [chan]
  wire_lose code k text 144 8
  rv_step text run []
  wire_lose code k text 152 8
  rv_step text run []
  wire_lose code k text 160 8
  rv_step text run []
  have stub := k.now jump
  dsimp only at stub
  rv_step stub run []
  exact ⟨_, .refl, _, k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The pool had no buffer, so the routine allocates one. -/
theorem miss {m : Memory} (h : Held p H layout S m (saved a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes))
    (jump : Linked p S.I S.start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (run : Runs (here + 96) S.sp S.g s) (none : s.regs 10 &&& 255 = 0) :
    CheckedArrives p s fun u => Enters btcdRV64MakeSliceBase (here + 128) S.sp S.g s.mem u ∧
      u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = 8 ∧ u.regs 12 = 8 := by
  have ex := code.1
  have hop := jump.1
  have text := h.now code
  have stub := h.now jump
  dsimp only at text ex stub hop
  refine from_pc run.pc ?_
  rv_step text run [none]
  rw [ite_eq_left (by decide)]
  rv_step text run []
  rv_step stub run []
  exact ⟨_, .refl, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + (112#64 + (2105344 + -1392)) = btcdRV64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine uses the new slice. -/
theorem made {m : Memory} (h : Held p H layout S m (saved a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes))
    (run : Runs (here + 128) S.sp S.g s) :
    CheckedArrives p s fun u => Runs (here + 132) S.sp S.g u ∧ u.regs 5 = s.regs 10 ∧
      u.regs 6 = 8 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 132 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩

/-- The routine uses the slice from the pool. -/
theorem hit {m : Memory} (h : Held p H layout S m (saved a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes)) (run : Runs (here + 96) S.sp S.g s)
    (some' : s.regs 10 &&& 255 ≠ 0) (cap : readLE s.mem (S.sp + word 160) 8 = 8) :
    CheckedArrives p s fun u => Runs (here + 132) S.sp S.g u ∧
      u.regs 5 = readLE s.mem (S.sp + word 144) 8 ∧ u.regs 6 = 8 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cap : readLE s.mem (S.sp + 160) 8 = 8 := cap
  rv_step text run []
  rw [ite_eq_right (by simpa using some')]
  rv_step text 132 run [cap]
  exact ⟨h.kept.load 144 (by decide) (by decide), h.kept.load 160 (by decide) (by decide), _,
    .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩

/-- The routine stores the slice in its frame. -/
theorem store (h : Held p H layout S s.mem (saved a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes)) (run : Runs (here + 132) S.sp S.g s)
    (r5 : s.regs 5 = b) (r6 : s.regs 6 = 8) :
    CheckedArrives p s fun u => Runs (here + 146) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧
      u.regs 17 = 8 ∧ Held p H layout S s.mem (saved a link) u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r6]
  rw [ite_eq_right (by decide)]
  rv_step text run []
  wire_lose code k text 144 8
  rv_step text run []
  wire_lose code k text 152 8
  rv_step text run []
  wire_lose code k text 160 8
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r6, rfl, k⟩

/-- The routine defers the return of the buffer. -/
theorem arm (h : Held p H layout S s.mem (saved a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes)) (run : Runs (here + 146) S.sp S.g s)
    (r5 : s.regs 5 = b) (r6 : s.regs 6 = 8) (r17 : s.regs 17 = 8)
    (cell : Span (fun x => p.readable x ∧ S.I x) btcdRV64BinarySerializer 8) :
    CheckedArrives p s fun u => Runs (here + 184) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧
      u.regs 17 = 8 ∧ Held p H layout S s.mem (armed S.sp
        (readLE S.start btcdRV64BinarySerializer 8) b a link) u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  have chan : readLE s.mem btcdRV64BinarySerializer 8 = readLE S.start btcdRV64BinarySerializer 8 :=
    k.kept.frame.read (cell.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [cell_again, chan]
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  wire_put code k text 104 btcdRV64WriteVarBytesDeferBase defer_at
  rv_step text run []
  wire_put code k text 112 (readLE S.start btcdRV64BinarySerializer 8) rfl
  rv_step text run [r17]
  wire_put code k text 128 8 rfl
  rv_step text run [r6]
  wire_put code k text 136 8 rfl
  rv_step text run [r5]
  wire_put code k text 120 b rfl
  rv_step text run []
  wire_put code k text 168 (S.sp + word 104) rfl
  rv_step text run []
  wire_lose code k text 87 1
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r6, r17, k⟩

/-- The routine passes its own arguments and the buffer to WriteVarBytesBuf. -/
theorem body {m : Memory} (h : Held p H layout S m (armed S.sp chan b a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes)) (run : Runs (here + 184) S.sp S.g s)
    (r5 : s.regs 5 = b) (r6 : s.regs 6 = 8) (r17 : s.regs 17 = 8) :
    CheckedArrives p s fun u =>
      Enters btcdRV64WriteVarBytesBufBase (here + 206) S.sp S.g s.mem u ∧ a.Args u ∧
        u.regs 16 = b ∧ u.regs 17 = 8 ∧ u.regs 8 = 8 := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  have k := h.kept
  rv_step text run [rv_known% k 184 8 a.tab, rv_known% k 192 8 a.digest, rv_known% k 208 8 a.src,
    rv_known% k 216 8 (word a.n), rv_known% k 224 8 a.cap, r5, r6]
  exact ⟨k.load 184 (by decide) (by decide), k.load 192 (by decide) (by decide),
    k.get 200 4 (by decide) (by decide) (by decide) (by decide),
    k.load 208 (by decide) (by decide), k.load 216 (by decide) (by decide),
    k.load 224 (by decide) (by decide), _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl,
    r17, rfl⟩

/-- The routine keeps the results of WriteVarBytesBuf and runs the deferred
function. -/
theorem settle (h : Held p H layout S s.mem (armed S.sp chan b a link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes)) (run : Runs (here + 206) S.sp S.g s)
    (ok : s.regs 10 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem ((88, 8, 0) :: armed S.sp chan b a link) m ∧
      Enters btcdRV64WriteVarBytesDeferBase (here + 224) S.sp S.g m u ∧
      u.regs 26 = S.sp + word 104 := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [ok]
  wire_put code k text 88 0 rfl
  rv_step text run []
  wire_lose code k text 96 8
  rv_step text run []
  wire_lose code k text 87 1
  have k' := k.kept
  have closure : readLE _ (S.sp + word 104) 8 = btcdRV64WriteVarBytesDeferBase :=
    k'.holds (104, 8, _) (by field_mem)
  rv_step text run [rv_known% k' 168 8 (S.sp + word 104), closure]
  exact ⟨k'.load 168 (by decide) (by decide), k'.load 104 (by decide) (by decide), _, .refl, _, k,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- The routine returns the error of WriteVarBytesBuf. -/
theorem leave {m : Memory} (h : Held p H layout S m [(88, 8, 0), (0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteVarBytes)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 224) S.sp S.g s) :
    CheckedArrives p s fun u => Runs link (S.sp + word 176) S.g u ∧ u.regs 10 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  have k := h.kept
  have ⟨back, read⟩ := k.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [back, rv_known% k 88 8 0, even]
  exact ⟨k.load 88 (by decide) (by decide), k.load 96 (by decide) (by decide), read,
    ⟨rfl, rfl, run.thread⟩, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Wire.VarBytes
