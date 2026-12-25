import BtcLean.Impl.ISA.RV64.WireHeld
import BtcLean.Impl.ISA.RV64.WireWriters

/-!
  # The blocks of WriteTxOut on RV64

  WriteTxOut gets a buffer, defers its return and passes its arguments to
  WriteTxOutBuf.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.TxOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs Enters Layout)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64WriteTxOutBase

/-- The frame of the routine and its four argument slots. -/
abbrev layout : Layout := ⟨160, 32⟩

/-- The arguments that the routine saves. -/
abbrev saved (row tab digest link : Word) : Fields :=
  [(168, 8, tab), (176, 8, digest), (192, 8, row), (0, 8, link)]

/-- The words of the frame while the body runs. The closure of the deferred
function starts at the offset 88. -/
abbrev armed (sp chan b row tab digest link : Word) : Fields :=
  [(152, 8, sp + word 88), (104, 8, b), (120, 8, 8), (112, 8, 8), (96, 8, chan),
    (88, 8, btcdRV64WriteTxOutDeferBase)] ++ saved row tab digest link

variable {p : Permissions} {H : GoHeap} {S : Spot} {b row tab digest link chan : Word} {s : State}

/-- The instruction names the channel by its distance. -/
theorem cell_at : here + 8163824#64 = btcdRV64BinarySerializer := by decide

/-- The instructions name the deferred function by its distance. -/
theorem defer_at : here + 256#64 = btcdRV64WriteTxOutDeferBase := by decide

/-- The routine saves its arguments. -/
theorem enter (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut))
    (run : Runs here (S.sp + word 160) S.g s) (back : s.regs 1 = link)
    (r10 : s.regs 10 = tab) (r11 : s.regs 11 = digest) (r14 : s.regs 14 = row) :
    CheckedArrives p s fun u => Runs (here + 62) S.sp S.g u ∧
      Held p H layout S s.mem (saved row tab digest link) u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 160 128 back
  rv_step text run []
  wire_lose code k text 152 8
  rv_step text run []
  wire_lose code k text 184 4
  rv_step text run []
  wire_lose code k text 188 4
  rv_step text run [r14]
  wire_put code k text 192 row rfl
  rv_step text run [r11]
  wire_put code k text 176 digest rfl
  rv_step text run [r10]
  wire_put code k text 168 tab rfl
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, k⟩

/-- The routine asks the pool for a buffer. The header of the slice goes to the
offset 128. -/
theorem ask (h : Held p H layout S s.mem (saved row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut))
    (jump : Linked p S.I S.start (btcdRV64SelectRecvTrampolineBase, btcdRV64SelectRecvTrampoline))
    (run : Runs (here + 62) S.sp S.g s)
    (cell : Span (fun x => p.readable x ∧ S.I x) btcdRV64BinarySerializer 8) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem (saved row tab digest link) m ∧
      Enters btcdRV64SelectRecvBase (here + 90) S.sp S.g m u ∧ u.regs 10 = S.sp + word 128 ∧
      u.regs 11 = readLE S.start btcdRV64BinarySerializer 8 := by
  have ex := code.1
  have hop := jump.1
  have k := h
  have text := k.now code
  dsimp only at text ex hop
  refine from_pc run.pc ?_
  rv_step text run []
  wire_lose code k text 71 1
  rv_step text run []
  wire_lose code k text 72 8
  rv_step text run []
  wire_lose code k text 80 8
  rv_step text run []
  rw [cell_at]
  have chan : readLE _ btcdRV64BinarySerializer 8 = readLE S.start btcdRV64BinarySerializer 8 :=
    k.kept.frame.read (cell.mono fun _ h => h.2)
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  simp only [chan]
  wire_lose code k text 128 8
  rv_step text run []
  wire_lose code k text 136 8
  rv_step text run []
  wire_lose code k text 144 8
  rv_step text run []
  have stub := k.now jump
  dsimp only at stub
  rv_step stub run []
  exact ⟨_, .refl, _, k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The pool had no buffer, so the routine allocates one. -/
theorem miss {m : Memory} (h : Held p H layout S m (saved row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut))
    (jump : Linked p S.I S.start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (run : Runs (here + 90) S.sp S.g s) (none : s.regs 10 &&& 255 = 0) :
    CheckedArrives p s fun u => Enters btcdRV64MakeSliceBase (here + 122) S.sp S.g s.mem u ∧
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
    show here + (106#64 + (2048000 + -626)) = btcdRV64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine uses the new slice. -/
theorem made {m : Memory} (h : Held p H layout S m (saved row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (run : Runs (here + 122) S.sp S.g s) :
    CheckedArrives p s fun u => Runs (here + 126) S.sp S.g u ∧ u.regs 5 = s.regs 10 ∧
      u.regs 6 = 8 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 126 run []
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩

/-- The routine uses the slice from the pool. -/
theorem hit {m : Memory} (h : Held p H layout S m (saved row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (run : Runs (here + 90) S.sp S.g s)
    (some' : s.regs 10 &&& 255 ≠ 0) (cap : readLE s.mem (S.sp + word 144) 8 = 8) :
    CheckedArrives p s fun u => Runs (here + 126) S.sp S.g u ∧
      u.regs 5 = readLE s.mem (S.sp + word 128) 8 ∧ u.regs 6 = 8 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cap : readLE s.mem (S.sp + 144) 8 = 8 := cap
  rv_step text run []
  rw [ite_eq_right (by simpa using some')]
  rv_step text 126 run [cap]
  exact ⟨h.kept.load 128 (by decide) (by decide), h.kept.load 144 (by decide) (by decide), _,
    .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl, rfl⟩

/-- The routine stores the slice in its frame. -/
theorem store (h : Held p H layout S s.mem (saved row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (run : Runs (here + 126) S.sp S.g s)
    (r5 : s.regs 5 = b) (r6 : s.regs 6 = 8) :
    CheckedArrives p s fun u => Runs (here + 140) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧
      u.regs 16 = 8 ∧ Held p H layout S s.mem (saved row tab digest link) u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r6]
  rw [ite_eq_right (by decide)]
  rv_step text run []
  wire_lose code k text 128 8
  rv_step text run []
  wire_lose code k text 136 8
  rv_step text run []
  wire_lose code k text 144 8
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r6, rfl, k⟩

/-- The routine defers the return of the buffer. -/
theorem arm (h : Held p H layout S s.mem (saved row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (run : Runs (here + 140) S.sp S.g s)
    (r5 : s.regs 5 = b) (r6 : s.regs 6 = 8) (r16 : s.regs 16 = 8)
    (cell : Span (fun x => p.readable x ∧ S.I x) btcdRV64BinarySerializer 8) :
    CheckedArrives p s fun u => Runs (here + 178) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧
      u.regs 16 = 8 ∧ Held p H layout S s.mem (armed S.sp
        (readLE S.start btcdRV64BinarySerializer 8) b row tab digest link) u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  have chan : readLE s.mem btcdRV64BinarySerializer 8 = readLE S.start btcdRV64BinarySerializer 8 :=
    k.kept.frame.read (cell.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [cell_at, chan]
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  wire_put code k text 88 btcdRV64WriteTxOutDeferBase defer_at
  rv_step text run []
  wire_put code k text 96 (readLE S.start btcdRV64BinarySerializer 8) rfl
  rv_step text run [r16]
  wire_put code k text 112 8 rfl
  rv_step text run [r6]
  wire_put code k text 120 8 rfl
  rv_step text run [r5]
  wire_put code k text 104 b rfl
  rv_step text run []
  wire_put code k text 152 (S.sp + word 88) rfl
  rv_step text run []
  wire_lose code k text 71 1
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r6, r16, k⟩

/-- The routine passes its own arguments and the buffer to WriteTxOutBuf. -/
theorem body {m : Memory} (h : Held p H layout S m (armed S.sp chan b row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (run : Runs (here + 178) S.sp S.g s)
    (r5 : s.regs 5 = b) (r6 : s.regs 6 = 8) (r16 : s.regs 16 = 8) :
    CheckedArrives p s fun u => Enters btcdRV64WriteTxOutBufBase (here + 198) S.sp S.g s.mem u ∧
      u.regs 10 = tab ∧ u.regs 11 = digest ∧ u.regs 14 = row ∧ u.regs 15 = b ∧ u.regs 16 = 8 ∧
      u.regs 17 = 8 := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  have k := h.kept
  rv_step text run [rv_known% k 168 8 tab, rv_known% k 176 8 digest, rv_known% k 192 8 row, r5,
    r6]
  exact ⟨k.load 168 (by decide) (by decide), k.load 176 (by decide) (by decide),
    k.get 184 4 (by decide) (by decide) (by decide) (by decide),
    k.get 188 4 (by decide) (by decide) (by decide) (by decide),
    k.load 192 (by decide) (by decide), _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl, r16, rfl⟩

/-- The routine keeps the results of WriteTxOutBuf and runs the deferred
function. -/
theorem settle (h : Held p H layout S s.mem (armed S.sp chan b row tab digest link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (run : Runs (here + 198) S.sp S.g s)
    (ok : s.regs 10 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem ((72, 8, 0) :: armed S.sp chan b row tab digest link) m ∧
      Enters btcdRV64WriteTxOutDeferBase (here + 216) S.sp S.g m u ∧
      u.regs 26 = S.sp + word 88 := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [ok]
  wire_put code k text 72 0 rfl
  rv_step text run []
  wire_lose code k text 80 8
  rv_step text run []
  wire_lose code k text 71 1
  have k' := k.kept
  have closure : readLE _ (S.sp + word 88) 8 = btcdRV64WriteTxOutDeferBase :=
    k'.holds (88, 8, _) (by field_mem)
  rv_step text run [rv_known% k' 152 8 (S.sp + word 88), closure]
  exact ⟨k'.load 152 (by decide) (by decide), k'.load 88 (by decide) (by decide), _, .refl, _, k,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- The routine returns the error of WriteTxOutBuf. -/
theorem leave {m : Memory} (h : Held p H layout S m [(72, 8, 0), (0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64WriteTxOut)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 216) S.sp S.g s) :
    CheckedArrives p s fun u => Runs link (S.sp + word 160) S.g u ∧ u.regs 10 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  have k := h.kept
  have ⟨back, read⟩ := k.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [back, rv_known% k 72 8 0, even]
  exact ⟨k.load 72 (by decide) (by decide), k.load 80 (by decide) (by decide), read,
    ⟨rfl, rfl, run.thread⟩, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Wire.TxOut
