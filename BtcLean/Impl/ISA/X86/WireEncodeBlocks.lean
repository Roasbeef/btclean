import BtcLean.Impl.ISA.X86.GoParts
import BtcLean.Impl.ISA.X86.WireBody
import BtcLean.Impl.ISA.X86.WireDefer

/-!
  # The blocks of btcEncode's wrapper on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Wire.Encode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Port)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64TxEncodeBase

/-- The frame of the routine and its four argument slots. -/
abbrev layout : Layout := ⟨160, 32⟩

/-- The arguments that the routine saves. -/
abbrev saved (tx tab sink link : Word) : Fields :=
  [(176, 8, tab), (184, 8, sink), (196, 4, 1), (168, 8, tx), (160, 8, link)]

/-- The arguments of the routine. The encoding is the one without witness
data. -/
structure Args (tx tab sink : Word) (s : State) : Prop where
  /-- The transaction. -/
  body : s.regs 0 = tx
  /-- The method table. -/
  tab : s.regs 3 = tab
  /-- The object behind the writer. -/
  sink : s.regs 1 = sink
  /-- The encoding without witness data. -/
  mode : s.regs 6 = 1

variable {p : Permissions} {H : GoHeap} {sp g b tx tab sink link : Word} {depth : Nat}
  {I : Word → Prop} {start : Memory} {s : State}

/-- The instruction names the channel by its distance. -/
theorem cell_at : here + 8743032#64 = btcdAMD64BinarySerializer := by decide

/-- The instruction names the deferred function by its distance. -/
theorem defer_at : here + 480#64 = btcdAMD64TxEncodeDeferBase := by decide

/-- The jump for an empty pool is not taken if the low byte is not zero. -/
theorem hit_test {x : Word} (some' : x.truncate 8 ≠ 0#8) :
    ¬((((x.truncate 8).signExtend 64).truncate 32).zeroExtend 64 == (0 : Word)) = true := by
  bv_decide

/-- The routine saves its arguments. -/
theorem enter (h : Kept p H layout sp g depth I start s.mem [(160, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p)
    (run : Runs here (sp + word 160) g s) (args : Args tx tab sink s) :
    CheckedArrives p s fun u => Runs (here + 74) sp g u ∧
      Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 u.mem := by
  obtain ⟨r0, r3, r1, r6⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 160 152 32 [(160, 8, link)]
  go_spill user code k text 144 8
  go_step text run [r0]
  go_put user code k text 168 8 tx rfl
  go_step text run []
  go_spill user code k text 192 4
  go_step text run [r6]
  refine Kept.put user k code 196 4 (x := 1) (of_decide_eq_true rfl) (by decide)
    (fun q => read_half_word 1 _ q) fun _ k text => ?_
  go_step text run [r1]
  go_put user code k text 184 8 sink rfl
  go_step text run [r3]
  go_put user code k text 176 8 tab rfl
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, k⟩

/-- The routine asks the pool for a buffer. The header of the slice goes to the
offset 120. -/
theorem ask (h : Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 74) sp g s)
    (cell : Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 m ∧
      Enters btcdAMD64SelectRecvBase (here + 120) sp g m u ∧ u.regs 0 = sp + word 120 ∧
      u.regs 3 = readLE start btcdAMD64BinarySerializer 8 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_spill user code k text 63 1
  go_step text run []
  refine Kept.blank user k code 64 72 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_step text run []
  rw [cell_at]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  have chan : readLE _ btcdAMD64BinarySerializer 8 = readLE start btcdAMD64BinarySerializer 8 :=
    k.frame.read (cell.mono fun _ h => h.2)
  simp only [chan]
  go_spill user code k text 120 8
  go_step text run []
  refine Kept.blank user k code 128 136 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The pool had no buffer, so the routine allocates one. -/
theorem miss (h : Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 120) sp g s) (none : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u => Enters btcdAMD64MakeSliceBase (here + 159) sp g s.mem u ∧
      u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = 8 ∧ u.regs 1 = 8 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [none]
  rw [ite_eq_left (by decide)]
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2514112#64 = btcdAMD64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine uses the new slice. -/
theorem made (h : Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (run : Runs (here + 159) sp g s) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧ u.regs 2 = s.regs 0 ∧ u.regs 11 = 8 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 168 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl, rfl⟩

/-- The routine uses the slice from the pool. -/
theorem hit (h : Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p)
    (run : Runs (here + 120) sp g s) (some' : (s.regs 0).truncate 8 ≠ 0#8)
    (cap : readLE s.mem (sp + word 136) 8 = 8) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧
      u.regs 2 = readLE s.mem (sp + word 120) 8 ∧ u.regs 11 = 8 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cap : readLE s.mem (sp + 136) 8 = 8 := cap
  go_step text run []
  rw [ite_eq_right (hit_test some')]
  go_step text 168 run [cap]
  exact ⟨k.get user 120 8 (by decide), k.get user 136 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩

/-- The words of the frame while the body runs. The closure of the deferred
function starts at the offset 80. -/
abbrev armed (sp chan b tx tab sink link : Word) : Fields :=
  [(144, 8, sp + word 80), (96, 8, b), (112, 8, 8), (104, 8, 8), (88, 8, chan),
    (80, 8, btcdAMD64TxEncodeDeferBase)] ++ saved tx tab sink link

/-- The routine stores the slice in its frame. -/
theorem store (h : Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p)
    (run : Runs (here + 168) sp g s) (r2 : s.regs 2 = b) (r11 : s.regs 11 = 8) :
    CheckedArrives p s fun u => Runs (here + 203) sp g u ∧ u.regs 2 = b ∧ u.regs 11 = 8 ∧
      Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r11]
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_spill user code k text 120 8
  go_step text run []
  go_spill user code k text 128 8
  go_step text run []
  go_spill user code k text 136 8
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2,
    r11, k⟩

/-- The routine defers the return of the buffer and calls the body. -/
theorem arm (h : Kept p H layout sp g depth I start s.mem (saved tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p)
    (run : Runs (here + 203) sp g s) (r2 : s.regs 2 = b) (r11 : s.regs 11 = 8)
    (cell : Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8) :
    CheckedArrives p s fun u => Runs (here + 264) sp g u ∧ u.regs 2 = b ∧ u.regs 11 = 8 ∧
      Kept p H layout sp g depth I start s.mem (armed sp
        (readLE start btcdAMD64BinarySerializer 8) b tx tab sink link) 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have chan : readLE s.mem btcdAMD64BinarySerializer 8 = readLE start btcdAMD64BinarySerializer 8 :=
    k.frame.read (cell.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  go_step text run []
  rw [cell_at, chan]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  go_put user code k text 80 8 btcdAMD64TxEncodeDeferBase defer_at
  go_step text run []
  go_put user code k text 88 8 (readLE start btcdAMD64BinarySerializer 8) rfl
  go_step text run []
  go_put user code k text 104 8 8 rfl
  go_step text run [r11]
  go_put user code k text 112 8 8 rfl
  go_step text run [r2]
  go_put user code k text 96 8 b rfl
  go_step text run []
  go_put user code k text 144 8 (sp + word 80) rfl
  go_step text run []
  go_spill user code k text 63 1
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2,
    r11, k⟩

/-- The routine calls the body with its own arguments and the buffer. -/
theorem body {w : Port} {chan : Word}
    (h : Kept p H layout sp g depth I start s.mem (armed sp chan b tx w.tab w.sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 264) sp g s) (r2 : s.regs 2 = b) (r11 : s.regs 11 = 8) :
    CheckedArrives p s fun u => Enters btcdAMD64TxEncodeBodyBase (here + 319) sp g s.mem u ∧
      Body.Args w b tx u := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 168 8 tx, known% k 176 8 (w.tab), known% k 184 8 (w.sink),
    known% k 196 4 1, r2, r11]
  exact ⟨k.get user 168 8 (by decide), k.get user 176 8 (by decide), k.get user 184 8 (by decide),
    k.get user 192 4 (by decide), k.get user 196 4 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The routine keeps the results of the body and runs the deferred function. -/
theorem settle {chan tab sink : Word} (user : Canonical p)
    (h : Kept p H layout sp g depth I start s.mem (armed sp chan b tx tab sink link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (deep : 8 ≤ depth)
    (run : Runs (here + 319) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        ((64, 8, 0) :: armed sp chan b tx tab sink link) 0 m ∧
      Enters btcdAMD64TxEncodeDeferBase (here + 348) sp g m u ∧ u.regs 2 = sp + word 80 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  go_put user code k text 64 8 0 rfl
  go_step text run []
  go_spill user code k text 72 8
  go_step text run []
  go_spill user code k text 63 1
  have closure : readLE _ (sp + word 80) 8 = btcdAMD64TxEncodeDeferBase :=
    k.holds (80, 8, _) (by field_mem)
  go_step text run [known% k 144 8 (sp + word 80), closure]
  exact ⟨k.get user 144 8 (by decide), k.get user 80 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, k,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The routine returns the error of the body. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(64, 8, 0), (160, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncode)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 348) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 168) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 160#64) 8 = link := k.holds (160, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', known% k 64 8 0]
  exact ⟨k.get user 64 8 (by decide), k.get user 72 8 (by decide), k.get user 152 8 (by decide),
    k.get user 160 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end BtcLean.Impl.ISA.X86.Wire.Encode
