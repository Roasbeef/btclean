import BtcLean.Impl.ISA.X86.GoParts
import BtcLean.Impl.ISA.X86.WireBytes
import BtcLean.Impl.ISA.X86.WireDefer
import BtcLean.Impl.ISA.X86.WireLend

/-!
  # The blocks of WriteVarBytes on x86-64

  WriteVarBytes gets a buffer, defers its return and passes its arguments to
  WriteVarBytesBuf.
-/

namespace BtcLean.Impl.ISA.X86.Wire.VarBytes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Port Sink)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64WriteVarBytesBase

/-- The frame of the routine and its four argument slots. -/
abbrev layout : Layout := ⟨176, 48⟩

/-- The arguments of the routine: the writer and a slice of `n` bytes at
`src`. -/
structure Input where
  /-- The method table. -/
  tab : Word
  /-- The object behind the writer. -/
  sink : Word
  /-- The bytes. -/
  src : Word
  /-- Their number. -/
  n : Nat
  /-- The capacity of the slice. -/
  cap : Word
  /-- The kind of the writer. -/
  kind : Sink

/-- The writer. -/
abbrev Input.port (a : Input) : Port := .bare a.tab a.sink a.kind

/-- The arguments in their registers. The writers ignore the protocol
version. -/
def Input.Args (a : Input) (s : State) : Prop :=
  s.regs 0 = a.tab ∧ s.regs 3 = a.sink ∧ s.regs 7 = a.src ∧ s.regs 6 = word a.n ∧
    s.regs 8 = a.cap

/-- The arguments that the routine saves. -/
abbrev saved (a : Input) (link : Word) : Fields :=
  [(184, 8, a.tab), (192, 8, a.sink), (208, 8, a.src), (216, 8, word a.n), (224, 8, a.cap),
    (176, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g b link : Word} {a : Input} {depth : Nat}
  {I : Word → Prop} {start : Memory} {s : State}

/-- The instruction names the channel by its distance. -/
theorem cell_at : here + 8747832#64 = btcdAMD64BinarySerializer := by decide

/-- The instruction names the deferred function by its distance. -/
theorem defer_at : here + 512#64 = btcdAMD64WriteVarBytesDeferBase := by decide

/-- The jump for an empty pool is not taken if the low byte is not zero. -/
theorem hit_test {x : Word} (some' : x.truncate 8 ≠ 0#8) :
    ¬((((x.truncate 8).signExtend 64).truncate 32).zeroExtend 64 == (0 : Word)) = true := by
  bv_decide

/-- The routine saves its arguments. -/
theorem enter (h : Kept p H layout sp g depth I start s.mem [(176, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p)
    (run : Runs here (sp + word 176) g s) (args : a.Args s) :
    CheckedArrives p s fun u => Runs (here + 83) sp g u ∧
      Kept p H layout sp g depth I start s.mem (saved a link) 0 u.mem := by
  obtain ⟨r0, r3, r7, r6, r8⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 176 168 48 [(176, 8, link)]
  go_spill user code k text 160 8
  go_step text run []
  go_spill user code k text 200 4
  go_step text run [r6]
  go_put user code k text 216 8 (word a.n) rfl
  go_step text run [r7]
  go_put user code k text 208 8 (a.src) rfl
  go_step text run [r3]
  go_put user code k text 192 8 (a.sink) rfl
  go_step text run [r0]
  go_put user code k text 184 8 (a.tab) rfl
  go_step text run [r8]
  go_put user code k text 224 8 (a.cap) rfl
  go_forget k (saved a link)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, k⟩

/-- The routine asks the pool for a buffer. The header of the slice goes to the
offset 136. -/
theorem ask (h : Kept p H layout sp g depth I start s.mem (saved a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 83) sp g s)
    (cell : Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved a link) 0 m ∧
      Enters btcdAMD64SelectRecvBase (here + 135) sp g m u ∧ u.regs 0 = sp + word 136 ∧
      u.regs 3 = readLE start btcdAMD64BinarySerializer 8 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_spill user code k text 79 1
  go_step text run []
  refine Kept.blank user k code 80 88 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_step text run []
  rw [cell_at]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  have chan : readLE _ btcdAMD64BinarySerializer 8 = readLE start btcdAMD64BinarySerializer 8 :=
    k.frame.read (cell.mono fun _ h => h.2)
  simp only [chan]
  go_spill user code k text 136 8
  go_step text run []
  refine Kept.blank user k code 144 152 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The pool had no buffer, so the routine allocates one. -/
theorem miss (h : Kept p H layout sp g depth I start s.mem (saved a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 135) sp g s) (none : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u => Enters btcdAMD64MakeSliceBase (here + 177) sp g s.mem u ∧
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
    show here + 2554240#64 = btcdAMD64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine uses the new slice. -/
theorem made (h : Kept p H layout sp g depth I start s.mem (saved a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (run : Runs (here + 177) sp g s) :
    CheckedArrives p s fun u => Runs (here + 192) sp g u ∧ u.regs 2 = s.regs 0 ∧ u.regs 12 = 8 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 192 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl, rfl⟩

/-- The routine uses the slice from the pool. -/
theorem hit (h : Kept p H layout sp g depth I start s.mem (saved a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p)
    (run : Runs (here + 135) sp g s) (some' : (s.regs 0).truncate 8 ≠ 0#8)
    (cap : readLE s.mem (sp + word 152) 8 = 8) :
    CheckedArrives p s fun u => Runs (here + 192) sp g u ∧
      u.regs 2 = readLE s.mem (sp + word 136) 8 ∧ u.regs 12 = 8 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have cap : readLE s.mem (sp + 152) 8 = 8 := cap
  go_step text run []
  rw [ite_eq_right (hit_test some')]
  go_step text 192 run [cap]
  exact ⟨k.get user 136 8 (by decide), k.get user 152 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩

/-- The words of the frame while the body runs. The closure of the deferred
function starts at the offset 96. -/
abbrev armed (sp chan b : Word) (a : Input) (link : Word) : Fields :=
  [(160, 8, sp + word 96), (112, 8, b), (128, 8, 8), (120, 8, 8), (104, 8, chan),
    (96, 8, btcdAMD64WriteVarBytesDeferBase)] ++ saved a link

/-- The routine stores the slice in its frame. -/
theorem store (h : Kept p H layout sp g depth I start s.mem (saved a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p)
    (run : Runs (here + 192) sp g s) (r2 : s.regs 2 = b) (r12 : s.regs 12 = 8) :
    CheckedArrives p s fun u => Runs (here + 230) sp g u ∧ u.regs 2 = b ∧ u.regs 12 = 8 ∧
      Kept p H layout sp g depth I start s.mem (saved a link) 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r12]
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_spill user code k text 136 8
  go_step text run []
  go_spill user code k text 144 8
  go_step text run []
  go_spill user code k text 152 8
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2,
    r12, k⟩

/-- The routine defers the return of the buffer. -/
theorem arm (h : Kept p H layout sp g depth I start s.mem (saved a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p)
    (run : Runs (here + 230) sp g s) (r2 : s.regs 2 = b) (r12 : s.regs 12 = 8)
    (cell : Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8) :
    CheckedArrives p s fun u => Runs (here + 294) sp g u ∧ u.regs 2 = b ∧ u.regs 12 = 8 ∧
      Kept p H layout sp g depth I start s.mem (armed sp
        (readLE start btcdAMD64BinarySerializer 8) b a link) 0 u.mem := by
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
  go_put user code k text 96 8 btcdAMD64WriteVarBytesDeferBase defer_at
  go_step text run []
  go_put user code k text 104 8 (readLE start btcdAMD64BinarySerializer 8) rfl
  go_step text run []
  go_put user code k text 120 8 8 rfl
  go_step text run [r12]
  go_put user code k text 128 8 8 rfl
  go_step text run [r2]
  go_put user code k text 112 8 b rfl
  go_step text run []
  go_put user code k text 160 8 (sp + word 96) rfl
  go_step text run []
  go_spill user code k text 79 1
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2,
    r12, k⟩

/-- The routine passes its own arguments and the buffer to WriteVarBytesBuf. -/
theorem body {chan : Word}
    (h : Kept p H layout sp g depth I start s.mem (armed sp chan b a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 294) sp g s) (r2 : s.regs 2 = b)
    (r12 : s.regs 12 = 8) :
    CheckedArrives p s fun u => Enters btcdAMD64WriteVarBytesBufBase (here + 358) sp g s.mem u ∧
      Bytes.Args (.lent a.tab a.sink b 8 a.kind) b a.src a.cap a.n u := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 184 8 (a.tab), known% k 192 8 (a.sink), known% k 208 8 (a.src),
    known% k 216 8 (word a.n), known% k 224 8 (a.cap), r2, r12]
  exact ⟨k.get user 184 8 (by decide), k.get user 192 8 (by decide), k.get user 200 4 (by decide),
    k.get user 208 8 (by decide), k.get user 216 8 (by decide), k.get user 224 8 (by decide),
    k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The routine keeps the results of WriteVarBytesBuf and runs the deferred function. -/
theorem settle {chan : Word} (user : Canonical p)
    (h : Kept p H layout sp g depth I start s.mem (armed sp chan b a link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (deep : 8 ≤ depth)
    (run : Runs (here + 358) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        ((80, 8, 0) :: armed sp chan b a link) 0 m ∧
      Enters btcdAMD64WriteVarBytesDeferBase (here + 387) sp g m u ∧ u.regs 2 = sp + word 96 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  go_put user code k text 80 8 0 rfl
  go_step text run []
  go_spill user code k text 88 8
  go_step text run []
  go_spill user code k text 79 1
  have closure : readLE _ (sp + word 96) 8 = btcdAMD64WriteVarBytesDeferBase :=
    k.holds (96, 8, _) (by field_mem)
  go_step text run [known% k 160 8 (sp + word 96), closure]
  exact ⟨k.get user 160 8 (by decide), k.get user 96 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, k,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The routine returns the error of WriteVarBytesBuf. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(80, 8, 0), (176, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytes)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 387) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 184) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 176#64) 8 = link := k.holds (176, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', known% k 80 8 0]
  exact ⟨k.get user 80 8 (by decide), k.get user 88 8 (by decide), k.get user 168 8 (by decide),
    k.get user 176 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end BtcLean.Impl.ISA.X86.Wire.VarBytes
