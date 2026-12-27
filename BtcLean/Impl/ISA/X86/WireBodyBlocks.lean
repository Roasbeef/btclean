import BtcLean.Impl.ISA.X86.WireInput
import BtcLean.Impl.ISA.X86.WireOutput
import BtcLean.Impl.ISA.X86.WireTx

/-!
  # The blocks of btcd's transaction serializer on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Wire.Body

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Port)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64TxEncodeBodyBase

/-- The frame of the routine and its eight argument slots. -/
abbrev layout : Layout := ⟨120, 56⟩

/-- The words that the routine saves. -/
abbrev saved (w : Port) (tx b link : Word) : Fields :=
  [(176, 8, 8), (168, 8, 8), (160, 8, b), (144, 8, w.sink), (136, 8, w.tab), (128, 8, tx),
    (120, 8, link)]

/-- The words that the routine keeps after the version. The byte at the offset
79 says that no witness data follows. -/
abbrev held (w : Port) (tx b link : Word) : Fields := (79, 1, 0) :: saved w tx b link

/-- The arguments of the routine. The encoding is the one without witness
data. -/
structure Args (w : Port) (b tx : Word) (s : State) : Prop where
  /-- The transaction. -/
  body : s.regs 0 = tx
  /-- The method table. -/
  tab : s.regs 3 = w.tab
  /-- The object behind the writer. -/
  sink : s.regs 1 = w.sink
  /-- The encoding without witness data. -/
  mode : s.regs 6 = 1
  /-- The buffer. -/
  buffer : s.regs 8 = b
  /-- Its length. -/
  len : s.regs 9 = 8
  /-- Its capacity. -/
  cap : s.regs 10 = 8

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b tx link : Word}
  {depth d cost n : Nat}
  {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The routine opens its frame. -/
theorem enter (h : Bench p H layout w sp g depth I start first [(120, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (run : Runs here (sp + word 120) g s) (args : Args w b tx s) :
    CheckedArrives p s fun u => Runs (here + 60) sp g u ∧ Args w b tx u ∧
      Bench p H layout w sp g depth I start first [(128, 8, tx), (120, 8, link)] cost msg
        u.mem := by
  obtain ⟨r0, r3, r1, r6, r8, r9, r10⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 120 112 [(120, 8, link)]
  go_spill user code k text 136 8
  go_step text run []
  go_spill user code k text 144 8
  go_step text run []
  go_spill user code k text 160 8
  go_step text run [r10]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  go_put user code k text 128 8 tx rfl
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    ⟨r0, r3, r1, r6, r8, r9, r10⟩, h.turn k⟩

/-- The routine saves its arguments. -/
theorem save
    (h : Bench p H layout w sp g depth I start first [(128, 8, tx), (120, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (run : Runs (here + 60) sp g s) (args : Args w b tx s) :
    CheckedArrives p s fun u => Runs (here + 114) sp g u ∧ Args w b tx u ∧
      Bench p H layout w sp g depth I start first ((156, 4, 1) :: saved w tx b link) cost msg
        u.mem := by
  obtain ⟨r0, r3, r1, r6, r8, r9, r10⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_spill user code k text 152 4
  go_step text run [r6]
  refine Kept.put user k code 156 4 (x := 1) (of_decide_eq_true rfl) (by decide)
    (fun q => read_half_word 1 _ q) fun _ k text => ?_
  go_step text run [r8]
  go_put user code k text 160 8 b rfl
  go_step text run [r1]
  go_put user code k text 144 8 (w.sink) rfl
  go_step text run [r3]
  go_put user code k text 136 8 (w.tab) rfl
  go_step text run [r10]
  go_put user code k text 176 8 8 rfl
  go_step text run [r9]
  go_put user code k text 168 8 8 rfl
  go_forget k ((156, 4, 1) :: saved w tx b link)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨r0, r3, r1, r6, r8, r9, r10⟩, h.turn k⟩

/-- The routine stores the version in the buffer and passes it to the
Write method. -/
theorem version {v : UInt32}
    (h : Bench p H layout w sp g depth I start first ((156, 4, 1) :: saved w tx b link) cost msg
      s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 114) sp g s) (own : (b, 8) ∈ w.owns)
    (args : Args w b tx s) (whole : Tx p I start tx)
    (value : (readLE start tx 4).truncate 32 = v.toBitVec) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first ((156, 4, 1) :: saved w tx b link) cost msg m ∧
      Enters w.kind.entry (here + 139) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 4 ∧ u.regs 7 = 8 ∧ Stored b (Codec.encode v) m := by
  obtain ⟨r0, r3, r1, r6, r8, r9, r10⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have head := whole.field user k.frame 0 4 (by decide)
  rw [show tx + BitVec.ofNat 64 0 = tx from BitVec.add_zero _] at head
  go_step text run [r0, r8, head.2]
  refine ⟨head.1, ?_⟩
  refine h.fill user k code own stored_nil (Codec.encode v)
    (encodeBitVecLE_length 4 _) (add_zero_word b).symm (number32 (by simpa using value))
    (by decide) (by decide) fun q h k text stored => ?_
  go_step text run [r1, r3, r8, r10, (h.method user serves).2]
  exact ⟨(h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine writes the number of inputs. It writes no witness marker. -/
theorem inputCount
    (h : Bench p H layout w sp g depth I start first ((156, 4, 1) :: saved w tx b link) cost msg
      s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 139) sp g s) (ok : s.regs 3 = 0)
    (whole : Tx p I start tx) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (held w tx b link) cost msg m ∧
      Enters btcdAMD64WriteVarIntBufBase (here + 325) sp g m u ∧
      Compact.Args w b (TxRead.count start (tx + 8)) u := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 156 4 1]
  refine ⟨k.get user 156 4 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_step text run []
  refine Kept.put user k code 79 1 (x := 0) (of_decide_eq_true rfl) (by decide)
    (fun q => read_mark false _ q) fun _ k text => ?_
  go_step text run []
  go_forget k (held w tx b link)
  have len := whole.input_count user k.frame
  go_step text run [known% k 128 8 tx, known% k 136 8 (w.tab), known% k 144 8 (w.sink),
    known% k 160 8 b, known% k 168 8 8, known% k 176 8 8, len.2]
  exact ⟨k.get user 128 8 (by decide), len.1, k.get user 136 8 (by decide),
    k.get user 144 8 (by decide), k.get user 152 4 (by decide), k.get user 160 8 (by decide),
    k.get user 168 8 (by decide), k.get user 176 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, h.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.Wire.Body
