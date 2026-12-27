import BtcLean.Impl.ISA.Spend.BodyRanges
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.WireBench
import BtcLean.Impl.ISA.X86.WireNeeds
import BtcLean.Impl.ISA.X86.WireNumber
import BtcLean.Impl.ISA.X86.WireRow

/-!
  # writeOutPointBuf on x86-64

  btcd passes the 32 bytes of the previous transaction id to the writer from
  the input record. It copies the output index to the shared buffer first.

  Checked claims:
  * Every run from the entry appends the encoding of the outpoint and returns
    a nil error.
-/

namespace BtcLean.Impl.ISA.X86.Wire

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

namespace Outpoint

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64WriteOutPointBufBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨40, 56⟩

/-- The words that the routine saves. -/
abbrev saved (w : Port) (row b link : Word) : Fields :=
  [(48, 8, w.tab), (56, 8, w.sink), (80, 8, b), (96, 8, 8), (72, 8, row), (40, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b row link : Word}
  {depth d cost : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The routine saves its arguments and passes the transaction id to the
Write method. -/
theorem begin (h : Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteOutPointBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 40) g s) (args : Row w b row s)
    (record : Span (fun x => p.readable x ∧ I x) row 36) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w row b link) cost msg m ∧
      Enters w.kind.entry (here + 66) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = row ∧ u.regs 1 = 32 ∧ u.regs 7 = 32 := by
  obtain ⟨r0, r3, r6, r8, r9, r10⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 40 32 [(40, 8, link)]
  simp only [r6]
  go_put user code k text 72 8 row rfl
  go_step text run [r10]
  go_put user code k text 96 8 8 rfl
  go_step text run [r8]
  go_put user code k text 80 8 b rfl
  go_step text run [r3]
  go_put user code k text 56 8 (w.sink) rfl
  go_step text run [r0]
  go_put user code k text 48 8 (w.tab) rfl
  have h := h.turn k
  have one : UserSpan p.readable row 1 := by
    simpa using user.read ((record.field 0 1 (by decide)).mono fun _ h => h.1)
  go_step text run [r0, r3, r6, (h.method user serves).2]
  exact ⟨one, (h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The routine stores the output index in the buffer and passes it to the
Write method. -/
theorem index {v : UInt32}
    (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteOutPointBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 66) sp g s) (ok : s.regs 3 = 0)
    (own : (b, 8) ∈ w.owns) (record : Span (fun x => p.readable x ∧ I x) row 36)
    (value : (readLE start (row + 32) 4).truncate 32 = v.toBitVec) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w row b link) cost msg m ∧
      Enters w.kind.entry (here + 118) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 4 ∧ u.regs 7 = 8 ∧ Stored b (Codec.encode v) m := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have field := record.field 32 4 (by decide)
  have same : readLE s.mem (row + 32) 4 = readLE start (row + 32) 4 :=
    k.frame.read (field.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 96 8 8]
  refine ⟨k.get user 96 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 72 8 row, known% k 80 8 b, same]
  refine ⟨k.get user 72 8 (by decide), user.read (field.mono fun _ h => h.1),
    k.get user 80 8 (by decide), ?_⟩
  refine h.fill user k code own stored_nil (Codec.encode v) (encodeBitVecLE_length 4 _)
    (add_zero_word b).symm (number32 (by simpa using value)) (by decide) (by decide)
    fun q h k text stored => ?_
  go_step text run [known% k 48 8 (w.tab), known% k 56 8 (w.sink), known% k 96 8 8,
    (h.method user serves).2]
  exact ⟨k.get user 48 8 (by decide), (h.method user serves).1, k.get user 56 8 (by decide),
    k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine returns what the Write method answered. -/
theorem leave (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteOutPointBuf)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 118) sp g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 40#64) 8 = link := k.holds (40, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', r3]
  exact ⟨k.get user 32 8 (by decide), k.get user 40 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end Outpoint

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {b row : Word}
  {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run from the entry appends the outpoint of the input record. -/
theorem outpoint_run
    (enter : GoEnter p H depth 64 Outpoint.here btcdAMD64WriteOutPointBuf I start s)
    (codes : Codes p I start)
    (serves : w.Serves p lib H d I start) (deep : 48 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 64⟩ I w msg s.mem) (own : (b, 8) ∈ w.owns)
    (args : Row w b row s) (record : Span (fun x => p.readable x ∧ I x) row 36)
    (short : w.kind.Fits (msg ++ Codec.encode (TxRead.input start row).prevout).length)
    (cash : 2 * w.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H w 56 (2 * w.kind.fee)
      (msg ++ Codec.encode (TxRead.input start row).prevout) s) s := by
  have user := codes.1
  have code := codes.2 (btcdAMD64WriteOutPointBufBase, btcdAMD64WriteOutPointBuf)
    (by simp [bodies, texts])
  have some' : 8 ≤ 8 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Outpoint.layout) (d := 8 + d) enter desk
    (show 40 + (8 + d) ≤ depth by omega) (by decide)
  have id : Span (fun x => p.readable x ∧ I x) row 32 := by
    simpa using record.field 0 32 (by decide)
  have size : (ShaReply.argument start row 32).length = 32 := by simp [ShaReply.argument]
  have four : (Codec.encode (TxRead.input start row).prevout.vout).length = 4 :=
    encodeBitVecLE_length 4 _
  have total : (msg ++ Codec.encode (TxRead.input start row).prevout).length =
      msg.length + 32 + 4 := by
    change (msg ++ (ShaReply.argument start row 32 ++
      Codec.encode (TxRead.input start row).prevout.vout)).length = _
    rw [List.length_append, List.length_append, size, four]
  rw [total] at short
  refine Served.block (Outpoint.begin bench code user serves some' run args record)
    fun t ⟨m, h, at_, t0, t3, t1, t7⟩ => ?_
  refine h.write (input := ShaReply.argument start row 32) serves at_ le_rfl (by decide)
    t0 t3 (by rw [t1, size]; rfl) (by rw [t7, size]; decide)
    (by rw [size]; exact .input h.kept.frame (id.mono fun _ h => h.1) (id.mono fun _ h => h.2))
    (by
      rw [size]
      exact fun r mem i hi => (h.desk.sink.owned r mem).apart _ (id.2 i hi).2)
    (by rw [size]; exact h.kept.frame.argument (id.mono fun _ h => h.2))
    (short.le (by omega)) (by omega) (by omega) (of_decide_eq_true rfl) (by decide)
    fun u run u3 h => ?_
  refine Served.block (Outpoint.index (v := (TxRead.input start row).prevout.vout) h code user
    serves some' run u3 own record rfl) fun v ⟨m, h, at_, v0, v3, v1, v7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 4) (by decide)
  refine h.write (input := Codec.encode (TxRead.input start row).prevout.vout) serves at_
    le_rfl (by decide) v0 v3 (by rw [v1, four]; rfl) (by rw [v7, four]; decide)
    (by rw [four]; exact source) (by rw [four]; exact apart) (stored_argument stored (by omega))
    (short.le (by rw [List.length_append, size]; omega)) (by omega) (by omega)
    (of_decide_eq_true rfl) (by decide) fun x run x3 h => ?_
  rw [List.append_assoc] at h
  exact Served.block (Outpoint.leave h code user enter.canonical run x3)
    fun y ⟨run, y0, ym⟩ => .done (close (ym ▸ h.weaken (by omega)) run y0)

end BtcLean.Impl.ISA.X86.Wire
