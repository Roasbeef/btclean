import BtcLean.Impl.ISA.Spend.SerializerOutputs
import BtcLean.Impl.ISA.X86.WireBytes
import BtcLean.Impl.ISA.X86.WireOutpoint

/-!
  # WriteTxOutBuf on x86-64

  btcd writes one output as its amount and its locking script. The amount goes
  through the shared buffer.

  Checked claims:
  * Every run from the entry appends the encoding of the output and returns a
    nil error.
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

namespace Output

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64WriteTxOutBufBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨80, 56⟩

/-- The words that the routine saves. -/
abbrev saved (w : Port) (row b link : Word) : Fields :=
  [(120, 8, b), (128, 8, 8), (136, 8, 8), (88, 8, w.tab), (96, 8, w.sink), (112, 8, row),
    (80, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b row link : Word}
  {depth d cost n : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The routine stores the amount in the buffer and passes it to the
Write method. -/
theorem begin {v : UInt64}
    (h : Bench p H layout w sp g depth I start first [(80, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxOutBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 80) g s) (own : (b, 8) ∈ w.owns)
    (args : Row w b row s) (record : Span (fun x => p.readable x ∧ I x) row 32)
    (value : readLE start row 8 = v.toBitVec) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w row b link) cost msg m ∧
      Enters w.kind.entry (here + 109) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 8 ∧ u.regs 7 = 8 ∧ Stored b (Codec.encode v) m := by
  obtain ⟨r0, r3, r6, r8, r9, r10⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have field (l : Nat) (fits : l ≤ 32) : Span (fun x => p.readable x ∧ I x) row l := by
    simpa using record.field 0 l (by omega)
  refine from_pc run.pc ?_
  go_open user code k text run 80 72 [(80, 8, link)]
  go_spill user code k text 88 8
  go_step text run []
  go_spill user code k text 96 8
  go_step text run []
  go_spill user code k text 120 8
  go_step text run [r6, r9]
  refine ⟨user.read ((field 1 (by decide)).mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_spill user code k text 104 4
  go_step text run [r6]
  go_put user code k text 112 8 row rfl
  go_step text run [r3]
  go_put user code k text 96 8 (w.sink) rfl
  go_step text run [r0]
  go_put user code k text 88 8 (w.tab) rfl
  go_step text run [r10]
  go_put user code k text 136 8 8 rfl
  go_step text run [r9]
  go_put user code k text 128 8 8 rfl
  go_step text run [r8]
  go_put user code k text 120 8 b rfl
  have same := k.frame.read ((field 8 (by decide)).mono fun _ h => h.2)
  go_step text run [r6, r8, same]
  refine ⟨user.read ((field 8 (by decide)).mono fun _ h => h.1), ?_⟩
  refine h.fill user k code own stored_nil (Codec.encode v) (encodeBitVecLE_length 8 _)
    (add_zero_word b).symm (number64 value) (by decide) (by decide) fun q h k text stored => ?_
  go_step text run [r0, r3, r8, r9, r10, (h.method user serves).2]
  exact ⟨(h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine writes the locking script. -/
theorem script (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxOutBuf)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 109) sp g s) (ok : s.regs 3 = 0)
    (record : Span (fun x => p.readable x ∧ I x) row 32)
    (size : readLE start (row + 16) 8 = word n) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64WriteVarBytesBufBase (here + 183) sp g s.mem u ∧
      Bytes.Args w b (readLE start (row + 8) 8) (readLE start (row + 24) 8) n u := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have field (off l : Nat) (fits : off + l ≤ 32) := record.field off l fits
  have same (off l : Nat) (fits : off + l ≤ 32) :
      readLE s.mem (row + BitVec.ofNat 64 off) l = readLE start (row + BitVec.ofNat 64 off) l :=
    k.frame.read ((field off l fits).mono fun _ h => h.2)
  have v1 : readLE s.mem (row + 8) 8 = readLE start (row + 8) 8 := same 8 8 (by decide)
  have v2 : readLE s.mem (row + 16) 8 = word n := (same 16 8 (by decide)).trans size
  have v3 : readLE s.mem (row + 24) 8 = readLE start (row + 24) 8 := same 24 8 (by decide)
  have reads (off l : Nat) (fits : off + l ≤ 32) :=
    user.read ((field off l fits).mono fun _ h => h.1)
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_left (by decide)]
  go_step text run [known% k 112 8 row, known% k 88 8 (w.tab), known% k 96 8 (w.sink),
    known% k 120 8 b, known% k 128 8 8, known% k 136 8 8, v1, v2, v3]
  exact ⟨k.get user 112 8 (by decide), reads 8 8 (by decide), reads 16 8 (by decide),
    reads 24 8 (by decide), k.get user 88 8 (by decide), k.get user 96 8 (by decide),
    k.get user 104 4 (by decide), k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    k.get user 136 8 (by decide), k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The routine returns the error of the script writer. -/
theorem leave (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxOutBuf)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 183) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 80#64) 8 = link := k.holds (80, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link']
  exact ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end Output

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {b row : Word}
  {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run from the entry appends the output record. -/
theorem output_run (enter : GoEnter p H depth 64 Output.here btcdAMD64WriteTxOutBuf I start s)
    (codes : Codes p I start)
    (serves : w.Serves p lib H d I start) (deep : 208 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 64⟩ I w msg s.mem) (own : (b, 8) ∈ w.owns)
    (args : Row w b row s) (record : Span (fun x => p.readable x ∧ I x) row 32)
    (script : Span (fun x => p.readable x ∧ I x) (readLE start (row + 8) 8)
      (TxRead.count start (row + 8)))
    (full : TxRead.count start (row + 8) ≤ (readLE start (row + 24) 8).toNat ∧
      (readLE start (row + 24) 8).toNat < 2 ^ 63)
    (short : w.kind.Fits (msg ++ Codec.encode (TxRead.output start row)).length)
    (small : TxRead.count start (row + 8) < 2 ^ 63) (cash : 4 * w.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H w 56 (4 * w.kind.fee)
      (msg ++ Codec.encode (TxRead.output start row)) s) s := by
  have user := codes.1
  have code := codes.2 (btcdAMD64WriteTxOutBufBase, btcdAMD64WriteTxOutBuf)
    (by simp [bodies, texts])
  have bytes := codes.2 (btcdAMD64WriteVarBytesBufBase, btcdAMD64WriteVarBytesBuf)
    (by simp [bodies, texts])
  have some' : 8 ≤ 128 + d := by omega
  have calls : 8 + (120 + d) ≤ 128 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Output.layout) (d := 128 + d) enter desk
    (show 80 + (128 + d) ≤ depth by omega) (by decide)
  have size : (TxRead.slice start (row + 8)).length = TxRead.count start (row + 8) :=
    List.length_ofFn
  have shift : readLE start (row + 8 + 8) 8 = readLE start (row + 16) 8 := by
    rw [BitVec.add_assoc]
    rfl
  have amount : word (TxRead.count start (row + 8)) = readLE start (row + 16) 8 := by
    rw [TxRead.count, shift, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eight : (Codec.encode (TxRead.output start row).value).length = 8 :=
    encodeBitVecLE_length 8 _
  have joined : msg ++ Codec.encode (TxRead.output start row).value ++
      CompactSize.encode (UInt64.ofNat (TxRead.slice start (row + 8)).length) ++
        TxRead.slice start (row + 8) = msg ++ Codec.encode (TxRead.output start row) := by
    rw [SerializerOutputs.fields]
    simp only [List.append_assoc]
    rfl
  rw [← joined] at short
  refine Served.block (Output.begin (v := (TxRead.output start row).value) bench code user serves
    some' run own args record rfl) fun t ⟨m, h, at_, t0, t3, t1, t7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 8) le_rfl
  refine h.write (input := Codec.encode (TxRead.output start row).value) serves at_
    (by omega) (by decide) t0 t3 (by rw [t1, eight]; rfl) (by rw [t7, eight]; decide)
    (by rw [eight]; exact source) (by rw [eight]; exact apart) (stored_argument stored (by omega))
    (short.le (by simp only [List.length_append]; omega)) (by omega) (by omega)
    (of_decide_eq_true rfl) (by decide)
    fun u run u3 h => ?_
  refine Served.block (Output.script (n := (TxRead.slice start (row + 8)).length) h code user
    some' run u3 record (by rw [size, amount])) fun v ⟨at_, args⟩ => ?_
  refine (bytes_run (at_.enter h.kept.frame bytes calls (by decide) (by decide)) codes serves
    (by omega) (h.lend at_ calls (by decide)) own args (by rw [size]; exact full)
    (by rw [size]; exact script.mono fun _ h => h.1)
    (by rw [size]; exact script.mono fun _ h => h.2)
    (by rw [size, amount, ← shift]; rfl)
    short (by rw [size]; exact small)
    ((h.room (by omega)).trans (at_.room h.kept.frame some'))).bind fun x wrote => ?_
  have h := h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  rw [joined] at h
  exact Served.block (Output.leave h code user enter.canonical (at_.back wrote.1))
    fun y ⟨run, y0, ym⟩ => .done (close (ym ▸ h.weaken (by omega)) run (y0.trans wrote.2.1))

end BtcLean.Impl.ISA.X86.Wire
