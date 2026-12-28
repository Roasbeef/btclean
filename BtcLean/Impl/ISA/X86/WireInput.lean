import BtcLean.Impl.ISA.Spend.SerializerInputs
import BtcLean.Impl.ISA.X86.WireBytes
import BtcLean.Impl.ISA.X86.WireOutpoint

/-!
  # writeTxInBuf on x86-64

  btcd writes one input as its outpoint, its unlocking script and its sequence
  number.

  Checked claims:
  * Every run from the entry appends the encoding of the input and returns a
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

namespace Input

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64WriteTxInBufBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨80, 56⟩

/-- The words that the routine saves. -/
abbrev saved (w : Port) (row b link : Word) : Fields :=
  [(128, 8, 8), (120, 8, b), (88, 8, w.tab), (96, 8, w.sink), (136, 8, 8), (112, 8, row),
    (80, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b row link : Word}
  {depth d cost n : Nat}
  {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The routine saves its arguments and writes the outpoint. -/
theorem begin (h : Bench p H layout w sp g depth I start first [(80, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxInBuf)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 80) g s) (args : Row w b row s)
    (record : Span (fun x => p.readable x ∧ I x) row 96) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w row b link) cost msg m ∧
      Enters btcdAMD64WriteOutPointBufBase (here + 69) sp g m u ∧ Row w b row u := by
  obtain ⟨r0, r3, r6, r8, r9, r10⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 80 72 [(80, 8, link)]
  go_spill user code k text 104 4
  go_step text run [r6]
  go_put user code k text 112 8 row rfl
  go_step text run [r10]
  go_put user code k text 136 8 8 rfl
  go_step text run [r3]
  go_put user code k text 96 8 (w.sink) rfl
  go_step text run [r0]
  go_put user code k text 88 8 (w.tab) rfl
  go_step text run [r8]
  go_put user code k text 120 8 b rfl
  go_step text run [r9]
  go_put user code k text 128 8 8 rfl
  go_forget k (saved w row b link)
  have one : UserSpan p.readable row 1 := by
    simpa using user.read ((record.field 0 1 (by decide)).mono fun _ h => h.1)
  go_step text run [r6]
  exact ⟨one, k.below user deep, by dsimp only; decide, _, .refl, _, h.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, r3, r6, r8, r9, r10⟩

/-- The routine writes the unlocking script. -/
theorem script (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxInBuf)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 69) sp g s) (ok : s.regs 0 = 0)
    (record : Span (fun x => p.readable x ∧ I x) row 96)
    (size : readLE start (row + 48) 8 = word n) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64WriteVarBytesBufBase (here + 135) sp g s.mem u ∧
      Bytes.Args w b (readLE start (row + 40) 8) (readLE start (row + 56) 8) n u := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have field (off l : Nat) (fits : off + l ≤ 96) := record.field off l fits
  have same (off l : Nat) (fits : off + l ≤ 96) :
      readLE s.mem (row + BitVec.ofNat 64 off) l = readLE start (row + BitVec.ofNat 64 off) l :=
    k.frame.read ((field off l fits).mono fun _ h => h.2)
  have v1 : readLE s.mem (row + 40) 8 = readLE start (row + 40) 8 := same 40 8 (by decide)
  have v2 : readLE s.mem (row + 48) 8 = word n := (same 48 8 (by decide)).trans size
  have v3 : readLE s.mem (row + 56) 8 = readLE start (row + 56) 8 := same 56 8 (by decide)
  have reads (off l : Nat) (fits : off + l ≤ 96) :=
    user.read ((field off l fits).mono fun _ h => h.1)
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 112 8 row, known% k 88 8 (w.tab), known% k 96 8 (w.sink),
    known% k 120 8 b, known% k 128 8 8, known% k 136 8 8, v1, v2, v3]
  exact ⟨k.get user 112 8 (by decide), reads 40 8 (by decide), reads 48 8 (by decide),
    reads 56 8 (by decide), k.get user 88 8 (by decide), k.get user 96 8 (by decide),
    k.get user 104 4 (by decide), k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    k.get user 136 8 (by decide), k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The routine stores the sequence number in the buffer and passes it to the
Write method. -/
theorem sequence {v : UInt32}
    (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxInBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 135) sp g s) (ok : s.regs 0 = 0)
    (own : (b, 8) ∈ w.owns) (record : Span (fun x => p.readable x ∧ I x) row 96)
    (value : (readLE start (row + 88) 4).truncate 32 = v.toBitVec) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w row b link) cost msg m ∧
      Enters w.kind.entry (here + 190) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 4 ∧ u.regs 7 = 8 ∧ Stored b (Codec.encode v) m := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have field := record.field 88 4 (by decide)
  have same : readLE s.mem (row + 88) 4 = readLE start (row + 88) 4 :=
    k.frame.read (field.mono fun _ h => h.2)
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 136 8 8]
  refine ⟨k.get user 136 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 112 8 row, known% k 120 8 b, same]
  refine ⟨k.get user 112 8 (by decide), user.read (field.mono fun _ h => h.1),
    k.get user 120 8 (by decide), ?_⟩
  refine h.fill user k code own stored_nil (Codec.encode v) (encodeBitVecLE_length 4 _)
    (add_zero_word b).symm (number32 (by simpa using value)) (by decide) (by decide)
    fun q h k text stored => ?_
  go_step text run [known% k 88 8 (w.tab), known% k 96 8 (w.sink), known% k 136 8 8,
    (h.method user serves).2]
  exact ⟨k.get user 88 8 (by decide), (h.method user serves).1, k.get user 96 8 (by decide),
    k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine returns what the Write method answered. -/
theorem leave (h : Bench p H layout w sp g depth I start first (saved w row b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteTxInBuf)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 190) sp g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 80#64) 8 = link := k.holds (80, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', r3]
  exact ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end Input

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {b row : Word}
  {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- The encoding of an input, writer by writer. -/
private theorem encoded (x : TxIn) : Codec.encode x = Codec.encode x.prevout ++
    (CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length) ++ x.scriptSig.code.val) ++
      Codec.encode x.sequence := by
  rw [SerializerInputs.fields, ← List.append_assoc (Codec.encode x.prevout)]
  rfl

/-- Every run from the entry appends the input record. -/
theorem input_run (enter : GoEnter p H depth 64 Input.here btcdAMD64WriteTxInBuf I start s)
    (codes : Codes p I start)
    (serves : w.Serves p lib H d I start) (deep : 208 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 64⟩ I w msg s.mem) (own : (b, 8) ∈ w.owns)
    (args : Row w b row s) (record : Span (fun x => p.readable x ∧ I x) row 96)
    (script : Span (fun x => p.readable x ∧ I x) (readLE start (row + 40) 8)
      (TxRead.count start (row + 40)))
    (full : TxRead.count start (row + 40) ≤ (readLE start (row + 56) 8).toNat ∧
      (readLE start (row + 56) 8).toNat < 2 ^ 63)
    (small : TxRead.count start (row + 40) < 2 ^ 32)
    (short : w.kind.Fits (msg ++ Codec.encode (TxRead.input start row)).length)
    (cash : 6 * w.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H w 56 (6 * w.kind.fee)
      (msg ++ Codec.encode (TxRead.input start row)) s) s := by
  have user := codes.1
  have code := codes.2 (btcdAMD64WriteTxInBufBase, btcdAMD64WriteTxInBuf) (by simp [bodies, texts])
  have point := codes.2 (btcdAMD64WriteOutPointBufBase, btcdAMD64WriteOutPointBuf)
    (by simp [bodies, texts])
  have bytes := codes.2 (btcdAMD64WriteVarBytesBufBase, btcdAMD64WriteVarBytesBuf)
    (by simp [bodies, texts])
  have some' : 8 ≤ 128 + d := by omega
  have calls : 8 + (120 + d) ≤ 128 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Input.layout) (d := 128 + d) enter desk
    (show 80 + (128 + d) ≤ depth by omega) (by decide)
  have size : (TxRead.slice start (row + 40)).length = TxRead.count start (row + 40) :=
    List.length_ofFn
  have shift : readLE start (row + 40 + 8) 8 = readLE start (row + 48) 8 := by
    rw [BitVec.add_assoc]
    rfl
  have amount : word (TxRead.count start (row + 40)) = readLE start (row + 48) 8 := by
    rw [TxRead.count, shift, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have four : (Codec.encode (TxRead.input start row).sequence).length = 4 :=
    encodeBitVecLE_length 4 _
  have six : (Codec.encode (TxRead.input start row).prevout).length = 36 := by
    change (ShaReply.argument start row 32 ++
      Codec.encode (TxRead.input start row).prevout.vout).length = 36
    have index : (Codec.encode (TxRead.input start row).prevout.vout).length = 4 :=
      encodeBitVecLE_length 4 _
    rw [List.length_append, index]
    simp [ShaReply.argument]
  have joined : msg ++ Codec.encode (TxRead.input start row) = _ :=
    congrArg (msg ++ ·) (encoded _)
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc] at joined
  rw [joined] at short
  refine Served.block (Input.begin bench code user some' run args record)
    fun t ⟨m, h, at_, args⟩ => ?_
  refine (outpoint_run (at_.enter h.kept.frame point calls (by decide) (by decide)) codes serves
    (by omega) (h.lend at_ calls (by decide)) own args
    (by simpa using record.field 0 36 (by decide))
    (short.le (by simp only [List.length_append]; omega))
    ((h.room (by omega)).trans (at_.room h.kept.frame some'))).bind fun u wrote => ?_
  have h := h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (Input.script (n := (TxRead.slice start (row + 40)).length) h code user
    some' (at_.back wrote.1) wrote.2.1 record (by rw [size, amount]))
    fun v ⟨at_, args⟩ => ?_
  refine (bytes_run (at_.enter h.kept.frame bytes calls (by decide) (by decide)) codes serves
    (by omega) (h.lend at_ calls (by decide)) own args (by rw [size]; exact full)
    (by rw [size]; exact script.mono fun _ h => h.1)
    (by rw [size]; exact script.mono fun _ h => h.2)
    (by rw [size, amount, ← shift]; rfl)
    (short.le (by
      rw [List.length_append (bs := Codec.encode _)]
      exact Nat.le_add_right _ _)) (by rw [size]; omega)
    ((h.room (by omega)).trans (at_.room h.kept.frame some'))).bind fun x wrote => ?_
  have h := h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (Input.sequence (v := (TxRead.input start row).sequence) h code user serves
    some' (at_.back wrote.1) wrote.2.1 own record rfl)
    fun y ⟨m, h, at_, y0, y3, y1, y7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 4) (by decide)
  refine h.write (input := Codec.encode (TxRead.input start row).sequence) serves at_
    (by omega) (by decide) y0 y3 (by rw [y1, four]; rfl) (by rw [y7, four]; decide)
    (by rw [four]; exact source) (by rw [four]; exact apart) (stored_argument stored (by omega))
    (List.length_append ▸ short) (by omega) (by omega) (of_decide_eq_true rfl) (by decide)
    fun z run z3 h => ?_
  rw [joined]
  exact Served.block (Input.leave h code user enter.canonical run z3)
    fun q ⟨run, q0, qm⟩ => .done (close (qm ▸ h.weaken (by omega)) run q0)

end BtcLean.Impl.ISA.X86.Wire
