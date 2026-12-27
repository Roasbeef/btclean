import BtcLean.Impl.ISA.X86.WireBodyBlocks
import BtcLean.Impl.ISA.X86.WireLoop

/-!
  # The loop blocks of btcd's transaction serializer on x86-64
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

/-- The words that the routine keeps in the input loop. -/
abbrev inputs (w : Port) (tx b link table : Word) (n : Nat) : Fields :=
  (88, 8, word n) :: (104, 8, table) :: held w tx b link

/-- The words that the routine keeps in the output loop. -/
abbrev outputs (w : Port) (tx b link table : Word) (n : Nat) : Fields :=
  (88, 8, word n) :: (96, 8, table) :: held w tx b link

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b tx table link : Word}
  {depth d cost n j : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- With the number of inputs written, the routine starts the input loop. -/
theorem inputStart
    (h : Bench p H layout w sp g depth I start first (held w tx b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (run : Runs (here + 325) sp g s) (ok : s.regs 0 = 0) (whole : Tx p I start tx) :
    CheckedArrives p s fun u => Runs (here + 404) sp g u ∧
      Loop tx (readLE start (tx + 8) 8) (TxRead.count start (tx + 8)) 0 u ∧
      Bench p H layout w sp g depth I start first (inputs w tx b link (readLE start (tx + 8) 8)
        (TxRead.count start (tx + 8))) cost msg u.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have tab := whole.input_table user k.frame
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 128 8 tx, tab.2]
  refine ⟨k.get user 128 8 (by decide), tab.1, ?_⟩
  go_put user code k text 104 8 (readLE start (tx + 8) 8) rfl
  have len := whole.input_count user k.frame
  go_step text run [len.2]
  refine ⟨len.1, ?_⟩
  go_put user code k text 88 8 (word (TxRead.count start (tx + 8))) rfl
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl, rfl⟩, h.turn k⟩

/-- The routine passes an input to its writer. -/
theorem inputCall
    (h : Bench p H layout w sp g depth I start first (inputs w tx b link table n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 404) sp g s) (loop : Loop tx table n j s) (lt : j < n)
    (few : n < 2 ^ 32) (whole : Tx p I start tx)
    (row : Span (fun x => p.readable x ∧ I x) (table + word (8 * j)) 8) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first ((80, 8, word j) :: inputs w tx b link table n)
        cost msg m ∧
      Enters btcdAMD64WriteTxInBufBase (here + 472) sp g m u ∧
      Row w b (readLE start (table + word (8 * j)) 8) u := by
  obtain ⟨r2, r11, r12, r0⟩ := loop
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, r12]
  rw [ite_eq_right (more lt few)]
  go_step text run [r0]
  go_put user code k text 80 8 (word j) rfl
  have head := whole.field user k.frame 0 4 (by decide)
  rw [show tx + BitVec.ofNat 64 0 = tx from BitVec.add_zero _] at head
  have entry : readLE _ (table + word (8 * j)) 8 = readLE start (table + word (8 * j)) 8 :=
    k.frame.read (row.mono fun _ h => h.2)
  go_step text run [r0, r2, r11, entry_offset, entry, known% k 128 8 tx, known% k 136 8 (w.tab),
    known% k 144 8 (w.sink), known% k 160 8 b, known% k 168 8 8, known% k 176 8 8]
  exact ⟨user.read (row.mono fun _ h => h.1), head.1, k.get user 136 8 (by decide),
    k.get user 144 8 (by decide), k.get user 152 4 (by decide), k.get user 160 8 (by decide),
    k.get user 168 8 (by decide), k.get user 176 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, h.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- After an input the routine goes to the next one. -/
theorem inputNext
    (h : Bench p H layout w sp g depth I start first
      ((80, 8, word j) :: inputs w tx b link table n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (run : Runs (here + 472) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs (here + 404) sp g u ∧ Loop tx table n (j + 1) u ∧
      Bench p H layout w sp g depth I start first (inputs w tx b link table n) cost msg u.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_left (by decide)]
  go_step text 404 run [known% k 80 8 (word j), known% k 128 8 tx, known% k 104 8 table,
    known% k 88 8 (word n), next_index]
  exact ⟨k.get user 80 8 (by decide), k.get user 128 8 (by decide), k.get user 104 8 (by decide),
    k.get user 88 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl⟩,
    h.forget fun _ mem => .tail _ mem⟩

/-- After the last input the routine writes the number of outputs. -/
theorem outputCount
    (h : Bench p H layout w sp g depth I start first (inputs w tx b link table n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 404) sp g s) (loop : Loop tx table n n s)
    (whole : Tx p I start tx) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (held w tx b link) cost msg m ∧
      Enters btcdAMD64WriteVarIntBufBase (here + 539) sp g m u ∧
      Compact.Args w b (TxRead.count start (tx + 32)) u := by
  obtain ⟨r2, r11, r12, r0⟩ := loop
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have len := whole.output_count user k.frame
  refine from_pc run.pc ?_
  go_step text run [r0, r12]
  rw [ite_eq_left (done n)]
  go_step text run [r2, len.2, known% k 136 8 (w.tab), known% k 144 8 (w.sink),
    known% k 160 8 b, known% k 168 8 8, known% k 176 8 8]
  exact ⟨len.1, k.get user 136 8 (by decide), k.get user 144 8 (by decide),
    k.get user 152 4 (by decide), k.get user 160 8 (by decide), k.get user 168 8 (by decide),
    k.get user 176 8 (by decide), k.below user deep, by dsimp only; decide, _, .refl, _,
    h.forget fun _ mem => .tail _ (.tail _ mem),
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- With the number of outputs written, the routine starts the output loop. -/
theorem outputStart
    (h : Bench p H layout w sp g depth I start first (held w tx b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (run : Runs (here + 539) sp g s) (ok : s.regs 0 = 0) (whole : Tx p I start tx) :
    CheckedArrives p s fun u => Runs (here + 611) sp g u ∧
      Loop tx (readLE start (tx + 32) 8) (TxRead.count start (tx + 32)) 0 u ∧
      Bench p H layout w sp g depth I start first (outputs w tx b link (readLE start (tx + 32) 8)
        (TxRead.count start (tx + 32))) cost msg u.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have tab := whole.output_table user k.frame
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 128 8 tx, tab.2]
  refine ⟨k.get user 128 8 (by decide), tab.1, ?_⟩
  go_put user code k text 96 8 (readLE start (tx + 32) 8) rfl
  have len := whole.output_count user k.frame
  go_step text run [len.2]
  refine ⟨len.1, ?_⟩
  go_put user code k text 88 8 (word (TxRead.count start (tx + 32))) rfl
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl, rfl⟩, h.turn k⟩

/-- The routine passes an output to its writer. -/
theorem outputCall
    (h : Bench p H layout w sp g depth I start first (outputs w tx b link table n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 611) sp g s) (loop : Loop tx table n j s) (lt : j < n)
    (few : n < 2 ^ 32) (whole : Tx p I start tx)
    (row : Span (fun x => p.readable x ∧ I x) (table + word (8 * j)) 8) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first ((80, 8, word j) :: outputs w tx b link table n)
        cost msg m ∧
      Enters btcdAMD64WriteTxOutBufBase (here + 679) sp g m u ∧
      Row w b (readLE start (table + word (8 * j)) 8) u := by
  obtain ⟨r2, r11, r12, r0⟩ := loop
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, r12]
  rw [ite_eq_right (more lt few)]
  go_step text run [r0]
  go_put user code k text 80 8 (word j) rfl
  have head := whole.field user k.frame 0 4 (by decide)
  rw [show tx + BitVec.ofNat 64 0 = tx from BitVec.add_zero _] at head
  have entry : readLE _ (table + word (8 * j)) 8 = readLE start (table + word (8 * j)) 8 :=
    k.frame.read (row.mono fun _ h => h.2)
  go_step text run [r0, r2, r11, entry_offset, entry, known% k 128 8 tx, known% k 136 8 (w.tab),
    known% k 144 8 (w.sink), known% k 160 8 b, known% k 168 8 8, known% k 176 8 8]
  exact ⟨user.read (row.mono fun _ h => h.1), head.1, k.get user 136 8 (by decide),
    k.get user 144 8 (by decide), k.get user 152 4 (by decide), k.get user 160 8 (by decide),
    k.get user 168 8 (by decide), k.get user 176 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, h.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- After an output the routine goes to the next one. -/
theorem outputNext
    (h : Bench p H layout w sp g depth I start first
      ((80, 8, word j) :: outputs w tx b link table n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (run : Runs (here + 679) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs (here + 611) sp g u ∧ Loop tx table n (j + 1) u ∧
      Bench p H layout w sp g depth I start first (outputs w tx b link table n) cost msg
        u.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_left (by decide)]
  go_step text 611 run [known% k 80 8 (word j), known% k 128 8 tx, known% k 96 8 table,
    known% k 88 8 (word n), next_index]
  exact ⟨k.get user 80 8 (by decide), k.get user 128 8 (by decide), k.get user 96 8 (by decide),
    k.get user 88 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl⟩,
    h.forget fun _ mem => .tail _ mem⟩

/-- After the last output the routine stores the lock time in the buffer and
passes it to the Write method. -/
theorem lockTime {v : UInt32}
    (h : Bench p H layout w sp g depth I start first (outputs w tx b link table n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 611) sp g s) (loop : Loop tx table n n s)
    (own : (b, 8) ∈ w.owns) (whole : Tx p I start tx)
    (value : (readLE start (tx + 56) 4).truncate 32 = v.toBitVec) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (held w tx b link) cost msg m ∧
      Enters w.kind.entry (here + 771) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 4 ∧ u.regs 7 = 8 ∧ Stored b (Codec.encode v) m := by
  obtain ⟨r2, r11, r12, r0⟩ := loop
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have field : UserSpan p.readable (tx + 56) 4 ∧ readLE s.mem (tx + 56) 4 =
    readLE start (tx + 56) 4 := whole.field user k.frame 56 4 (by decide)
  refine from_pc run.pc ?_
  go_step text run [r0, r12]
  rw [ite_eq_left (done n)]
  go_step text run [known% k 79 1 0]
  refine ⟨k.get user 79 1 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [r2, field.2, known% k 160 8 b]
  refine ⟨field.1, k.get user 160 8 (by decide), ?_⟩
  refine (h.forget fun _ mem => .tail _ (.tail _ mem)).fill user (k.forget fun _ mem =>
    .tail _ (.tail _ mem)) code own stored_nil (Codec.encode v) (encodeBitVecLE_length 4 _)
    (add_zero_word b).symm (number32 (by simpa using value)) (by decide) (by decide)
    fun q h k text stored => ?_
  go_step text run [known% k 136 8 (w.tab), known% k 144 8 (w.sink), known% k 176 8 8,
    (h.method user serves).2]
  exact ⟨k.get user 136 8 (by decide), (h.method user serves).1, k.get user 144 8 (by decide),
    k.get user 176 8 (by decide), k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine returns what the Write method answered. -/
theorem leave (h : Bench p H layout w sp g depth I start first (held w tx b link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64TxEncodeBody)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 771) sp g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 120#64) 8 = link := k.holds (120, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', r3]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end BtcLean.Impl.ISA.X86.Wire.Body
