import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.X86.EngineCalled
import BtcLean.Impl.ISA.X86.LoopWitnessGiven

/-!
  # What NewEngine keeps for the witness rules

  NewEngine stores the amount of the spent output and a pointer to three hashes of the
  transaction. For a witness program it also stores where the program is. The witness itself
  stays in the record of the input. Execute reads all of this much later.

  Checked claims:
  * After the return, the engine holds the amount and the hashes that its caller has given.
  * It refers to the witness of the input, and to the bytes of the witness program.
  * Execute can append a third script to the list.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (TxRead.entry)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script

/-- What the caller of NewEngine provides for the witness rules. The amount and the pointer
to the hashes are arguments. The items are in the order of the stack, so the last one of the
witness is the first one here. -/
structure WitnessArguments (p : Permissions) (I : Word → Prop) (m : Memory) (r : Nat → Word)
    (ctx : SpendContext) (wit : Word) (items : List Item) (room : Nat) : Prop where
  /-- The record of the input has the slice of the witness. -/
  slice : RV64.NewEngine.SliceAt m (TxRead.entry m (r 7 + 8) ctx.index + 64) wit
    (word items.length) (word room)
  /-- Its items. -/
  witness : Witnessed p I m wit items
  /-- They fit the main stack. -/
  few : items.length ≤ 1000
  /-- It is the witness of the Script rule. -/
  same : ctx.tx.inputWitness ctx.index = (items.map Item.bytes).reverse
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (r 11) = ctx.amount
  /-- The caller has computed the hashes. -/
  present : r 10 ≠ 0
  /-- They belong to the transaction. -/
  hashes : CachedHashes (Seen p I) m (r 10) ctx.tx.body

/-- The end of a string in memory. -/
theorem tail_text {P : Word → Prop} {m : Memory} {data : Word} {bytes front back : List UInt8}
    (whole : bytes = front ++ back) (span : Span P data bytes.length)
    (contents : ∀ j (lt : j < bytes.length), m (data + word j) = bytes[j].toBitVec) :
    Span P (data + word front.length) back.length ∧
      ∀ j (lt : j < back.length), m (data + word front.length + word j) = back[j].toBitVec := by
  subst whole
  rw [List.length_append] at span
  refine ⟨span.field front.length back.length le_rfl, fun j lt => ?_⟩
  have one := contents (front.length + j) (by rw [List.length_append]; omega)
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at one
  refine one.trans (congrArg UInt8.toBitVec ?_)
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra vm pair main alt : Word}
  {i count room ver : Nat} {sig pk program : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {s : State} {hash : Bool} {g : Option ProgramWords} {wit prog cap : Word}
  {items : List Item} {o : Word × Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

namespace EngineBase

variable (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
include h

/-- The record of an input has not moved. -/
theorem entry_same (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script
    (word sig.length) at_.cap s g o) :
    TxRead.entry s.mem (vm + 16) i = TxRead.entry m (r 7 + 8) i := by
  obtain ⟨-, -, -, tx⟩ := ret.arguments
  have byte (x : Word) (seen : Seen p I x) : s.mem x = m x := h.same ret x seen.2
  have table : readLE s.mem (vm + 16) 8 = readLE m (r 7 + 8) 8 := tx 1
  rw [TxRead.entry, TxRead.entry, table]
  refine read_kept byte (h.spans.ins.field (8 * i) 8 ?_)
  have size : Spend.TxRead.count m (r 7 + 8) = count := by
    have fits := at_.fits
    rw [Spend.TxRead.count, show r 7 + 8 + 8 = r 7 + 16 by rw [BitVec.add_assoc]; rfl,
      at_.size.2.2, word, BitVec.toNat_ofNat]
    omega
  have := at_.valid
  omega

/-- The engine refers to the witness and to the bytes of the program. -/
theorem witness_input (w : WitnessArguments p I m r ctx wit items room)
    (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) :
    WitnessInput p vm ctx.index prog program wit items room (taken vm pair J) s.mem := by
  have spend := h.spending ret arrival wide
  have at₀ := h.body.2
  have grown : ∀ x, I x → taken vm pair J x ∧ s.mem x = m x := fun x mem =>
    ⟨.inl (wide x mem), h.same ret x mem⟩
  have byte (x : Word) (seen : Seen p I x) : s.mem x = m x := h.same ret x seen.2
  have more : ∀ x, Seen p I x → Seen p (taken vm pair J) x := fun x s => ⟨s.1, .inl (wide x s.2)⟩
  have lt : i < Spend.TxRead.count m (r 7 + 8) := by
    have fits := at_.fits
    have valid := at_.valid
    rw [Spend.TxRead.count, show r 7 + 8 + 8 = r 7 + 16 by rw [BitVec.add_assoc]; rfl,
      at_.size.2.2, word, BitVec.toNat_ofNat]
    omega
  have record := (h.spans.input i lt).field 64 24 (by decide)
  have row : TxRead.entry s.mem (vm + 16) ctx.index = TxRead.entry m (r 7 + 8) ctx.index := by
    rw [← at₀]
    exact h.entry_same ret
  have own := spend.own.field 0 8 (by decide)
  rw [show vm + 72 + BitVec.ofNat 64 0 = vm + 72 from BitVec.add_zero _] at own
  rw [at₀] at record
  refine ⟨spend.tx, spend.lined, ⟨own, spend.index⟩, ?_, w.witness.kept grown, w.few,
    ⟨text.mono more, fun j lt => (byte _ (text.2 j lt)).trans (read j lt)⟩, some'⟩
  rw [row]
  exact ⟨(read_kept byte (record.field 0 8 (by decide))).trans w.slice.1,
    (read_kept byte (record.field 8 8 (by decide))).trans w.slice.2.1,
    (read_kept byte (record.field 16 8 (by decide))).trans w.slice.2.2⟩

/-- The engine holds the amount and the hashes. -/
theorem witness_given (w : WitnessArguments p I m r ctx wit items room)
    (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (wide : ∀ x, I x → J x) :
    WitnessGiven p ctx vm (taken vm pair J) s.mem := by
  obtain ⟨cache, amount⟩ := ret.cached
  have fixed (off n : Nat) (fits : off + n ≤ 440) {r' : Word × Nat} (mem : r' ∈ fixedWords vm)
      (inner : ∀ j < n, Hits r' (vm + word (off + j))) :
      Span (Seen p (taken vm pair J)) (vm + word off) n :=
    ⟨(arrival.engine.read.field off n fits).1, fun j hj =>
      ⟨(arrival.engine.read.field off n fits).2 j hj, .inr (.inr ⟨r', mem, by
        have := inner j hj
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this⟩)⟩⟩
  refine ⟨⟨fixed 416 8 (by decide) (r' := (vm + 416, 8)) (by simp [fixedWords]) fun j lt => ?_,
    fixed 96 8 (by decide) (r' := (vm, 128)) (.head _) fun j lt => hits_offset (by omega)⟩,
    amount ▸ w.amount, cache ▸ w.present, ?_⟩
  · have := hits_offset (a := vm + 416) (n := 8) (i := j) lt
    rwa [BitVec.add_assoc, show (416 : Word) = BitVec.ofNat 64 416 from rfl,
      ← BitVec.ofNat_add] at this
  · rw [cache]
    exact w.hashes.now (fun x s => ⟨s.1, .inl (wide x s.2)⟩) fun x seen => h.same ret x seen.2

/-- When Execute starts, the list of scripts has two rows and no free row. -/
theorem list_full {j : Job} {spare : Nat}
    (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (at₀ : j.p = p)
    (at₁ : j.pl.vm = vm ∧ j.pl.table = pair ∧ j.pl.count = 2) :
    Spare j (opening a r vm pair J spare) 2 (invoke s ra).mem := by
  obtain ⟨v, table, two⟩ := at₁
  have top : s.regs 4 = old + 208 := by
    rw [ret.top, h.top]
    bv_omega
  have list : readLE s.mem (vm + 144) 8 = word 2 :=
    (congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans ret.headers.1.2.2
  have high := arrival.list.read.1
  refine ⟨?_, ?_, ?_, .inl ⟨two, rfl⟩, ?_⟩
  · rw [v]
    exact (Spend.TxRead.Spans.keep (P := a.Off) (h.call_off arrival top)
      (arrival.engine.off.field 144 8 (by decide))).trans list
  · rw [table]
    exact ⟨ret.data.array.2.2.1, by omega⟩
  · rw [at₀, table, two]
    exact ⟨by omega, fun j lt =>
      ⟨arrival.list.read.2 j lt, .inr (.inl (hits_offset (a := pair) (n := 48) lt))⟩⟩
  · rw [spareRows, two]
    exact Extra.none

/-- When Execute starts, the engine holds the program and the witness, and the list of
scripts can grow. -/
theorem program_at {j : Job} {spare : Nat} (w : WitnessArguments p I m r ctx wit items room)
    (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s (some ⟨0, prog, word program.length, cap⟩) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) (at₀ : j.p = p)
    (at₁ : j.pl.vm = vm ∧ j.pl.table = pair ∧ j.pl.count = 2) :
    ProgramAt j (opening a r vm pair J spare) ctx.index prog program wit items room 2
      (invoke s ra).mem := by
  have full := h.list_full (ra := ra) (spare := spare) ret arrival at₀ at₁
  obtain ⟨v, table, two⟩ := at₁
  have top : s.regs 4 = old + 208 := by
    rw [ret.top, h.top]
    bv_omega
  have still : ∀ x, taken vm pair J x → (invoke s ra).mem x = s.mem x := fun x mem =>
    h.call_off arrival top x (arrival.taking.off x mem)
  have word' (off : Nat) (fits : off + 8 ≤ 440) :
      readLE (invoke s ra).mem (vm + word off) 8 = readLE s.mem (vm + word off) 8 :=
    Spend.TxRead.Spans.keep (P := a.Off) (h.call_off arrival top)
      (arrival.engine.off.field off 8 fits)
  obtain ⟨version, ptr, len, -⟩ := ret.words
  refine ⟨?_, ?_, full⟩
  · rw [at₀, v]
    exact (h.witness_input w ret arrival wide text read some').steady fun x mem =>
      ⟨mem, still x mem⟩
  · rw [v]
    exact ⟨(word' 392 (by decide)).trans ptr, (word' 400 (by decide)).trans len,
      (word' 384 (by decide)).trans version⟩

end EngineBase

end BtcLean.Impl.ISA.X86.NewEngine
