import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.LoopTaprootCases
import BtcLean.Impl.ISA.X86.EngineCalled
import BtcLean.Impl.ISA.X86.EngineHashes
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

/-- What the caller of NewEngine provides for the witness rules. The amount is an argument. The
items are in the order of the stack, so the last one of the
witness is the first one here. -/
structure WitnessArguments (p : Permissions) (I : Word → Prop) (m : Memory) (r : Nat → Word)
    (ctx : SpendContext) (wit : Word) (items : List Item) (room : Nat) : Prop where
  /-- The record of the input has the slice of the witness. -/
  slice : RV64.NewEngine.SliceAt m (TxRead.entry m (r 7 + 8) ctx.index + 64) wit
    (word items.length) (word room)
  /-- Its items. -/
  witness : Witnessed p I m wit items
  /-- btcd reads at most 4,000,000 items from the network. -/
  small : items.length < 2 ^ 29
  /-- It is the witness of the Script rule. -/
  same : ctx.tx.inputWitness ctx.index = (items.map Item.bytes).reverse
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (r 11) = ctx.amount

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
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra vm pair main alt x : Word}
  {i count room ver : Nat} {sig pk program : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {s : State} {hash : Bool} {g : Option ProgramWords} {wit prog cap : Word}
  {items : List Item} {o : Word × Word} {sc : Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}

namespace EngineBase

variable (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
include h

/-- The record of an input has not moved. -/
theorem entry_same (ret : Rested hash I vm pair main alt r x m at_.script
    (word sig.length) at_.cap s g o) :
    TxRead.entry s.mem (vm + 16) i = TxRead.entry m (r 7 + 8) i := by
  obtain ⟨-, -, -, tx⟩ := ret.arguments
  have byte (x : Word) (seen : Seen p I x) : s.mem x = m x := ret.same x seen.2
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

/-- The program follows two opcodes in the output script. -/
theorem native_text (found : witnessProgram? pk = some (ver, program)) :
    (Span (Seen p I) (r 0 + 2) program.length ∧
      ∀ j (lt : j < program.length), m (r 0 + 2 + word j) = program[j].toBitVec) ∧
      r 0 + 2 ≠ 0 ∧ program.length < 2 ^ 63 := by
  obtain ⟨op, shape, low, high⟩ := version_shape found
  have fits := h.scripts.2.1
  refine ⟨?_, fun zero => ?_, by omega⟩
  · have whole : Span (Seen p I) (r 0) pk.length := ⟨fits, fun j lt =>
      ⟨((h.locking.access.lookup j lt).2.2.1.2 j lt).2, h.scripts.2.2 j lt⟩⟩
    exact tail_text (front := [op, UInt8.ofNat program.length]) shape whole h.locking.contents
  · have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at this
    change ((r 0).toNat + 2) % 2 ^ 64 = 0 at this
    have size : pk.length = program.length + 2 := congrArg List.length shape
    omega

/-- The engine refers to the witness and to the bytes of the program. The inputs `K` of Execute
are any that cover them. -/
theorem witness_held_in {K : Word → Prop}
    (slice : RV64.NewEngine.SliceAt m (TxRead.entry m (r 7 + 8) ctx.index + 64) wit
      (word items.length) (word room)) (held : Witnessed p I m wit items)
    (small : items.length < 2 ^ 29)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (cover : Covers vm pair I K)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) :
    WitnessHeld p vm ctx.index prog program wit items room K s.mem := by
  have spend := h.spending_in ret arrival cover
  have at₀ := h.body.2
  have grown : ∀ x, I x → K x ∧ s.mem x = m x := fun x mem =>
    ⟨cover.old x mem, ret.same x mem⟩
  have byte (x : Word) (seen : Seen p I x) : s.mem x = m x := ret.same x seen.2
  have more : ∀ x, Seen p I x → Seen p K x := fun x s => ⟨s.1, cover.old x s.2⟩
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
  refine ⟨spend.tx, spend.lined, ⟨own, spend.index⟩, ?_, held.kept grown, small,
    ⟨text.mono more, fun j lt => (byte _ (text.2 j lt)).trans (read j lt)⟩, some'⟩
  rw [row]
  exact ⟨(read_kept byte (record.field 0 8 (by decide))).trans slice.1,
    (read_kept byte (record.field 8 8 (by decide))).trans slice.2.1,
    (read_kept byte (record.field 16 8 (by decide))).trans slice.2.2⟩

/-- The same for the arguments of a caller. -/
theorem witness_input_in {K : Word → Prop} (w : WitnessArguments p I m r ctx wit items room)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (cover : Covers vm pair I K)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) :
    WitnessHeld p vm ctx.index prog program wit items room K s.mem :=
  h.witness_held_in w.slice w.witness w.small ret arrival cover text read some'

omit h in
/-- The engine holds the amount and the hashes. The inputs `K` of Execute are any that cover
them. -/
theorem witness_given_in {K : Word → Prop} (w : WitnessArguments p I m r ctx wit items room)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s g o) (arrival : Arrival p H a (r 14) J vm pair main alt s.mem)
    (cover : Covers vm pair I K) (some' : x ≠ 0)
    (hashes : CachedHashes (Seen p K) s.mem x ctx.tx.body) : WitnessGiven p ctx vm K s.mem := by
  obtain ⟨cache, amount⟩ := ret.cached
  have fixed (off n : Nat) (fits : off + n ≤ 440)
      (inner : ∀ j < n, K (vm + word off + word j)) : Span (Seen p K) (vm + word off) n :=
    ⟨(arrival.engine.read.field off n fits).1, fun j hj =>
      ⟨(arrival.engine.read.field off n fits).2 j hj, inner j hj⟩⟩
  refine ⟨⟨fixed 416 8 (by decide) fun j lt => cover.cache _ (hits_offset lt),
    fixed 96 8 (by decide) fun j lt => cover.first _ ?_⟩,
    amount ▸ w.amount, cache.symm ▸ some', cache.symm ▸ hashes⟩
  have := hits_offset (a := vm) (n := 128) (i := 96 + j) (by omega)
  rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- When Execute starts, the list of scripts has two rows and no free row. -/
theorem list_full {j : Job} {spare : Nat}
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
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
    exact ⟨ret.lined.2.1, by omega⟩
  · rw [at₀, table, two]
    exact ⟨by omega, fun j lt =>
      ⟨arrival.list.read.2 j lt, .inr (.inl (hits_offset (a := pair) (n := 48) lt))⟩⟩
  · rw [spareRows, two]
    exact Extra.none

/-- When Execute starts, the engine holds the program and the witness, and the list of
scripts can grow. -/
theorem program_at {j : Job} {spare : Nat} (w : WitnessArguments p I m r ctx wit items room)
    (ret : Rested hash I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s (some ⟨0, prog, word program.length, cap⟩) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) (at₀ : j.p = p)
    (at₁ : j.pl.vm = vm ∧ j.pl.table = pair ∧ j.pl.count = 2) :
    ProgramHeld j (opening a r vm pair J spare) ctx.index prog program wit items room 2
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
    exact (h.witness_input_in w ret arrival (taken_covers wide) text read some').steady fun x mem =>
      ⟨mem, still x mem⟩
  · rw [v]
    exact ⟨(word' 392 (by decide)).trans ptr, (word' 400 (by decide)).trans len,
      (word' 384 (by decide)).trans version⟩

end EngineBase

end BtcLean.Impl.ISA.X86.NewEngine
