import BtcLean.Impl.ISA.RV64.EngineLateCaller
import BtcLean.Impl.ISA.RV64.GoRuntimeLate
import BtcLean.Impl.ISA.RV64.ModelEntry
import BtcLean.Impl.ISA.RV64.ModelLedger
import BtcLean.Impl.ISA.RV64.ModelLinked
import BtcLean.Impl.ISA.Spend.MessageSizes

/-!
  # A caller without cached hashes in the example on RV64

  The caller in this example passes nil for the cached signature hashes. It
  gives a fetcher that finds every spent output. NewEngine then calls the
  fetcher for each input and computes the hashes.

  Checked claims:
  * The example memory and the modeled Go runtime supply what fetchPrevOuts and
    newTxSigHashes need, if no two inputs spend the same outpoint.
  * They meet every premise about such a caller, and enough heap is left for
    Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (searchBase)
open BtcLean.Impl.ISA.RV64.SigHashes (hashesType)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 65536

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- Check a list entry by entry. -/
local macro "find_symbols" l:ident : tactic => `(tactic| (
  repeat refine List.forall_mem_cons.mpr ⟨by find_symbol $l, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil))

variable {c : Scene} {flags : Script.Flags} {amount link : Word}

/-- A message that newTxSigHashes hashes has at most this many bytes. -/
def lateBytes : Nat := 2 ^ 30

/-- What one call of the fetcher or of newTxSigHashes takes from the heap at most. -/
def lateFee : Nat := Runtime.fare lateBytes

/-- The registers of a caller that passes no cached hashes. It gives the fetcher that finds all
spent outputs. -/
abbrev supplying (c : Scene) (flags : Script.Flags) (amount link : Word) : Nat → Word :=
  handing 0 c flags amount link Scene.ledger Scene.finder

/-- The output that the fetcher finds for an outpoint. -/
def Scene.lookup (c : Scene) (point : OutPoint) : Option TxOut :=
  c.outs[(c.body.inputs.val.map TxIn.prevout).idxOf point]?

/-- What the caller knows about the spent outputs. No two inputs spend the same outpoint, there is
one output for each input, and the scripts of these outputs have at most 512 MiB together. -/
structure Scene.Spends (c : Scene) : Prop where
  /-- The outpoints differ. -/
  apart : (c.body.inputs.val.map TxIn.prevout).Nodup
  /-- There is one output for each input. -/
  every : c.outs.length = c.body.inputs.val.length
  /-- The size of the scripts. -/
  long : (Scene.locks c.outs).flatten.length ≤ 2 ^ 29

/-- The memory holds all spent outputs. -/
theorem Scene.Spends.all (s : c.Spends) (l : c.Fits) : c.known = c.outs :=
  ite_eq_left ⟨s.every.trans_le l.bounds.inputs, s.long⟩

/-- The fetcher finds the output of every input. -/
theorem Scene.Spends.found (s : c.Spends) :
    c.outs.map Option.some = c.body.inputs.val.map (c.lookup ·.prevout) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_map, s.every]) fun k one two => ?_
  rw [List.length_map] at one two
  rw [List.getElem_map, List.getElem_map, Scene.lookup]
  have here : k < (c.body.inputs.val.map TxIn.prevout).length := by rwa [List.length_map]
  have point : c.body.inputs.val[k].prevout = (c.body.inputs.val.map TxIn.prevout)[k] := by
    rw [List.getElem_map]
  rw [point, s.apart.idxOf_getElem k here, List.getElem?_eq_getElem one]

/-- The functions of newTxSigHashes. -/
private theorem late_texts :
    ∀ t ∈ (SigHashes.body, btcdRV64NewTxSigHashesBody) :: SigHashes.texts, t ∈ code := by
  unfold SigHashes.texts
  find_symbols code

/-- The constants of newTxSigHashes. -/
private theorem late_constants : ∀ t ∈ hashesType :: SigHashes.constants, t ∈ data := by
  have buffer : SigHashes.bufferType = (btcdRV64BufferTypeBase, btcdRV64BufferType) := rfl
  unfold SigHashes.constants
  rw [buffer]
  find_symbols data

/-- The transaction, as fetchPrevOuts and newTxSigHashes read it. -/
private theorem whole (l : c.Fits) : SigHashes.Tx permissions given c.start 0x2000 := by
  obtain ⟨spans, lined, sized, -⟩ := transaction l
  exact ⟨Legacy.spans_mono (fun _ h => ⟨given_readable h, h⟩) spans, lined, sized.full,
    sized.short.trans (by decide)⟩

/-- The memory and the runtime supply what the two functions need. -/
theorem hash_supplies (l : c.Fits) (s : c.Spends) :
    HashSupplies permissions goLibrary arena.strict given c.start 0x1000 lateFee lateBytes
      0x2000 Scene.ledger Scene.finder searchBase c.lookup c.outs := by
  have body : Spend.TxRead.body c.start 0x2000 = c.body := (transaction l).2.2.2.1
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ code) := linked l.based mem
  have few : c.outs.length ≤ 2 ^ 15 := s.every.trans_le l.bounds.inputs
  have flag : Span given Execute.vectorFlag 1 := Low.held (by unfold Low; decide)
  have off : Span given btcdRV64Barrier 4 := Low.held (by unfold Low; decide)
  exact {
    given := {
      code := text (by find_symbol code)
      barrier := ⟨off.mono fun _ h => ⟨given_readable h, h⟩, barrier_off l⟩
      whole := whole l
      some := by decide
      slot := ⟨high_given (by decide) (by decide), ledger_method l, by decide⟩
      fetches := by
        have run := Runtime.finds (own := hashing permissions arena.strict) (A := arena)
          (depth := 0x1000) (fee := lateFee) (most := lateBytes) (whole l) (outs := c.outs)
          (obj := Scene.finder)
          ⟨high_given (by decide) (by decide), ledger_tx l⟩ (by rw [body]; exact s.every)
          fun k lt => ledger_output l (s.all l) lt (by decide)
        rw [body] at run
        exact run
      found := by
        rw [body]
        exact s.found }
    rows := Runtime.lists usable
    hops := text (by find_symbol code)
    make := text (by find_symbol code)
    type := constant l (by find_symbol data)
    tools := Runtime.computes usable performs (by decide) (by decide) le_rfl (linkage l)
      (fun t mem => linked l (late_texts t mem)) (fun t mem => constant l (late_constants t mem))
      ⟨text (by find_symbol code), text (by find_symbol code), flag.mono fun _ => given_readable,
        flag, loaded l (seg := .image Execute.vectorFlag #[0]) (field_mem (by simp [fields]))⟩
    engine := text (by find_symbol code)
    outputs := by
      rw [body]
      exact l.bounds.output_bytes.trans (by decide)
    points := by
      unfold SigHashes.points
      rw [body]
      exact l.bounds.point_bytes.trans (by decide)
    numbers := by
      unfold SigHashes.numbers
      rw [body]
      exact l.bounds.number_bytes.trans (by decide)
    amounts := (Spend.amount_bytes few).trans (by decide)
    scripts := (Spend.scripts_bytes s.long).trans (by
      have : 9 * c.outs.length + 2 ^ 29 ≤ 2 ^ 30 := by omega
      exact this) }

/-- What fetchPrevOuts and newTxSigHashes take from the heap at most. -/
theorem late_cost (l : c.Fits) (s : c.Spends) :
    lateCost arena.strict lateFee c.outs.length
      (Spend.TxRead.count c.start (0x2000 + 32)) + (10000 * fee + rest) ≤
    8 * (7 * 2 ^ 49 - 2 ^ 23 - 6081) := by
  have few : c.outs.length ≤ 2 ^ 15 := s.every.trans_le l.bounds.inputs
  have outs : Spend.TxRead.count c.start (0x2000 + 32) = c.body.outputs.val.length := by
    rw [← Spend.TxRead.body_outputs, (transaction l).2.2.2.1]
  have more := l.bounds.outputs
  rw [← outs] at more
  generalize Spend.TxRead.count c.start (0x2000 + 32) = n at more
  simp only [lateCost, FetchAll.fetchCost, SigHashes.fullCost, SigHashes.baseCost,
    SigHashes.extraCost, SigHashes.prevsCost, SigHashes.seqsCost, SigHashes.outputsCost, charge_eq,
    lateFee, Runtime.fare, lateBytes, rest, fee]
  omega

/-- The example meets every premise about a caller without cached hashes. -/
theorem hashes_late (l : c.Fits) (s : c.Spends) :
    HashesLate permissions goLibrary live given respond arena.strict (seat 0x3000)
      (10000 * fee + rest) c.start (supplying c flags amount link) root 0xc000 (word c.sig.length)
      (word c.sig.length) c.outs 0x1000 lateFee lateBytes searchBase c.lookup where
  nil := rfl
  supplies := hash_supplies l s
  deep := by decide
  top := (by decide : 136 ≤ 136)
  cached heap room := GoBump.strict_cached usable.1 (by
    have : 0 < 10000 * fee + rest := by decide
    exact this.trans_le room)
  later hash g vm pair main alt t reached := by
    obtain ⟨mid, model, via, more, ready, -⟩ := reached
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, used, valid⟩ := rest_place (start_used l) via more
    refine ⟨arrival_at l (by decide) used.1 (used.2.trans (by decide)) (given_same
      ready.2.2.2.2.2.2.kept), (late_cost l s).trans (room_at used.2 valid)⟩

end BtcLean.Impl.ISA.RV64.Model
