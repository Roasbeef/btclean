import BtcLean.Impl.ISA.RV64.SigHashesEnter
import BtcLean.Impl.ISA.SigHashesCovers
import BtcLean.Impl.ISA.SpentTable

/-!
  # The whole scan of newTxSigHashes on RV64

  This module joins the blocks of one turn and then all turns.

  Checked claims:
  * If the scan finds no flag for the version 0 rules, every input spends a
    Taproot program.
  * If the scan finds no flag for the Taproot rules, no input with an outpoint
    that is not null spends a Taproot program.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Taproot

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link tx ptr len cap o v0 v1 w0 w1 table n : Word} {depth cost k most : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {outs : List TxOut}

/-- The memory of the caller that the scan reads. -/
structure ScanInputs (p : Permissions) (I : Word → Prop) (start : Memory) (tx ptr len : Word)
    (outs : List TxOut) (most : Nat) : Prop where
  /-- The transaction. -/
  spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned start tx
  /-- It has few inputs. -/
  few : TxRead.count start (tx + 8) < 2 ^ 32
  /-- The spent outputs. -/
  spent : SpentTable (fun x => p.readable x ∧ I x) start ptr outs most
  /-- Their table is aligned. -/
  even : ptr.toNat % 8 = 0
  /-- There is one for each input. -/
  size : outs.length = TxRead.count start (tx + 8)
  /-- The caller passes their number. -/
  len : len = word outs.length

/-- The state at the start of the turn `k`. -/
abbrev AtTurn (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap : Word) (cost k : Nat) (v0 v1 : Word)
    (s : State) : Prop :=
  Turning p H sp g depth I start o link tx ptr len cap (readLE start (tx + 8) 8)
    (word (TxRead.count start (tx + 8))) cost k v0 v1 s

/-- The two flags after the scan. -/
abbrev AfterScan (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap : Word) (cost : Nat) (v0 v1 : Word)
    (s : State) : Prop :=
  Decided p H sp g depth I start o link tx ptr len cap (word (TxRead.count start (tx + 8))) cost
    v0 v1 s

/-- The two flags after a turn: the scan goes on, or both flags are set. -/
def Turned (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap : Word) (cost k : Nat) (s : State) : Prop :=
  ∃ w0 w1 : Word, (Covers start tx ptr w0 w1 (k + 1) ∧
      AtTurn p H sp g depth I start o link tx ptr len cap cost (k + 1) w0 w1 s) ∨
    (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧
      AfterScan p H sp g depth I start o link tx ptr len cap cost w0 w1 s

/-- After the test of the outpoint the function reads the spent script. -/
theorem scanRest (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (given : ScanInputs p I start tx ptr len outs most) (lt : k < TxRead.count start (tx + 8))
    (covers : Covers start tx ptr v0 v1 k)
    (h : Scanning p H sp g depth I start o link tx ptr len cap (readLE start (tx + 8) 8)
      (word (TxRead.count start (tx + 8))) cost (body + 312) k v0 v1 s) :
    Served p lib (Turned p H sp g depth I start o link tx ptr len cap cost k) s := by
  have few := given.few
  have size := given.size
  have inside : k < outs.length := size ▸ lt
  have length : len.toNat = outs.length := by
    rw [given.len]
    exact Nat.mod_eq_of_lt (by omega)
  have row := given.spent.row k inside
  refine .block (scanScript code h (by omega) (by omega) (given.spent.cell inside)
    (lined_word given.even (by omega)) rfl row.some row.record row.lined (by
      have script := row.script
      rw [TxRead.count, BitVec.add_assoc] at script
      exact script)) fun t ⟨ht, what⟩ => ?_
  refine .block (scanJudge code ht) fun u ⟨w0, w1, which, done⟩ => .done ⟨w0, w1, ?_⟩
  refine done.imp (fun at_ => ⟨?_, at_⟩) id
  rcases which with ⟨none, rfl, rfl⟩ | ⟨some, rfl, rfl⟩
  · exact covers.next (fun _ => by decide) (fun yes => yes) (fun _ => by decide)
      fun tap _ => absurd none (what.mpr tap)
  have set : (v1 ||| 1) &&& 0xff ≠ 0 := by bv_decide
  exact covers.next (fun yes => yes) (fun _ => set) (fun no => absurd (what.mp some) no)
    fun _ _ => set

/-- One turn of the scan. -/
theorem scanTurn (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (compares : Compares p I start) (given : ScanInputs p I start tx ptr len outs most)
    (lt : k < TxRead.count start (tx + 8)) (covers : Covers start tx ptr v0 v1 k)
    (h : AtTurn p H sp g depth I start o link tx ptr len cap cost k v0 v1 s) :
    Served p lib (Turned p H sp g depth I start o link tx ptr len cap cost k) s := by
  have few := given.few
  have number : (word (TxRead.count start (tx + 8))).toNat = TxRead.count start (tx + 8) :=
    Nat.mod_eq_of_lt (by omega)
  have record := given.spans.input k lt
  have outpoint : Span (fun x => p.readable x ∧ I x) (TxRead.entry start (tx + 8) k) 36 :=
    ⟨by have := record.1; omega, fun i hi => record.2 i (by omega)⟩
  have entry := given.spans.ins.field (8 * k) 8 (by omega)
  refine .block (scanCopy (row := TxRead.entry start (tx + 8) k) code h.1 (by omega) (by omega)
    ⟨⟨lined_word given.lined.ins (by omega), entry.mono fun _ h => h.1⟩, fun m frame =>
      frame.read (entry.mono fun _ h => h.2)⟩ outpoint
    (by have := given.lined.input k lt; omega)) fun t ⟨ht, bytes⟩ => ?_
  by_cases index : readLE t.mem (sp + 204) 4 = 0xffffffff
  swap
  · refine .block (scanOther code ht index) fun u ⟨hu, zero⟩ => ?_
    refine .block (scanNull code hu (.inl zero)) fun x done => ?_
    rcases done with ⟨one, _⟩ | hx
    · rw [zero] at one
      exact absurd one (by decide)
    exact scanRest code given lt covers hx
  refine .block (scanLast code ht index) fun u ⟨hu, r1, r10, r11, r12⟩ => ?_
  refine .block (scanEqual (w := words t.mem (sp + word 172)) compares hu
    (fun f mem => List.mem_append_right _ mem)
    (fun f mem => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem)))
    r1 (by decide) r10 r11 r12) fun q ⟨hq, bit, equal⟩ => ?_
  refine .block (scanReload code hq) fun q' ⟨hq, five⟩ => ?_
  refine .block (scanNull code hq (by rw [five]; exact bit)) fun x done => ?_
  rcases done with ⟨null, hx⟩ | hx
  swap
  · exact scanRest code given lt covers hx
  have zero := equal (five.symm.trans null)
  have isNull : NullAt start (TxRead.entry start (tx + 8) k) := by
    refine ⟨fun i small => ?_, (copiedIndex bytes).symm.trans index⟩
    refine (bytes i (by omega)).symm.trans ?_
    rw [wordsByte t.mem (sp + word 172) i, zero _ (by omega)]
    simp
  refine .done ⟨1, v1, .inl ⟨covers.next (fun _ => by decide) (fun yes => yes)
    (fun _ => by decide) (fun _ no => absurd isNull no), hx⟩⟩

/-- All turns of the scan. -/
theorem scanTurns {k : Nat} {v0 v1 : Word} {s : State}
    (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (compares : Compares p I start) (given : ScanInputs p I start tx ptr len outs most)
    (le : k ≤ TxRead.count start (tx + 8)) (covers : Covers start tx ptr v0 v1 k)
    (h : AtTurn p H sp g depth I start o link tx ptr len cap cost k v0 v1 s) :
    Served p lib (fun u => ∃ w0 w1 : Word, Covers start tx ptr w0 w1 (TxRead.count start (tx + 8)) ∧
      AfterScan p H sp g depth I start o link tx ptr len cap cost w0 w1 u) s := by
  by_cases lt : k < TxRead.count start (tx + 8)
  · refine (scanTurn code compares given lt covers h).bind fun t ⟨w0, w1, done⟩ => ?_
    rcases done with ⟨covers, again⟩ | ⟨both, done⟩
    · exact scanTurns code compares given lt covers again
    exact .done ⟨w0, w1, fun _ _ => ⟨fun _ => both.1, fun _ _ => both.2⟩, done⟩
  obtain rfl : k = TxRead.count start (tx + 8) := by omega
  exact .block (scanEnd code h rfl) fun t ht => .done ⟨v0, v1, covers, ht⟩
termination_by TxRead.count start (tx + 8) - k
decreasing_by omega

end BtcLean.Impl.ISA.RV64.SigHashes
