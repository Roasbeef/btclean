import BtcLean.Impl.ISA.SpentTable
import BtcLean.Impl.ISA.X86.SigHashesEnter
import BtcLean.Impl.ISA.X86.WireTx

/-!
  # The whole scan of newTxSigHashes on x86-64

  This module joins the blocks of one turn and then all turns.

  Checked claims:
  * If the scan finds no flag for the version 0 rules, every input spends a
    Taproot program.
  * If the scan finds no flag for the Taproot rules, no input with an outpoint
    that is not null spends a Taproot program.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SigHashes (NullAt TapAt)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link tx ptr len cap o v0 v1 w0 w1 table n : Word} {depth cost k most : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {outs : List TxOut}

/-- The output that input `j` spends. -/
abbrev spentRow (start : Memory) (ptr : Word) (j : Nat) : Word :=
  readLE start (ptr + word (8 * j)) 8

/-- The flags cover the first `k` inputs. -/
def Covers (start : Memory) (tx ptr v0 v1 : Word) (k : Nat) : Prop :=
  ∀ j, j < k → (¬TapAt start (spentRow start ptr j) → v0 &&& 0xff ≠ 0) ∧
    (TapAt start (spentRow start ptr j) → ¬NullAt start (TxRead.entry start (tx + 8) j) →
      v1 &&& 0xff ≠ 0)

/-- One more input. -/
theorem Covers.next (h : Covers start tx ptr v0 v1 k) (old : v0 &&& 0xff ≠ 0 → w0 &&& 0xff ≠ 0)
    (new : v1 &&& 0xff ≠ 0 → w1 &&& 0xff ≠ 0)
    (one : ¬TapAt start (spentRow start ptr k) → w0 &&& 0xff ≠ 0)
    (two : TapAt start (spentRow start ptr k) → ¬NullAt start (TxRead.entry start (tx + 8) k) →
      w1 &&& 0xff ≠ 0) : Covers start tx ptr w0 w1 (k + 1) := by
  intro j lt
  by_cases last : j = k
  · subst last
    exact ⟨one, two⟩
  have ⟨left, right⟩ := h j (by omega)
  exact ⟨fun no => old (left no), fun yes no => new (right yes no)⟩

/-- The memory of the caller that the scan reads. -/
structure ScanInputs (p : Permissions) (I : Word → Prop) (start : Memory) (tx ptr len : Word)
    (outs : List TxOut) (most : Nat) : Prop where
  /-- The transaction. -/
  spans : TxRead.Spans (fun x => p.readable x ∧ I x) start tx
  /-- It has few inputs. -/
  few : TxRead.count start (tx + 8) < 2 ^ 32
  /-- The spent outputs. -/
  spent : SpentTable (fun x => p.readable x ∧ I x) start ptr outs most
  /-- There is one for each input. -/
  size : outs.length = TxRead.count start (tx + 8)
  /-- The caller passes their number. -/
  len : len = word outs.length

/-- The two flags after a turn: the scan goes on, or both flags are set. -/
def Turned (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap : Word) (cost k : Nat) (s : State) : Prop :=
  ∃ w0 w1 : Word, (Covers start tx ptr w0 w1 (k + 1) ∧ Scanning p H sp g depth I start o link tx
      ptr len cap (readLE start (tx + 8) 8) (word (TxRead.count start (tx + 8))) cost (body + 160)
        (k + 1) w0 w1 s) ∨
    (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧ Decided p H sp g depth I start o link tx ptr len cap
      (readLE start (tx + 8) 8) (word (TxRead.count start (tx + 8))) cost w0 w1 s

/-- After the test of the outpoint the function reads the spent script. -/
theorem scanRest (user : Canonical p) (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (given : ScanInputs p I start tx ptr len outs most) (lt : k < TxRead.count start (tx + 8))
    (covers : Covers start tx ptr v0 v1 k)
    (h : Scanning p H sp g depth I start o link tx ptr len cap (readLE start (tx + 8) 8)
      (word (TxRead.count start (tx + 8))) cost (body + 371) k v0 v1 s) :
    Served p lib (Turned p H sp g depth I start o link tx ptr len cap cost k) s := by
  have few := given.few
  have size := given.size
  have inside : k < outs.length := size ▸ lt
  have length : len.toNat = outs.length := by
    rw [given.len]
    exact Nat.mod_eq_of_lt (by omega)
  have row := given.spent.row k inside
  refine .block (scanScript user code h (by omega) (by omega) (given.spent.cell inside) rfl
    row.some row.record (by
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
theorem scanTurn (user : Canonical p) (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (compares : Compares p I start) (given : ScanInputs p I start tx ptr len outs most)
    (deep : 8 ≤ depth) (lt : k < TxRead.count start (tx + 8)) (covers : Covers start tx ptr v0 v1 k)
    (h : Scanning p H sp g depth I start o link tx ptr len cap (readLE start (tx + 8) 8)
      (word (TxRead.count start (tx + 8))) cost (body + 160) k v0 v1 s) :
    Served p lib (Turned p H sp g depth I start o link tx ptr len cap cost k) s := by
  have few := given.few
  have number : (word (TxRead.count start (tx + 8))).toNat = TxRead.count start (tx + 8) :=
    Nat.mod_eq_of_lt (by omega)
  have record := given.spans.input k lt
  have outpoint : Span (fun x => p.readable x ∧ I x) (TxRead.entry start (tx + 8) k) 36 :=
    ⟨by have := record.1; omega, fun i hi => record.2 i (by omega)⟩
  refine .block (scanCopy user code h (by omega) (by omega)
    (given.spans.ins.field (8 * k) 8 (by omega)) rfl outpoint)
    fun t ⟨ht, bytes⟩ => ?_
  by_cases index : readLE t.mem (sp + 196) 4 = 0xffffffff
  swap
  · exact .block (scanOther user code ht index) fun u hu => scanRest user code given lt covers hu
  refine .block (scanLast user code ht index deep) fun u ⟨hu, r0, r3, r1⟩ => ?_
  refine .block (scanEqual (w := words t.mem (sp + word 164)) (l := [(200, 8, word k),
    (130, 1, v1 &&& 0xff), (131, 1, v0 &&& 0xff), (208, 8, word (TxRead.count start (tx + 8))),
    (256, 8, readLE start (tx + 8) 8), (264, 8, o),
    (288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (280, 8, link)]) user compares
    (hu.forget (by simp +contextual) (by simp)) deep r0 r3 r1) fun q ⟨hq, equal⟩ => ?_
  refine .block (scanNull user code (hq.forget (fun f mem => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto) (by simp)))
    fun x done => ?_
  rcases done with ⟨null, hx⟩ | hx
  swap
  · exact scanRest user code given lt covers hx
  have zero := equal null
  have isNull : NullAt start (TxRead.entry start (tx + 8) k) := by
    refine ⟨fun i small => ?_, (copiedIndex bytes).symm.trans index⟩
    refine (bytes i (by omega)).symm.trans ?_
    rw [wordsByte t.mem (sp + word 164) i, zero _ (by omega)]
    simp
  refine .done ⟨1, v1, .inl ⟨covers.next (fun _ => by decide) (fun yes => yes)
    (fun _ => by decide) (fun _ no => absurd isNull no), hx⟩⟩

/-- All turns of the scan. -/
theorem scanTurns {k : Nat} {v0 v1 : Word} {s : State} (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (compares : Compares p I start) (given : ScanInputs p I start tx ptr len outs most)
    (deep : 8 ≤ depth) (le : k ≤ TxRead.count start (tx + 8))
    (covers : Covers start tx ptr v0 v1 k)
    (h : Scanning p H sp g depth I start o link tx ptr len cap (readLE start (tx + 8) 8)
      (word (TxRead.count start (tx + 8))) cost (body + 160) k v0 v1 s) :
    Served p lib (fun u => ∃ w0 w1 : Word, Covers start tx ptr w0 w1 (TxRead.count start (tx + 8)) ∧
      Decided p H sp g depth I start o link tx ptr len cap (readLE start (tx + 8) 8)
        (word (TxRead.count start (tx + 8))) cost w0 w1 u) s := by
  by_cases lt : k < TxRead.count start (tx + 8)
  · refine (scanTurn user code compares given deep lt covers h).bind
      fun t ⟨w0, w1, done⟩ => ?_
    rcases done with ⟨covers, again⟩ | ⟨both, done⟩
    · exact scanTurns user code compares given deep lt covers again
    exact .done ⟨w0, w1, fun _ _ => ⟨fun _ => both.1, fun _ _ => both.2⟩, done⟩
  obtain rfl : k = TxRead.count start (tx + 8) := by omega
  exact .block (scanEnd code h rfl) fun t ht => .done ⟨v0, v1, covers, ht⟩
termination_by TxRead.count start (tx + 8) - k
decreasing_by omega

end BtcLean.Impl.ISA.X86.SigHashes
