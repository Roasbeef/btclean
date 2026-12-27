import BtcLean.Impl.ISA.SpentTable

/-!
  # A table of spent outputs that is partly filled

  fetchPrevOuts fills a table of pointers from the first entry to the last one.
  This module describes the first entries.

  Checked claims:
  * The filled part stays valid while its bytes do.
  * A full table gives the slice that newTxSigHashes reads.
-/

namespace BtcLean.Impl.ISA.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The record at `at_` holds the output `out`, and the capacity of the script
covers its length. -/
structure OutputAt (P : Word → Prop) (m : Memory) (at_ : Word) (out : TxOut) (most : Nat) :
    Prop where
  /-- The output. -/
  spent : Taproot.SpentAt P m at_ out most
  /-- The capacity. -/
  full : TxRead.count m (at_ + 8) ≤ (readLE m (at_ + 24) 8).toNat ∧
    (readLE m (at_ + 24) 8).toNat < 2 ^ 63

/-- The first `k` entries of the table at `ptr` point to the first outputs. -/
def SpentRows (P : Word → Prop) (m : Memory) (ptr : Word) (outs : List TxOut) (most k : Nat) :
    Prop :=
  ∀ j (lt : j < outs.length), j < k →
    OutputAt P m (readLE m (ptr + word (8 * j)) 8) outs[j] most

variable {P Q : Word → Prop} {m heap : Memory} {ptr at_ : Word} {out : TxOut} {outs : List TxOut}
  {most k : Nat}

/-- The record stays valid while its bytes do. -/
theorem OutputAt.kept (h : OutputAt P m at_ out most) (same : ∀ x, P x → Q x ∧ heap x = m x) :
    OutputAt Q heap at_ out most := by
  have byte : ∀ x, P x → heap x = m x := fun x mem => (same x mem).2
  have part (off : Nat) (fits : off + 8 ≤ 32) :=
    TxRead.Spans.keep byte (h.spent.record.field off 8 fits)
  have cap : readLE heap (at_ + 24) 8 = _ := part 24 (by decide)
  have len : TxRead.count heap (at_ + 8) = TxRead.count m (at_ + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (part 16 (by decide))
  refine ⟨h.spent.kept same, ?_⟩
  rw [len, cap]
  exact h.full

namespace SpentRows

/-- An empty part. -/
theorem none : SpentRows P m ptr outs most 0 := fun _ _ no => by cases no

/-- The entries stay valid while the table and the outputs do. -/
theorem kept (h : SpentRows P m ptr outs most k) (same : ∀ x, P x → Q x ∧ heap x = m x)
    (cells : ∀ j, j < outs.length → j < k →
      readLE heap (ptr + word (8 * j)) 8 = readLE m (ptr + word (8 * j)) 8) :
    SpentRows Q heap ptr outs most k := fun j lt early => by
  rw [cells j lt early]
  exact (h j lt early).kept same

/-- One more entry. -/
theorem next (h : SpentRows P m ptr outs most k)
    (one : ∀ lt : k < outs.length, OutputAt P m (readLE m (ptr + word (8 * k)) 8) outs[k] most) :
    SpentRows P m ptr outs most (k + 1) := fun j lt early => by
  by_cases last : j = k
  · subst last
    exact one lt
  exact h j lt (by omega)

/-- The full table. -/
theorem table (h : SpentRows P m ptr outs most k) (all : outs.length ≤ k)
    (sub : ∀ x, P x → Q x) (cells : Span Q ptr (8 * outs.length)) :
    SpentTable Q m ptr outs most :=
  have row j (lt : j < outs.length) := (h j lt (by omega)).kept (Q := Q) (heap := m)
    fun x mem => ⟨sub x mem, rfl⟩
  ⟨cells, fun j lt => (row j lt).spent, fun j lt => (row j lt).full⟩

end SpentRows

end BtcLean.Impl.ISA.SigHashes
