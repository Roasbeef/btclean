import BtcLean.Impl.ISA.RV64.KeyPathStore
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # The witness items that are left without the annex on RV64

  verifyWitnessProgram looks at the last item of a Taproot witness. If there
  are two or more items and the last one starts with the annex tag, then the
  function does not count it.

  Checked claims:
  * The same items are left in each memory with the same inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {I : Word → Prop} {m : Memory} {vm wit data len cap : Word} {n k : Nat}

/-- The inputs and the fields of the engine below the Taproot data. -/
def Wide (I : Word → Prop) (vm x : Word) : Prop := I x ∨ Inner vm 424 x

/-- The item with its header at `row` is an annex. -/
structure Annexed (p : Permissions) (I : Word → Prop) (m : Memory) (vm row data len cap : Word) :
    Prop where
  /-- Its header. -/
  header : readLE m row 8 = data ∧ readLE m (row + 8) 8 = len ∧ readLE m (row + 16) 8 = cap
  /-- It is not empty. -/
  some_ : len ≠ 0
  /-- Its first byte is an input. -/
  first : Span (fun x => p.readable x ∧ Wide I vm x) data 1
  /-- This byte is the annex tag. -/
  tag : readLE m data 1 = 0x50

/-- The item with its header at `row` does not have the annex tag. -/
def BareAt (p : Permissions) (I : Word → Prop) (m : Memory) (vm row : Word) : Prop :=
  readLE m (row + 8) 8 = 0 ∨ Span (fun x => p.readable x ∧ Wide I vm x) (readLE m row 8) 1 ∧
    readLE m (readLE m row 8) 1 ≠ 0x50

/-- Of `n` items `k` are left without the annex. -/
def Kept (p : Permissions) (I : Word → Prop) (m : Memory) (vm wit : Word) (n k : Nat)
    (data len cap : Word) : Prop :=
  n = 1 ∧ k = 1 ∨ 2 ≤ n ∧ (k = n ∧ BareAt p I m vm (lastRow wit n) ∨
    k = n - 1 ∧ Annexed p I m vm (lastRow wit n) data len cap)

/-- The last header is a part of the table. -/
theorem lastRow_span {P : Word → Prop} (rows : Span P wit (24 * n)) (some_ : 0 < n) :
    Span P (lastRow wit n) 24 := rows.field (24 * (n - 1)) 24 (by omega)

/-- The last header is aligned. -/
theorem lastRow_aligned (aligned : wit.toNat % 8 = 0) : (lastRow wit n).toNat % 8 = 0 := by
  rw [lastRow, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The same items are left in a memory with the same inputs. -/
theorem Kept.move {m' : Memory} (h : Kept p I m vm wit n k data len cap)
    (rows : Span (Wide I vm) wit (24 * n))
    (same : ∀ {b : Word} {k : Nat}, Span (Wide I vm) b k → readLE m' b k = readLE m b k) :
    Kept p I m' vm wit n k data len cap := by
  refine h.imp_right fun ⟨two, h⟩ => ⟨two, ?_⟩
  have row := lastRow_span rows (by omega)
  have r0 := same (row.field 0 8 (by decide))
  rw [show lastRow wit n + BitVec.ofNat 64 0 = lastRow wit n from BitVec.add_zero _] at r0
  have r1 := same (row.field 8 8 (by decide))
  have r2 := same (row.field 16 8 (by decide))
  refine h.imp (fun ⟨eq, bare⟩ => ⟨eq, bare.imp r1.trans fun ⟨span, tag⟩ => ?_⟩)
    fun ⟨eq, a⟩ => ⟨eq, ⟨r0.trans a.header.1, r1.trans a.header.2.1, r2.trans a.header.2.2⟩,
      a.some_, a.first, (same (a.first.mono fun _ h => h.2)).trans a.tag⟩
  rw [r0, same (span.mono fun _ h => h.2)]
  exact ⟨span, tag⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
