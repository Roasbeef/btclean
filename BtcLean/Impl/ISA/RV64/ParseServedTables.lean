import BtcLean.Impl.ISA.ProtectedInput
import BtcLean.Impl.ISA.RV64.ParseComplete
import BtcLean.Impl.ISA.RV64.ScriptHashReplace

/-!
  # The record `Tables`

  The opcode tables among the inputs.

  Checked claims:
  * The tables stay when the inputs do.
  * More inputs.
  * The parser can work below Step's frame.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {data cap g link : Word} {bytes : List UInt8}

/-- The opcode tables among the inputs. -/
structure Tables (p : Permissions) (I : Word → Prop) (data : Word) (bytes : List UInt8)
    (m : Memory) : Prop where
  /-- The pointer to the table. -/
  slot : Span I btcdRV64Slot 8
  /-- The records. -/
  records : Span I btcdRV64OpcodesBase (256 * 32)
  /-- The flags of the success opcodes. -/
  hits : Span I btcdRV64SuccessBase 256
  /-- The tables hold the opcodes. -/
  live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- Each script byte selects a readable record. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

/-- The tables stay when the inputs do. -/
theorem Tables.after (t : Tables p I data bytes m) (same : ∀ x, I x → heap x = m x) :
    Tables p I data bytes heap := by
  have input : Tokenizer.ProtectedInput I btcdRV64OpcodesBase btcdRV64OpcodesBase btcdRV64Slot
      btcdRV64OpcodesBase btcdRV64SuccessBase 0 :=
    ⟨front t.records (by decide), front t.records (by decide), t.slot, t.records, t.hits⟩
  exact { t with live := input.tables same t.live }

/-- More inputs. -/
theorem Tables.mono (t : Tables p I data bytes m) (wide : ∀ x, I x → J x) :
    Tables p J data bytes m :=
  { t with
    slot := t.slot.mono wide
    records := t.records.mono wide
    hits := t.hits.mono wide }

/-- The parser can work below Step's frame. -/
theorem parseAccess (f : GoFrame p H a g I m m) (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top)
    (parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (next : Linked p I m (btcdRV64NextBase, btcdRV64Next))
    (tables : Tables p I data bytes m) (barrier : Span I btcdRV64Barrier 4)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (script : Span I data bytes.length) :
    Parse.Readable p (a.sp - word 224) g data bytes := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have spill : Next.frame (a.sp - word 224) = a.sp - word 328 := by
    rw [Next.frame, word, word]
    bv_omega
  have big {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 224) 248 b k :=
    belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have tiny {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 328) 8 b k :=
    belowFrame f.held (span.mono f.off) (by omega) (by omega)
  have aligned := f.aligned
  have write := f.held.low (k := 224) (n := 248) f.held.write (by omega) (by omega)
  have read := f.held.low (k := 224) (n := 248) f.held.read (by omega) (by omega)
  have link : (Next.frame (a.sp - word 224)).toNat % 8 = 0 := by
    rw [spill, base 328 (by omega)]
    omega
  refine ⟨⟨parser.1, big parser.2.1, read, write, by rw [base 224 (by omega)]; omega, next.1, ?_,
      ⟨link, ?_⟩, ⟨link, ?_⟩⟩, ⟨f.guard.1, f.guard.2.1⟩, big f.guard.2.2, ?_,
    ⟨big script, big tables.slot, big tables.records, big tables.hits⟩, ?_,
    (big next.2.1).storeField 112 88 (by decide), flag, big barrier, ?_, tables.lookup⟩ <;>
    rw [spill]
  · exact tiny next.2.1
  · exact f.held.low (k := 328) (n := 8) f.held.write deep (by omega)
  · exact f.held.low (k := 328) (n := 8) f.held.read deep (by omega)
  · exact tiny f.guard.2.2
  · exact ⟨tiny script, tiny tables.slot, tiny tables.records, tiny tables.hits⟩
  · exact tiny barrier

end BtcLean.Impl.ISA.RV64.ScriptHash
