import BtcLean.Impl.ISA.Core.LegacyLoader
import BtcLean.Impl.ISA.Core.LegacyEncoded

/-!
  # The Core caller arguments in one loaded memory

  Both targets pass three object pointers in registers. The loader
  supplies the checker's first word and two method addresses. The
  fallback supplies the checker arguments and transaction.

  Checked claims:
  * Installation preserves the fallback and both external scripts.
  * Reading the three objects recovers the scripts, selected input
    number, spent amount, absent cache and full legacy transaction.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Loader

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Tokenizer (Keeps word)

/-- The argument registers name two external scripts and a checker
whose data follow its target-specific virtual table pointer. -/
structure Entry (m fallback : Memory) (sig pk : List UInt8)
    (unlock lock p slot target other : Word) (code : Array (BitVec 8)) : Prop where
  /-- Both reserved intervals retain their fallback bytes. -/
  keep : Keeps region fallback m
  /-- The unlocking object points into the scriptSig page. -/
  sigStorage : Storage m unlock SplitScript.src sig.length
  /-- The external scriptSig bytes belong to the selected input. -/
  sigBytes : ScriptRange m SplitScript.src (SplitScript.src + word sig.length) sig
  /-- The locking object points at the sequence fixture's script buffer. -/
  pkStorage : Storage m lock 0x10000 pk.length
  /-- The external scriptPubKey bytes belong to the spent output. -/
  pkBytes : ScriptRange m 0x10000 (0x10000 + word pk.length) pk
  /-- The checker has the common caller address. -/
  argument : p = checker
  /-- Its first word is the loader's virtual table address point. -/
  table : readLE m p 8 = slot
  /-- The first method slot names the linked ECDSA checker. -/
  method : readLE m slot 8 = target
  /-- The second call uses the slot 48 bytes after the address point. -/
  verify : readLE m (slot + 48) 8 = other
  /-- The target method's complete text is present. -/
  mapped : Text.Mapped target code m

variable {segments : List Segment} {m fallback : Memory} {sig pk : List UInt8}
  {unlock lock p slot target other : Word} {code : Array (BitVec 8)}

/-- The script objects, checker and first method are installed together
whenever the sequence loader has its three listed fields and method image. -/
theorem entry (ok : Segment.ordered 0 segments = true)
    (available : segments.all clear = true)
    (short : sig.length ≤ 3840) (small : pk.length ≤ 10000)
    (ptr : segments[1]? = some (.field 0x3000 0x10000))
    (len : segments[3]? = some (.field 0x301c (word (pk.length + 29))))
    {d : Nat} (data : segments[d]? = some (.image 0x10000 (pk.map UInt8.toBitVec).toArray))
    (table : segments[5]? = some (.field checker slot))
    {j k l : Nat} (method : segments[j]? = some (.field slot target))
    (verify : segments[k]? = some (.field (slot + 48) other))
    (text : segments[l]? = some (.image target code))
    (slots : 0x3000 ≤ slot.toNat ∧ slot.toNat + 56 ≤ 2 ^ 64)
    (body : 0x3000 ≤ target.toNat ∧ target.toNat + code.size ≤ 2 ^ 64) :
    Entry (memory fallback segments sig) fallback sig pk 0x2000 0x3000 checker
      slot target other code := by
  obtain ⟨obj, bytes⟩ := SplitScript.scriptsInPage (Segment.loadWith fallback segments) short
  have offset : (slot + 48).toNat = slot.toNat + 48 := by
    rw [BitVec.toNat_add, show (48 : Word).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨keeps available, obj, bytes,
    .inr ⟨readSize ok len (by omega) (SplitScript.apart (by decide)),
      readField ok ptr (SplitScript.apart (by decide))⟩, locking ok small data, rfl,
    readField ok table (SplitScript.apart (by decide)),
    readField ok method (SplitScript.apart (by omega)),
    readField ok verify (SplitScript.apart (by omega)),
    mapped ok text (SplitScript.apart (by omega))⟩

variable {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}

/-- The checker's data, full transaction and both script objects read
from these entry registers agree with the original selected spend. -/
def Reads (m : Memory) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (unlock lock p : Word) : Prop :=
  CheckerFields m p transaction i coin.output.value.toBitVec ∧ BodyAt m tx.body ∧
    Readback.body m (readLE m (p + 8) 8) = tx.body ∧ (readLE m (p + 20) 4).toNat = i ∧
    Readback.script m unlock = input.scriptSig ∧ Readback.script m lock = coin.output.scriptPubKey

/-- Reading the two script registers and the checker of a selected
bounded input recovers all its legacy arguments from the loaded bytes. -/
theorem Entry.reads
    (h : Entry m (image tx.body i coin) input.scriptSig.code.val
      coin.output.scriptPubKey.code.val unlock lock p slot target other code)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input) :
    Reads m tx i input coin unlock lock p := by
  obtain ⟨args, view⟩ := fields limits selected h.keep
  obtain ⟨body, index⟩ := Readback.readChecker (tx := tx) args view limits
    (List.getElem?_eq_some_iff.mp selected).choose
  rw [h.argument]
  exact ⟨args, view, body, index, Readback.readScript h.sigStorage h.sigBytes,
    Readback.readScript h.pkStorage h.pkBytes⟩

end BtcLean.Impl.ISA.Core.Legacy.Loader
