import BtcLean.Impl.ISA.Spend.TxEntries

/-!
  # A complete transaction for both legacy btcd callers

  The selected input may occur anywhere in the original list. The two
  architectures supply different pinned code after the two scripts.
  Under either layout the same header and both nested tables refer to
  the stripped transaction, including the selected scriptSig.

  Checked claims:
  * The loaded transaction and each nested script agree with the body.
  * The same holds in any memory retaining the three transaction regions.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Loader

variable {m : Memory} {body : TxBody} {i : Nat} {input : TxIn}
  {sig pk : List UInt8} {tail : List Segment}
  (l : Loader m body i input sig pk tail)

include l

private theorem fromStorage {j : Nat} {a v : Word} (idx : (parts body i input)[j]? =
    some (.field a v)) (whereAt : a.toNat = 0x2000 ∨
    (0x2020 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x2040)) : readLE m a 8 = v := by
  have same (n : Nat) (hn : n ≤ 8) : readLE m a n = readLE (fallback body i input) a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have pos : (a + word n).toNat = a.toNat + n := by
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      have area : Region (a + word n).toNat := by rw [pos]; exact .inl ⟨by omega, by omega⟩
      have hole : Gap i (a + word n).toNat := by rw [pos]; unfold Gap; omega
      rw [readLE, readLE, ih (by omega), l.kept _ area, memory,
        gap l.valid (l.bounds.inputs.trans (by decide)) l.sigSmall l.pkSmall l.images hole]
  exact (same 8 le_rfl).trans (Segment.readField (before (ordered l.bounds i input)).1 idx)

/-- All three input table header words are the ones supplied by the constructor. -/
theorem inputHeader : TxRecord.ScriptAt m 0x2008 0x1000000 body.inputs.val.length := by
  have read {j : Nat} {a v : Word} (idx :
      (SplitFixture.parts i body.inputs.val.length sig pk tail)[j]? = some (.field a v))
      (lo : 0x2000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x2020) :
      readLE m a 8 = v :=
    (l.kept.read (fun _ _ => .inl ⟨by omega, by omega⟩)).trans
      (Segment.readFieldWith l.front idx)
  exact ⟨read (j := 0) rfl (by decide) (by decide),
    read (j := 1) rfl (by decide) (by decide), read (j := 2) rfl (by decide) (by decide)⟩

/-- The transaction at 0x2000 has the intended header, nested records and scripts. -/
theorem complete : BodyAt m 0x2000 i body :=
  ⟨l.valid, l.bounds, l.fromStorage (j := 0) rfl (by decide), l.inputHeader,
   ⟨l.fromStorage (j := 1) rfl (by decide), l.fromStorage (j := 2) rfl (by decide),
    l.fromStorage (j := 3) rfl (by decide)⟩,
   l.fromStorage (j := 4) rfl (by decide), l.inputAt, l.outputAt⟩

end Loader

/-- Retaining the constructor's transaction regions recovers the original stripped body,
including all scripts, outpoints, sequences and amounts. -/
theorem bodyAt {body : TxBody} {input : TxIn} {sig pk : List UInt8} {i : Nat}
    {tail : List Segment} {m : Memory} (bounds : TxLimits body)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (code : Segment.ordered 0xf000 (tail ++ [.field 0x1000000 0x4000]) = true)
    (kept : Kept (memory body i input sig pk tail) m) : BodyAt m 0x2000 i body :=
  Loader.complete ⟨bounds, selected, script, sigSmall, pkSmall, code, kept⟩

end BtcLean.Impl.ISA.Spend.TxFixture
