import BtcLean.Impl.ISA.RV64.P2SHCheck
import BtcLean.Impl.ISA.RV64.P2SHSize
import BtcLean.Impl.ISA.RV64.P2SHReturn
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Core RV64 IsPayToScriptHash against the Script predicate

  The proof starts with a represented prevector, its original bytes,
  the linked helper and the caller frame. Only 23-byte candidates need
  the three Script byte comparisons.

  Checked claims:
  * The linked result is one exactly for the independent P2SH template.
  * All other scripts return zero. Both storage modes and every script
    length fitting a signed 32-bit offset are covered.
  * The return restores the ABI and preserves every read outside the
    32-byte frame.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.P2SH

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

private theorem byteEq
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (i : Nat) (hi : i < bytes.length) (expected : UInt8) :
    decide (readLE m (data + word i) 1 = word expected.toNat) =
      (bytes[i]? == some expected) := by
  rw [readByte, contents i hi, List.getElem?_eq_getElem hi, Bool.eq_iff_iff,
    decide_eq_true_eq, beq_iff_eq, Option.some.injEq, ← UInt8.toNat_inj,
    ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide), word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := expected.toNat_lt; omega)]
  rfl

/-- The byte comparisons on a candidate are exactly the independent
P2SH predicate on its original bytes. -/
theorem matches_of_bytes
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (len : bytes.length = 23) :
    matchesBytes m data = BtcLean.Script.isPayToScriptHash bytes := by
  have first := byteEq contents 0 (by omega) 169
  rw [show data + word 0 = data from BitVec.add_zero _] at first
  rw [BtcLean.Script.isPayToScriptHash, len, show (23 == 23) = true by decide, Bool.true_and]
  exact congrArg₂ (· && ·) (congrArg₂ (· && ·) first (byteEq contents 1 (by omega) 20))
    (byteEq contents 22 (by omega) 135)

/-- A represented 23-byte range passes the linked comparisons
exactly when it satisfies the P2SH predicate. -/
theorem matches_spec (view : ScriptRange m data stop bytes) (len : bytes.length = 23) :
    matchesBytes m data = BtcLean.Script.isPayToScriptHash bytes :=
  matches_of_bytes view.contents len

/-- On either representation of a Script byte range, the linked
IsPayToScriptHash returns the independent predicate's Boolean and
restores the saved registers while preserving memory outside its frame. -/
theorem returns_matches (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (safe : DisjointRead sp 32 base coreRV64IsPayToScriptHash.size)
    (read : Span p.readable sp 32) (write : Span p.writable sp 32)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 32) (link : r 1 &&& ~~~1 = r 1)
    (cell : DataAccess p.readable (base + 0x6b1602#64) 8)
    (ptr : readLE m (base + 0x6b1602#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 32 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4) (access : DataAccess p.readable (r 10) 8)
    (layout : Storage m (r 10) data bytes.length) (view : ScriptRange m data stop bytes)
    (obj : DisjointRead sp 32 (r 10) 32) (script : DisjointRead sp 32 data bytes.length)
    (span : Span p.readable data bytes.length)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size) :
    Returns p ⟨base, r, m⟩ (Result r m sp (BtcLean.Script.isPayToScriptHash bytes)) := by
  obtain ⟨⟨pc, rs, out⟩, path, addr, live, arg, saved⟩ :=
    enter mapped safe write aligned stack cell ptr valid length ex
  dsimp only at addr live arg saved
  subst pc
  apply Returns.prepend path
  have now := saved.1.mapped safe mapped
  by_cases len : bytes.length = 23
  case neg =>
    apply finish now ex read aligned stack link valid apart live saved
    exact .inl ⟨mismatch layout view.bound len, by simp [BtcLean.Script.isPayToScriptHash, len]⟩
  have repr := view.after (out := out) (fun _ hi => saved.1.byte script hi)
  rw [len] at layout span
  obtain ⟨⟨dest, next, mem⟩, check, same, held, answer⟩ :=
    inspect now ex live (candidate (base := base) layout saved.1 obj access arg) span
  dsimp only at same held answer
  subst mem
  rw [matches_spec repr len] at answer
  apply Returns.prepend check
  exact finish now ex read aligned stack link valid apart held saved answer

end BtcLean.Impl.ISA.RV64.Verify.P2SH
