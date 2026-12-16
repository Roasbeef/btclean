import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer

/-!
  # RV64 zeroing preserves the DER return frame

  The repeated compact call reads from the same temporary array
  as the first. Its eight stores end immediately before the guard.

  Checked claims:
  * Every saved word is unchanged and the next source is exactly 64 zeros.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

/-- Only the 64-byte temporary can change during the clearing stores. -/
theorem clearFrame (m : Memory) : Framed m (derZero m) derInput 64 := by
  simp only [derZero,
    show derFrame + 64 = derInput + 56 from rfl,
    show derFrame + 56 = derInput + 48 from rfl,
    show derFrame + 48 = derInput + 40 from rfl,
    show derFrame + 40 = derInput + 32 from rfl,
    show derFrame + 32 = derInput + 24 from rfl,
    show derFrame + 24 = derInput + 16 from rfl,
    show derFrame + 16 = derInput + 8 from rfl,
    show derFrame + 8 = derInput + 0 from rfl]
  iterate 8
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The temporary is inside the parser's own writable stack. -/
theorem clearWrites (m : Memory) : DerWrites m (derZero m) := by
  intro p n gap _
  exact clearFrame _ _ _ (gap.storeField 824 64 (by decide))

/-- The saved guard and all nine saved registers remain intact after
the parser clears the entire temporary. -/
theorem clearSaved (saved : DerSaved r m) : DerSaved r (derZero m) := by
  have keep : ∀ p n, DisjointRead derInput 64 p n →
      readLE (derZero m) p n = readLE m p n := clearFrame m
  simpa (disch := exact away (by decide)) only [DerSaved, keep] using saved

/-- The concatenation of two cleared compact fields is the full
64-byte source installed by the eight clearing stores. -/
theorem clearSource (m : Memory) :
    Core.ScriptRange (derZero m) derInput (derInput + 64) (compactField [] ++ compactField []) := by
  rw [Core.SecpParse.empty_fields]
  exact ⟨rfl, by decide, derZero_bytes _⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
