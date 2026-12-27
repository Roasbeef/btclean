import BtcLean.Impl.ISA.SchnorrRule
import BtcLean.Impl.ISA.TaprootVerifier
import BtcLean.Script.Spend.Checker

/-!
  # The parse step of a Taproot signature in btcd

  btcd first parses the public key, then it splits the hash type off the
  signature and parses the rest. Script splits the signature by the same rule
  and has only the verdict of the verification for the other two checks.

  Checked claims:
  * If the parse step fails, then no signature hash makes the signature valid.
  * With the result of the parse step, the verdict of the verifier is the
    verdict of Script on the whole signature.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Script

/-- The hash type and the signature after all checks of the parse step. -/
def parsed (key sig : List UInt8) : Option (UInt8 × List UInt8) :=
  (SpendContext.schnorrHashType sig).filter fun x =>
    Schnorr.keyParses key && Schnorr.sigParses x.2

variable {key sig : List UInt8} {ctx : SpendContext} {annex : Option (List UInt8)}

/-- A signature of 64 bytes has the default hash type. -/
theorem parsed_short (size : sig.length = 64) :
    parsed key sig = if Schnorr.keyParses key && Schnorr.sigParses sig then some (0, sig)
      else none := by
  simp [parsed, SpendContext.schnorrHashType, size, Option.filter]

/-- A signature of 65 bytes ends with its hash type, which is not zero. -/
theorem parsed_long (size : sig.length = 65) :
    parsed key sig = if sig[64] ≠ 0 ∧ Schnorr.keyParses key ∧ Schnorr.sigParses (sig.take 64) then
      some (sig[64], sig.take 64) else none := by
  have last : sig.getLast? = some sig[64] := by
    rw [List.getLast?_eq_getElem?, show sig.length - 1 = 64 by omega]
    exact List.getElem?_eq_getElem _
  have front : sig.dropLast = sig.take 64 := by rw [List.dropLast_eq_take, size]
  by_cases zero : sig[64] = 0
  · simp [parsed, SpendContext.schnorrHashType, size, last, zero]
  simp [parsed, SpendContext.schnorrHashType, size, last, zero, front, Option.filter]

/-- Every other length is refused. -/
theorem parsed_other (short : sig.length ≠ 64) (long : sig.length ≠ 65) :
    parsed key sig = none := by
  simp [parsed, SpendContext.schnorrHashType, short, long]

/-- A key that does not parse is refused. -/
theorem parsed_key (bad : Schnorr.keyParses key = false) : parsed key sig = none := by
  simp [parsed, bad]

/-- A key that parses has 32 bytes. -/
theorem parsed_full {x : UInt8 × List UInt8} (h : parsed key sig = some x) : key.length = 32 := by
  by_contra! other
  rw [parsed_key (by simp [Schnorr.keyParses, other])] at h
  cases h

/-- The signature without its hash type is the prefix of 64 bytes. -/
theorem parsed_body {kind : UInt8} {body : List UInt8} (h : parsed key sig = some (kind, body)) :
    body = sig.take 64 ∧ 64 ≤ sig.length := by
  by_cases short : sig.length = 64
  · rw [parsed_short short] at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨(List.take_of_length_le short.le).symm, short.ge⟩
    cases h
  by_cases long : sig.length = 65
  · rw [parsed_long long] at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, by omega⟩
    cases h
  rw [parsed_other short long] at h
  cases h

/-- The verdict of btcd for a whole signature. -/
def accepts (ctx : SpendContext) (annex : Option (List UInt8)) (key sig : List UInt8)
    (ext : Option Sighash.ScriptPathExtension := none) : Bool :=
  match parsed key sig with
  | some (kind, body) => verdict ctx.spentOutputs ctx.tx ctx.index kind annex key body ext
  | none => false

/-- btcd and Script accept the same signatures. -/
theorem accepts_iff {ext : Option Sighash.ScriptPathExtension} :
    accepts ctx annex key sig ext = true ↔
      ctx.checkSchnorrSignature annex ext sig key = .ok () := by
  rw [SpendContext.checkSchnorrSignature_eq_ok_iff]
  unfold accepts parsed
  cases split : SpendContext.schnorrHashType sig with
  | none => simp
  | some x =>
    obtain ⟨kind, body⟩ := x
    simp only [Option.some.injEq, Prod.mk.injEq, exists_and_left, Option.filter]
    by_cases good : Schnorr.keyParses key && Schnorr.sigParses body
    · simp only [good, ite_true, verdict]
      cases hash : Sighash.taproot ctx.spentOutputs ctx.tx ctx.index kind annex ext with
      | none => simp [hash]
      | some hash' => simp [hash]
    simp only [good, ite_false, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, ⟨rfl, rfl⟩, hash, -, ok⟩
    exact good (by simp [Schnorr.parses ok])

end BtcLean.Impl.ISA.Taproot
