import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashComplete

/-!
  # Continuing the exact flagged HASH160 execution

  A subsequent reader must use the state reached under each
  choice of scratch at the four hash method calls.

  Checked claims:
  * A continuation can use the original invocation and every hash response.
  * Extension keeps the same caller and the same sequence of choices.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

variable {flags : Script.Flags} {m : Memory} {sig hash signature key : List UInt8}
  {P Q : Word → Word → State → State → State → State → Prop}

/-- Extending the continuation for each reached publication preserves
the original execution and the order of all four service choices. -/
theorem ThroughHash.extend (h : ThroughHash flags m sig hash signature key P)
    (step : ∀ ptr address s t u v back call done ripemd fourth fin result ended,
      AtHash flags m sig hash signature key ptr address s t u v →
      Writer hash signature key ptr address v back call →
      RipemdAt key call done ripemd → RipemdFinished key fourth ripemd fin result →
      Digested flags hash signature key ptr address s call result →
      Published flags hash signature key ptr address s call result ended →
      P ptr address s call result ended → Q ptr address s call result ended) :
    ThroughHash flags m sig hash signature key Q := by
  obtain ⟨ptr, address, s, t, u, v, back, call, path, writer, act⟩ := h
  refine ⟨ptr, address, s, t, u, v, back, call, path, writer, fun first => ?_⟩
  obtain ⟨out, fin, wrote, final, secondStep⟩ := act first
  refine ⟨out, fin, wrote, final, fun second => ?_⟩
  obtain ⟨done, ripemd, sha, entry, liveAt, ready, callAt, init, writing, thirdStep⟩ :=
    secondStep second
  refine ⟨done, ripemd, sha, entry, liveAt, ready, callAt, init, writing, fun third => ?_⟩
  obtain ⟨written, finish, response, last, fourthStep⟩ := thirdStep third
  refine ⟨written, finish, response, last, fun fourth => ?_⟩
  obtain ⟨result, ended, returned, digest, published, prior⟩ := fourthStep fourth
  exact ⟨result, ended, returned, digest, published,
    step _ _ _ _ _ _ _ _ _ _ _ _ _ _ path writer entry returned digest published prior⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
