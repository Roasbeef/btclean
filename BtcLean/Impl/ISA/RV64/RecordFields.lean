import BtcLean.Impl.ISA.RV64.RecordStarting

/-!
  # The registers of a new RV64 base verifier

  ParseBaseSigVerifier returns the fields of the verifier in fourteen
  registers: the engine, the signature with and without its hash type, the
  key, the hash type and the script code.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Spend (Parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm : Word} {flags : Script.Flags} {q : Args} {cur : Cursor}
  {sig key script : List UInt8} {method : UInt8} {m heap out : Memory}
  {spent more k d n off width : Nat} {s t : State} {answer : Parsed} {tag value : Word}

/-- The fields of a verifier in fourteen registers. -/
structure Fields (vm : Word) (q : Args) (cur : Cursor) (keyLen sigLen size : Nat)
    (method : UInt8) (r : Nat → Word) : Prop where
  /-- The engine. -/
  engine : r 10 = vm
  /-- The whole signature. -/
  sigAt : r 11 = q.sig ∧ r 12 = word sigLen ∧ r 13 = word q.sigCap
  /-- The signature without its hash type. -/
  derAt : r 14 = q.sig ∧ r 15 = word (sigLen - 1) ∧ r 16 = word q.sigCap
  /-- The public key. -/
  keyAt : r 17 = q.key ∧ r 8 = word keyLen ∧ r 9 = word q.keyCap
  /-- The script code. -/
  codeAt : r 18 = cur.src ∧ r 19 = word (size - cur.sep) ∧ r 20 = word (cur.cap - cur.sep)
  /-- The hash type. -/
  method : r 21 = method.toBitVec.zeroExtend 64

end BtcLean.Impl.ISA.RV64.SigParse
