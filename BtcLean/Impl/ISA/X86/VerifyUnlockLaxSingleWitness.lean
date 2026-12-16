import BtcLean.Impl.ISA.X86.VerifyUnlockLaxSingle

/-!
  # Actual x86-64 returns for lax DER on missing-output SINGLE

  A single choice of service replies connects the original caller,
  hash result, signature verifier and final checker cleanup. The
  resulting trace retains the actual compact branch and final status.

  Checked claims:
  * The measured return restores caller state and reports the
    Script verdict for the missing output.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool} {method : UInt8}

open Eval.LegacyHash

/-- The public return follows from one admitted sequence of
service replies on the selected input and its exact result byte. -/
structure LaxSingleResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (left right : List UInt8) (verdict : Bool) (out : State) : Prop where
  /-- The three continuations meet at the same hash and verifier returns. -/
  path : letI := Core.Legacy.caller tx i coin
         ∃ array ptr address v u t d y k z,
           LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y ∧
           LaxTrace encode sig signature key left right y k z verdict ∧
           PairReturn hash signature key ptr address array v u out
             (some (ResultCopy hash signature key ptr address array method v u t z)) verdict
  /-- The public result and status belong to the original verifier caller. -/
  result : out.pc = 0x5000 ∧ out.regs 0 = answer verdict ∧
    (readLE out.mem (registers 9) 4).truncate 32 = (if verdict then 0 else 2)

/-- The original thread base and all caller registers covered by
the calling convention survive the same measured return. -/
theorem LaxSingleResult.restored {out : State}
    (h : LaxSingleResult encode sig tx i coin hash signature key method left right ok out) :
    out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, returned⟩ := h.path
  obtain ⟨_, _, _, _, _, _, _, _, decided⟩ := returned
  exact ⟨decided.2.1, decided.2.2.1⟩

/-- A single sequence of legal replies reaches the public caller,
restores its registers and reports the independent verdict. -/
theorem PublicLaxSingle.witness
    (h : PublicLaxSingle encode sig tx i input coin hash sign pub method left right ok) :
    ∃ out, LaxSingleResult encode sig tx i coin hash sign.data pub.data method
      left right ok out ∧
      out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨array, ptr, address, _, v, u, t, d, y, k, route, _, _, ⟨z, trace⟩, suffix⟩ :=
    ComparedThrough.witness h
  obtain ⟨out, called⟩ := suffix z trace.result
  exact ⟨out, ⟨⟨array, ptr, address, v, u, t, d, y, k, z, route, trace, called⟩, called.result⟩,
    called.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
