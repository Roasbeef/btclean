import SailVerifyKeyHashParserSingle

/-!
  # Keeping the original result allocation on SINGLE

  Checked claims:
  * Every prior handler reply leaves room for the
    one-byte Boolean on the exceptional signing route,
    including a subsequent parser failure.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- The actual earlier array and its live allocations retain
space for the Boolean, together with the measured hash call. -/
theorem preparedSingle (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (run : CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      token.data key.data (SingleReturned tx i coin hash token.data key.data method ok)) :
    CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      token.data key.data fun ptr address array s =>
        ∃ t w x, SingleAt tx i coin hash token.data key.data method ok ptr address array s t w x ∧
          array = headers 4 ∧ Core.Heap.Fresh (retained ptr address array token.data key.data)
            permissions.readable permissions.writable 0 0 (Core.SequencePool.payload 2) 1 := by
  let supplied := caller tx i coin
  have sa := (seq.bounds token (by simp)).2
  have kb := (seq.bounds key (by simp)).2
  unfold CheckSigThrough at run ⊢
  apply OperandsThrough.extend run
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, site, t, w, a, b, entry, x, byte, checker, grant, copy,
      call, route, post, start, expected⟩
  exact ⟨d, e, s, test, pass, path, site, t, w, x,
    ⟨a, b, entry, byte, checker, grant, copy, call, route, post, start, expected⟩,
    (origin.reuse sa kb).1, origin.booleanSpace sa kb⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.preparedSingle

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
