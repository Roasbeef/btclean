import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Public RV64 results for the two ordinary spends

  Both signatures parse and both checks use the same 172-byte
  signing message. Changing the second scalar changes the public
  result, under the same representation of the crypto objects.

  Checked claims:
  * The signed spend returns one and status zero.
  * The changed signature returns zero and status two.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z entry : State}

open BtcLean.Secp256k1
open Core.SecpParse (Faithful Pair32)
open VerifySequenceFixture (regs)
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {p n o final : State}

open Spend.LegacyHashExample

/-- The universal signing and verification path has a witness
whose return, caller registers and status agree with Script. -/
def PublicExample (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (verdict : Bool) : Prop :=
  Script.scriptCheck .none allCoins 2 f.tx = verdict ∧
    ∃ left right, Pair32 f.signature.data.dropLast left right ∧
      PublicAll encode sig f.tx 2 f.input f.coin f.hash f.signature f.key left right verdict ∧
      ∃ final, AllPairResult encode sig f.tx 2 f.coin f.hash f.signature.data f.key.data
        left right verdict final ∧ final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
        final.regs 10 = (if verdict then 1 else 0) ∧
        (readLE final.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2)

private theorem publicOf {f : Fixture} (rep : Faithful encode sig) (fields : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = verdict) :
    PublicExample encode sig f verdict := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, _, _, last,
    ⟨left, right, pair, first, second, lo, hi⟩, _⟩ := fields
  have run := reachPublicAll_of_weight rep weight member ordered f.selected spent f.seq f.pk
    f.size f.same f.good good last pair first second lo hi
  rw [test] at run
  exact ⟨test, left, right, pair, run, run.witness⟩

/-- The signed method-one spend returns true and status zero. -/
theorem signedAllAccepted (rep : Faithful encode sig) :
    PublicExample encode sig signedAll true :=
  publicOf rep signedAll_fields signedAll_accepts

/-- The parsed signature with one changed byte returns false and status two. -/
theorem invalidAllRejected (rep : Faithful encode sig) :
    PublicExample encode sig invalidAll false :=
  publicOf rep invalidAll_fields invalidAll_rejects

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
