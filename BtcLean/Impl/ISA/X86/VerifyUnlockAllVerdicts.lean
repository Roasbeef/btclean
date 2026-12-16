import BtcLean.Impl.ISA.X86.VerifyUnlockAllWitness
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # Ordinary P2PKH acceptance and rejection at the public caller

  Both examples select the third input of the same signing message.
  Changing one scalar unit keeps both parser results but changes the
  ECDSA result, the Boolean in RAX and the error word.

  Checked claims:
  * The signed example returns one and status zero.
  * The changed signature returns zero and status two after both parsers succeed.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Eval.LegacyHash

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool}

open Spend.LegacyHashExample

/-- The parsed key and parsed signature reach a public return for
each scratch family, with a result agreeing with the fixture's Script check. -/
def PublicAllExample (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (f : Fixture) (expected : Bool) : Prop :=
  ∃ left right, Pair32 f.signature.data.dropLast left right ∧
    Spend.keyParses f.key.data = true ∧ Spend.signatureParses f.signature.data.dropLast = true ∧
    PublicAll encode sig f.tx 2 f.input f.coin f.hash f.signature f.key left right expected ∧
    Script.scriptCheck .none allCoins 2 f.tx = expected ∧
    ∀ choices, ∃ out, AllPairResult encode sig f.tx 2 f.input f.coin f.hash
      f.signature.data f.key.data left right choices expected out ∧
      out.pc = 0x5000 ∧ out.regs 0 = (if expected then 1 else 0) ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if expected then 0 else 2)

/-- The public result for every scratch choice follows from the weighted
fixture, its parsed fields and the independent Script verdict. -/
theorem publicAllExample (rep : Faithful encode sig) {f : Fixture}
    (fields : AllFields f) (expected : Script.scriptCheck .none allCoins 2 f.tx = ok) :
    PublicAllExample encode sig f ok := by
  obtain ⟨⟨block, weight, member⟩, order, coin, good, parsed, _, last,
    ⟨a, b, pair, first, second, lo, hi⟩, _⟩ := fields
  have reached := reachPublicAll_of_weight rep weight member order f.selected coin f.seq f.pk
    f.size f.same f.good good last pair first second lo hi
  rw [expected] at reached
  refine ⟨a, b, pair, good, parsed, reached, expected, ?_⟩
  intro choices
  obtain ⟨out, result, pc, ax, status⟩ := reached.witness choices
  exact ⟨out, result, pc, by rw [ax]; cases ok <;> rfl, status⟩

/-- After both parsers succeed, the signed input reaches the outer
return with RAX one and a zero status word. -/
theorem signedAllAccepted (rep : Faithful encode sig) :
    PublicAllExample encode sig signedAll true :=
  publicAllExample rep signedAll_fields signedAll_accepts

/-- A one-unit change in the second scalar passes both parsers and
reaches the outer return with RAX zero and status two. -/
theorem invalidAllRejected (rep : Faithful encode sig) :
    PublicAllExample encode sig invalidAll false :=
  publicAllExample rep invalidAll_fields invalidAll_rejects

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
