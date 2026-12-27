import BtcLean.Impl.ISA.RV64.EngineImplemented
import BtcLean.Impl.ISA.RV64.ModelFar
import BtcLean.Impl.ISA.RV64.ModelHashes
import BtcLean.Impl.ISA.RV64.ModelLateVerdict

/-!
  # Every spend, with the linked hash functions of btcd on RV64

  The example memory also holds the code of SHA-1, SHA-256, RIPEMD-160 and Hash160. The run
  passes through this code, and no contract for a hash function is left. The remaining
  library is the Go runtime with its allocator, and the functions that parse, tweak and
  check keys and signatures.

  Checked claims:
  * `hashing_code`: for every spend in range there is a memory with the linked code in which
    NewEngine and Execute accept exactly if the full Script check does. It holds for a caller
    that passes the cached hashes and for one that passes nil.
  * `distant_code`: the same for an input script with more than 10,000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (fetchBase runtime)
open BtcLean.Impl.ISA.SigHashes (NullPoint)
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize

variable {flags : Script.Flags} {tx : Tx} {coins : List Coin} {coin : Coin} {link : Word}

/-- No answer of the runtime during NewEngine damages the code. -/
theorem answers_contained (more : List Word) : Wide.Contained shared (answers respond more) :=
  fun _ _ _ reply x no => respond_keeps reply x ⟨Nat.lt_of_not_le fun high => no (.inl high),
    fun mine => no (.inr mine)⟩

/-- For every spend in range there is a memory in which NewEngine and Execute accept exactly if
the full Script check does. The hash functions are the linked ones. The caller passes the cached
hashes if `cached` holds, and nil otherwise. In the same way `keeps` says whether it passes a
signature cache. Only a caller that passes no hashes has the premises `late` about the other
inputs and about the outpoint of the signed input. -/
theorem hashing_code (cached : Bool) {i : Nat} {input : TxIn} (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (sig : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (fits : Spend.WitnessFits (tx.inputWitness i))
    (late : cached = false → (tx.body.inputs.val.map TxIn.prevout).Nodup ∧
      (coins.map (·.output.scriptPubKey.code.val)).flatten.length ≤ 2 ^ 29 ∧
        (Taproots flags coin.output.scriptPubKey.code.val → tx.inputWitness i ≠ [] →
          ¬NullPoint input.prevout))
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link)
    (keeps : Bool := false) :
    let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
    Implements permissions (runtime permissions arena) respond [fetchBase]
      (calling cached (spending tx i input coin coins keeps) flags ctx.amount.toBitVec link)
      (spending tx i input coin coins keeps).start root (scriptCheck flags coins i tx) :=
  (hashing_spend cached limits selected spent ordered sig pk fits late paired even
    keeps).implements (hash_program (Scene.Fits.based ⟨limits, selected, sig, pk, fits⟩))
    shared_looser (fun _ => .rfl) usable trivial (answers_contained _)

/-- With the linked hash functions, btcd refuses an input script with more than 10,000 bytes, and
so does the full Script check. -/
theorem distant_code {c : Scene} {amount cache purse object : Word} {methods : List Word}
    (bounds : Spend.TxLimits c.body) (selected : c.body.inputs.val[c.index]? = some c.input)
    (short : c.pk.length ≤ 10000) (witness : Spend.WitnessFits c.items)
    (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length) (spent : coins[c.index]? = some coin)
    (pk : c.pk = coin.output.scriptPubKey.code.val) (long : 10000 < c.sig.length) :
    Implements permissions (runtime permissions arena) respond methods
      (handing cache c flags amount link purse object) c.distant root
      (scriptCheck flags coins c.index tx) :=
  (distant_refuses bounds selected short witness even body ordered spent pk long).late.implements
    (hash_program (distant_based (quiet_fits bounds selected short witness)
      (bounds.script selected))) shared_looser (fun _ => .rfl) usable trivial (answers_contained _)

end BtcLean.Impl.ISA.RV64.Model
