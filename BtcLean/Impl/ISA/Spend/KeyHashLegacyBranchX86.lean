import BtcLean.Impl.ISA.X86.EngineWitnessSigningSelect
import BtcLean.Impl.ISA.X86.EngineWitnessSigningImages
import BtcLean.Impl.ISA.Spend.KeyHashLegacyHashX86

/-!
  # The x86-64 legacy hash branch for a selected input

  Checked claims:
  * The last signature byte selects the base mode. Only a missing
    output under SINGLE leads to the allocation path at +75.
  * All other inputs reach +107 with the same returned script.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Continue from the exact hash entry under the two independent
allocation scratch choices, retaining both original input slices. -/
theorem XHashThrough.advance {verdict : Bool} {P Q : UInt8 → X86.State → Prop}
    (path : XHashThrough tx i input hash signature key verdict P)
    (more : ∀ {j t method u}, signature.data.getLast? = some method →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j t u → P method u → Q method u) :
    XHashThrough tx i input hash signature key verdict Q := by
  apply XLegacyThrough.advance path
  rintro _ _ _ _ _ _ ⟨l, k, start, request, saved, code, earlier⟩
  refine ⟨l, k, start, request, saved, code, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, t, removal, method, u, last, call, rest⟩ :=
    later privateStack
  exact ⟨b, s, answer, run, mem, view, t, removal, method, u, last, call, more last call rest⟩

/-- The real method test and output comparison choose the offset.
Both branches retain the caller's script words and linked helpers. -/
def XLegacyBranch (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  XHashThrough tx i input hash signature key verdict fun method u =>
    ∃ v, SigningCut u v
      (if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then 75 else 107) ∧
      SigningImages v.mem

/-- The original byte and actual output count select the linked
missing-output path exactly for SINGLE without a paired output. -/
theorem xLegacyBranch (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyBranch tx i input hash signature key (scriptCheck .none coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have base := verifierInstalled (body := tx.body) valid fit unlock size input
  have extra := signingInstalled (body := tx.body) valid fit unlock size input
  apply XHashThrough.advance (xLegacyHash bounds ordered selected spent unlock locking
    size same passed)
  intro _ _ _ _ _ entry _
  obtain ⟨v, cut⟩ := entry.select bounds valid
  exact ⟨v, cut, (signingCode base.1 extra).after (entry.kept.trans cut.kept)⟩

/-- The selected transaction's weight bound supplies the layout limits
for the same checked mode and output-count selection. -/
theorem xLegacyBranch_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyBranch tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyBranch (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
