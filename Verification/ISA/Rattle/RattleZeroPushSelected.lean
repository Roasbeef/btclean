import RattleZeroPushExecute
import BtcLean.Impl.ISA.Spend.KeyHashZeroAgreement

/-!
  # The selected P2PKH input after any encoding of an empty signature

  Checked claims:
  * The selected caller supplies the flag word, key and empty signature from its actual pushes.
  * All hash and comparison replies lead to the same Script verdict on this branch.
  * The cycle-21 request retains the original signature and key slice headers.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean (TxIn Tx Coin)
open BtcLean.Script (Token scriptCheck payToPubKeyHashScript)
open BtcLean.Impl.ISA.Spend (ZeroSignaturePush KeyHashPushes)
open BtcLean.Impl.ISA.Spend.FlaggedConstructors
  (Returned ShaReached DigestReached CheckReached zero_construct_of_weight)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {op : UInt8} {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {key : Token} {flags : BtcLean.Script.Flags}

/-- The selected input reaches a matching key, the 68 processor cycles
and the public Execute rejection on one linked execution, for every
choice of hash and comparison scratch. -/
def SelectedZeroPush (flags : BtcLean.Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (op : UInt8) (key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  scriptCheck flags coins i tx = false ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Spend.FlaggedConstructors.Observed mr mx flags tx.body i rv x ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash ⟨op, []⟩ key rv x r g ∧
    ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
      DigestReached mr mx flags tx.body i sig hash ⟨op, []⟩ key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ∀ rl rr xl xr, ∃ rf xf,
        CheckReached mr mx flags tx.body i sig hash ⟨op, []⟩ key rv x z w rl rr xl xr rf xf ∧
        ∃ out, ZeroPushExecution mx flags i sig hash op key xf out (scriptCheck flags coins i tx) ∧
          out.pc = 0x5000 ∧ (out.regs 0 == 0) = scriptCheck flags coins i tx

/-- A zero-length signature and a key with a matching hash reach CHECKSIG
when construction succeeds. Rattle executes the empty-signature branch
through the return to Step. The linked caller rejects as Script does. -/
theorem btcd_zero_push_signature_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (ordinary : ¬(flags.witness = true ∧ tx.inputWitness i ≠ []))
    (matched : BtcLean.Hash160.hash160 key.data = hash) :
    SelectedZeroPush flags coins i tx input coin hash op key := by
  obtain ⟨reject, paths⟩ := zero_construct_of_weight weight member ordered selected spent push pk
    size combo
  rw [ite_eq_right ordinary] at paths
  obtain ⟨mr, mx, rv, x, run, seen, witness⟩ := paths
  have seq : KeyHashPushes input.scriptSig.code.val [⟨op, []⟩, key] :=
    .inr ⟨op, key, rfl, push⟩
  have first := run
  rw [pk] at run
  obtain ⟨r, g, sha⟩ := run.shaForPushes seq size
  refine ⟨reject, mr, mx, rv, x, r, g, first, seen, witness, sha, ?_⟩
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, calls⟩ := sha.digestForPushes run seq r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, calls, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check⟩ := calls.checkSigForPushes run seq size matched rl rr xl xr
  refine ⟨rf, xf, check, ?_⟩
  rw [reject]
  exact zero_push_execute check.xPath check.fields.2.1 run.xPath push run.digestImages.2 size

#assert_axioms btcd_zero_push_signature_of_weight

end BtcLean.Impl.ISA.X86.Rattle
