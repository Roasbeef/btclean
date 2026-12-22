import RattleEmptyExecute
import BtcLean.Impl.ISA.Spend.KeyHashEmptyAgreement

/-!
  # Rattle's empty signature run for the selected P2PKH input

  Checked claims:
  * The selected caller supplies the flag word, key and null signature from its actual pushes.
  * All hash and comparison replies lead to the same Script verdict on this branch.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean (TxIn Tx Coin)
open BtcLean.Script (Token scriptCheck payToPubKeyHashScript)
open BtcLean.Impl.ISA.Spend (EmptySignaturePush InitialPushSequence)
open BtcLean.Impl.ISA.Spend.FlaggedConstructors
  (Returned ShaReached DigestReached CheckReached empty_construct_of_weight)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {key : Token} {flags : BtcLean.Script.Flags}

/-- The selected input reaches a matching key, the 68 processor cycles
and the public Execute rejection on one linked execution, for every
choice of hash and comparison scratch. -/
def SelectedEmpty (flags : BtcLean.Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  scriptCheck flags coins i tx = false ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Spend.FlaggedConstructors.Observed mr mx flags tx.body i rv x ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash ⟨0, []⟩ key rv x r g ∧
    ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
      DigestReached mr mx flags tx.body i sig hash ⟨0, []⟩ key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ∀ rl rr xl xr, ∃ rf xf,
        CheckReached mr mx flags tx.body i sig hash ⟨0, []⟩ key rv x z w rl rr xl xr rf xf ∧
        ∃ out, EmptyExecution mx flags i sig hash key xf out (scriptCheck flags coins i tx) ∧
          out.pc = 0x5000 ∧ (out.regs 0 == 0) = scriptCheck flags coins i tx

/-- A selected OP_0 and key with a matching hash reaches CHECKSIG
when construction succeeds. Rattle executes the empty-signature branch
through the return to Step. The linked caller rejects as Script does. -/
theorem btcd_empty_signature_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (ordinary : ¬(flags.witness = true ∧ tx.inputWitness i ≠ []))
    (matched : BtcLean.Hash160.hash160 key.data = hash) :
    SelectedEmpty flags coins i tx input coin hash key := by
  obtain ⟨reject, paths⟩ := empty_construct_of_weight weight member ordered selected spent push pk
    size combo
  rw [ite_eq_right ordinary] at paths
  obtain ⟨mr, mx, rv, x, run, seen, witness⟩ := paths
  have seq : InitialPushSequence input.scriptSig.code.val [⟨0, []⟩, key] :=
    .inr ⟨key, rfl, push⟩
  have first := run
  rw [pk] at run
  obtain ⟨r, g, sha⟩ := run.shaInitial seq size
  refine ⟨reject, mr, mx, rv, x, r, g, first, seen, witness, sha, ?_⟩
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, calls⟩ := sha.digestInitial run seq r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, calls, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check⟩ := calls.checkSigInitial run seq size matched rl rr xl xr
  refine ⟨rf, xf, check, ?_⟩
  rw [reject]
  exact empty_execute check.xPath check.fields.2.1 run.xPath seq run.digestImages.2 size

#assert_axioms btcd_empty_signature_of_weight

end BtcLean.Impl.ISA.X86.Rattle
