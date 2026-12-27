import BtcLean.Impl.ISA.X86.OpCheckSigChecked
import BtcLean.Impl.ISA.X86.OpCheckSigWitnessNeeds

/-!
  # The answer of btcd's CHECKSIG opcode in a witness script on x86-64

  This joins opcodeCheckSig with all its callees, from the end of the two pops
  to the point where the opcode knows its answer, for the script of a
  version-zero witness program. The signature, the key, the script and the
  position after the last executed OP_CODESEPARATOR are arbitrary, and so are
  the transaction, the input and all addresses.

  Checked claims:
  * The opcode answers what the Script rule for one ECDSA signature check
    says: true, false or the DER error. The script code must not have the form
    of a P2WPKH program, which btcd replaces with the P2PKH script.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.X86.SigParse (Args parseCost)
open BtcLean.Impl.ISA.X86.SigVerify (sigVerify_witness)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth fee hashFee checkFee askFee wireFee index : Nat} {I : Word → Prop} {start : Memory}
  {q : Args} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {C : Word → Prop}

/-- What one call takes from the heap at most. -/
def witnessCost (H : GoHeap) (fee wireFee checkFee askFee : Nat) : Nat :=
  parseCost H fee + (SegwitVerify.charge H wireFee checkFee + (H.charge 24 + askFee))

/-- Every run from the end of the pops reaches the answer of the Script rule
for one ECDSA signature check in a version-zero witness program. The memory
holds the spending transaction and its cached hashes. The signature cache of
the engine is one that `C` allows, for the same `C` as in the needs. -/
theorem checkSig_witness (entry : Entry sp g q sig s)
    (h : Kept p H layout sp g depth I start s.mem (popped q link key) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start C)
    (more : WitnessNeeds p lib H depth wireFee checkFee I start C)
    (canonical : link.toNat < 2 ^ 47)
    (given : Facts p H ⟨sp, depth, layout.top⟩ s.mem q cur flags script sig key index C)
    (engine : WitnessInputs p H ⟨sp, depth, layout.top⟩ s.mem q.vm ctx)
    (other : ¬WitnessScriptCode.KeyHash (script.drop cur.sep))
    (tx : Spend.TxRead.body s.mem (q.vm + 8) = ctx.tx.body) (at_ : index = ctx.index)
    (room : witnessCost H fee wireFee checkFee askFee ≤ H.room s.mem) :
    Served p lib (Answered p H sp g depth I start s.mem q link flags sig
      (checkSigAnswer flags ctx .witnessV0 (script.drop cur.sep) sig key)
      (witnessCost H fee wireFee checkFee askFee)) s := by
  obtain ⟨d, deep, verifier⟩ := more.verify
  refine checkSig_by (w := true) (version := .witnessV0) entry h needs more.constructor canonical
    given ⟨engine.program.1, fun _ => rfl, fun _ => engine.program.2⟩ (fun _ => engine) ?_ room
  intro t mid taken filled keyed before k mem_ run tag fields room
  refine checked_by before k mem_ needs run given filled keyed tag fields deep
    fun u enter site k1 less u0 source tag lent => ?_
  have lent' := (engine.after given.tx k1).within (k := 8) (d := 208 + d) (top := 16) k1.frame deep
    (show 16 ≤ 8 + layout.top by decide)
  have area : (StackArea.mk sp depth layout.top).callee 8 (208 + d) 16 =
      ⟨u.regs 4, 208 + d, 16⟩ :=
    congrArg (fun b => (⟨b, 208 + d, 16⟩ : StackArea)) site.1.stack.symm
  rw [area] at lent'
  subst at_
  refine (sigVerify_witness enter needs.dispatch verifier le_rfl u0 source tag lent lent'
    ((given.tx.body fun _ => k1.byte).trans tx) other (room.trans less)).mono
    fun v ⟨back, bit, effect⟩ => ⟨back, ?_, effect⟩
  exact bit.trans (SegwitVerify.verdict_checkEcdsa
    (List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos filled)))

end BtcLean.Impl.ISA.X86.OpCheckSig
