import BtcLean.Impl.ISA.X86.OpCheckSigOpcode
import BtcLean.Impl.ISA.X86.OpCheckSigWitness
import BtcLean.Impl.ISA.X86.SegwitGiven

/-!
  # btcd's CHECKSIG opcode in a witness script from entry to return on x86-64

  This joins the two pops, the signature check and the push of the answer for
  the script of a version-zero witness program. The stack may hold any items
  below the signature and the key.

  Checked claims:
  * The contracts of the calls and the linked code give all that the opcode
    needs below its frame for the BIP143 signature hash.
  * Every run from the entry returns with the answer of the Script rule for one
    ECDSA signature check, as for a legacy script.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (body)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

variable {p : Permissions} {lib : Library} {H : GoHeap} {main : Word}
  {depth d fee shaFee checkFee askFee wireFee index n cap : Nat} {I : Word → Prop}
  {start : Memory} {q : Args} {cur : Cursor} {flags : Script.Flags}
  {script sig key : List UInt8} {s : State} {ctx : SpendContext}
  {C : Word → Prop}

/-- What the opcode needs below its frame in a witness program. -/
theorem Calls.witness (calls : Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) (tools : SegwitHash.Tools p lib H d wireFee I start)
    (code : ∀ t ∈ witnessTexts, Linked p I start t) (deep : 824 + d ≤ depth) :
    WitnessNeeds p lib H depth wireFee checkFee I start C where
  constructor := code _ (.head _)
  verify := ⟨608 + d, by omega, {
    code := code _ (.tail _ (.head _))
    digest := ⟨d, by omega, tools⟩
    user := image.user
    dispatch := image.code _ (by simp [texts])
    check := ⟨120 + d, by omega, calls.checks {
      user := image.user
      dispatch := image.code _ (by simp [texts])
      check := image.code _ (by simp [texts])
      verify := image.code _ (by simp [texts])
      verifies := calls.verifies }⟩ }⟩

/-- What the opcode takes from the heap at most in a witness program. -/
def segwitCost (H : GoHeap) (fee wireFee checkFee askFee : Nat) : Nat :=
  witnessCost H fee wireFee checkFee askFee + H.charge 1

/-- Every run of opcodeCheckSig in the script of a version-zero witness program
returns what the Script rule for one ECDSA signature check says. The opcode
itself changes the length of the stack, so its inputs must not depend on this
word. -/
theorem opcode_witness (enter : GoEnter p H depth 48 here btcdAMD64OpcodeCheckSig I start s)
    (calls : Calls p lib H d fee shaFee checkFee askFee I start C) (image : Image p I start)
    (tools : SegwitHash.Tools p lib H d wireFee I start)
    (code : ∀ t ∈ witnessTexts, Linked p I start t)
    (deep : 2200 + d ≤ depth) (at_ : s.regs 6 = q.vm)
    (items : Items p H ⟨s.regs 4, depth, 48⟩ I s.mem q.vm main n cap) (more : n + 1 < cap)
    (size : readLE s.mem (q.vm + 296) 8 = word (n + 2))
    (upper : Source p H ⟨s.regs 4, depth, 48⟩ s.mem (main + word (24 * (n + 1))) 24)
    (keyAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * (n + 1))) q.key (word key.length)
      q.keyCap)
    (sigAt : RV64.NewEngine.SliceAt s.mem (main + word (24 * n)) q.sig (word sig.length) q.sigCap)
    (given : ∀ heap, GoEffect p writerAssert H (s.regs 4)
        [(q.vm + 296, 8), (s.regs 4 + 8, 40)] 0 s.mem heap →
      Facts p H ⟨s.regs 4, depth, 48⟩ heap q cur flags script sig key index C ∧
        WitnessInputs p H ⟨s.regs 4, depth, 48⟩ heap q.vm ctx ∧
        body heap (q.vm + 8) = ctx.tx.body)
    (other : ¬WitnessScriptCode.KeyHash (script.drop cur.sep)) (index_eq : index = ctx.index)
    (room : segwitCost H fee wireFee checkFee askFee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Returned p H q.vm main n flags sig
        (checkSigAnswer flags ctx .witnessV0 (script.drop cur.sep) sig key) s t ∧
      GoEffect p writerAssert H (s.regs 4) (written q.vm main n ++ [(s.regs 4 + 8, 40)])
        (segwitCost H fee wireFee checkFee askFee) s.mem t.mem) s := by
  obtain ⟨D, rfl⟩ : ∃ D, depth = 1056 + D := ⟨depth - 1056, by omega⟩
  refine opcode_by enter image calls.makes ⟨by omega, by omega⟩ at_ items more size upper keyAt
    sigAt (fun heap e => (given heap e).1) (fun t entry k frame effect => ?_) room
  have ⟨inputs, engine, tx⟩ := given t.mem effect
  have fits : layout.top ≤ 1056 + 48 := by decide
  have left := effect.grown.room
  unfold segwitCost at room
  exact checkSig_witness entry k (calls.needs image (by omega))
    (calls.witness image tools code (by omega)) enter.canonical
    (inputs.within (k := 1056) (d := D) frame le_rfl fits)
    (engine.within (k := 1056) (d := D) frame le_rfl fits) other tx index_eq (by omega)

end BtcLean.Impl.ISA.X86.OpCheckSig
