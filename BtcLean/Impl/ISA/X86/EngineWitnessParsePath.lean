import BtcLean.Impl.ISA.X86.EngineWitnessParseRequest

/-!
  # The two x86-64 ECDSA parser service boundaries

  Checked claims:
  * Each key response is followed by the linked branch. A successful
    key parse reaches the bound signature request. A failed key parse
    goes directly to the error return without a second reply.
  * The signature parser can choose new scratch independently.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}


variable {method : UInt8}

/-- The state before the final parser return depends on whether a
signature request was made. The failed-key branch has no signature reply. -/
def ParseExit (out : State) (method : UInt8) (signature key : Script.Token) (u : State) : Prop :=
  ParseHeld out u method ∧ u.regs 4 = valueFrame + 56 ∧
    if keyParses key.data then
      u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 358 ∧
      (u.regs 0).truncate 8 = if signatureParses signature.data.dropLast then 1 else 0
    else u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 398

/-- The two external calls are separated by the actual key-test path.
The continuation receives the state from the branch actually taken. -/
def Parsed (out result : State) (method : UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  ParseRequest result btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
    (btcdAMD64ParseBaseSigAndPubkeyBase + 331) key.data ∧
  ∀ scratch, ∃ u w,
    ParseAnswer scratch result u (keyParses key.data) ∧
    u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 331 ∧
    CheckedTrace permissions u w ∧ ParseHeld out w method ∧
    if keyParses key.data then
      w.regs 0 = out.regs 7 ∧ w.regs 3 = out.regs 6 + (-1) ∧ w.regs 1 = out.regs 8 ∧
      ParseRequest w btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses
        (btcdAMD64ParseBaseSigAndPubkeyBase + 358) signature.data.dropLast ∧
      ∀ next, ∃ y, ParseAnswer next w y (signatureParses signature.data.dropLast) ∧ post y
    else w.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 398 ∧ w.mem = u.mem ∧ post w

/-- The continuation runs after the final modeled reply or the key failure branch. -/
theorem Parsed.continueWith {before after : State → Prop}
    (path : Parsed out result method signature key before)
    (step : ∀ w, before w → after w) : Parsed out result method signature key after := by
  refine ⟨path.1, fun scratch => ?_⟩
  obtain ⟨u, w, reply, pc, run, held, branch⟩ := path.2 scratch
  refine ⟨u, w, reply, pc, run, held, ?_⟩
  split at branch <;> rename_i h
  · rw [ite_eq_left h]
    obtain ⟨a, b, c, request, call⟩ := branch
    refine ⟨a, b, c, request, fun next => ?_⟩
    obtain ⟨y, ans, last⟩ := call next
    exact ⟨y, ans, step y last⟩
  rw [ite_eq_right h]
  exact ⟨branch.1, branch.2.1, step w branch.2.2⟩

/-- On the signature route the model consumes the exact prefix and
returns its parse bit at the saved signature link. -/
theorem ParseHeld.parseSignature (held : ParseHeld out w method) (ok : keyParses key.data = true)
    (request : ParseRequest w btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses
      (btcdAMD64ParseBaseSigAndPubkeyBase + 358) signature.data.dropLast)
    (limit : signature.data.length ≤ 520) (next : Memory) :
    ∃ y, ParseAnswer next w y (signatureParses signature.data.dropLast) ∧
      ParseExit out method signature key y := by
  obtain ⟨pc, _, top, link, _, _, _, len, _, input⟩ := request
  have bound : signature.data.dropLast.length < 520 := by rw [List.length_dropLast]; omega
  obtain ⟨y, ans⟩ := parseAnswer top (signatureAnswer pc link bound len input next)
  refine ⟨y, ans, held.answer ans, ans.stack, ?_⟩
  rw [ite_eq_left ok]
  exact ⟨ans.pc.trans link, ans.result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
