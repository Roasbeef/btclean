import BtcLean.Impl.ISA.RV64.EngineWitnessParseRequest
import BtcLean.Impl.ISA.RV64.EngineWitnessParseAnswer
import BtcLean.Impl.ISA.RV64.ExecuteParseBranch

/-!
  # Signature parsing after the key result on RV64

  Checked claims:
  * The original flag word survives both modeled replies and their caller branches.
  * The key failure block needs no signature service.
  * On the other branch the service consumes the original signature
    prefix and resumes the caller at the signature result test.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- From the initial value parser call, only its frame, argument
slots and the private stack below them can change. -/
def ParseFrame (t w : State) : Prop :=
  Framed t.mem w.mem 0x7000 (parseScratch + 144)

/-- The two encoding checks and the parser's own spills stay within
the combined frame. -/
theorem KeyParserEntry.frameWith {bits : Word}
    (path : EncodingPath t u out method bits)
    (call : EncodingCall permissions encodingSP method t u) :
    ParseFrame t out := by
  intro x n gap
  have one : DisjointRead encodingSP 144 x n := gap.storeField parseScratch 144 (by decide)
  have two : DisjointRead policySP 72 x n := gap.storeField (parseScratch - 48) 72 (by decide)
  exact (path.frame.1 _ _ two).trans (call.frame _ _ one)

/-- The clear-flags caller uses the same combined frame. -/
theorem KeyParserEntry.frame
    (entry : KeyParserEntry m body i sig h signature key a s t u out method) :
    ParseFrame t out :=
  KeyParserEntry.frameWith entry.path entry.encoding.call

/-- A primitive response changes only bytes inside the combined frame. -/
theorem ParseFrame.after {scratch : Memory} {ok : Bool}
    (frame : ParseFrame t u) (ans : ParseAnswer scratch u v ok) :
    ParseFrame t v := by
  intro x n gap
  have lower : DisjointRead 0x7000 (parseScratch + 16) x n :=
    fun j hj => Nat.le_trans (by decide) (gap j hj)
  exact (ans.frame _ _ lower).trans (frame _ _ gap)

/-- The continuation starts at the key failure block or the signature
reply, according to the independent key parser. -/
def ParseExitWith (bits : Word) (t : State) (method : UInt8) (signature key : Script.Token)
    (u : State) : Prop :=
  EncodingState t u method bits ∧ ParseFrame t u ∧
    if keyParses key.data then
      u.pc = btcdRV64ParseBaseSigAndPubkeyBase + 270 ∧
      u.regs 10 = parseBit (signatureParses signature.data.dropLast)
    else u.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320

/-- A zero receiver is the original parser continuation. -/
def ParseExit (t : State) (method : UInt8) (signature key : Script.Token) (u : State) : Prop :=
  ParseExitWith 0 t method signature key u

/-- The caller tests the key answer before requesting the signature
answer. The two external calls have independent scratch choices. -/
def ParsedWith (bits : Word) (t out : State) (method : UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  ParseRequest out btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
    (btcdRV64ParseBaseSigAndPubkeyBase + 252) key.data ∧
  ∀ scratch, ∃ u w,
    ParseAnswer scratch out u (keyParses key.data) ∧
    u.pc = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧
    CheckedTrace permissions u w ∧ EncodingState t w method bits ∧
    if keyParses key.data then
      w.regs 10 = t.regs 13 ∧ w.regs 11 = t.regs 14 + -1 ∧ w.regs 12 = t.regs 15 ∧
      ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
        (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast ∧
      ∀ next, ∃ y, ParseAnswer next w y (signatureParses signature.data.dropLast) ∧ post y
    else w.pc = btcdRV64ParseBaseSigAndPubkeyBase + 320 ∧ w.mem = u.mem ∧ post w

/-- The original zero-word parse path keeps the same two scratch choices. -/
def Parsed (t out : State) (method : UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  ParsedWith 0 t out method signature key post

/-- The continuation runs on the same state selected by the parser. -/
theorem ParsedWith.continueWith {bits : Word} {before after : State → Prop}
    (path :
    ParsedWith bits t out method signature key before)
    (step : ∀ w, before w → after w) : ParsedWith bits t out method signature key after := by
  refine ⟨path.1, fun scratch => ?_⟩
  obtain ⟨v, w, reply, pc, run, held, branch⟩ := path.2 scratch
  refine ⟨v, w, reply, pc, run, held, ?_⟩
  split at branch <;> rename_i h
  · rw [ite_eq_left h]
    obtain ⟨x, n, cap, request, call⟩ := branch
    refine ⟨x, n, cap, request, fun next => ?_⟩
    obtain ⟨y, ans, last⟩ := call next
    exact ⟨y, ans, step y last⟩
  rw [ite_eq_right h]
  exact ⟨branch.1, branch.2.1, step w branch.2.2⟩

/-- The original zero-word continuation follows the same actual branch. -/
theorem Parsed.continueWith {before after : State → Prop}
    (path : Parsed t out method signature key before)
    (step : ∀ w, before w → after w) : Parsed t out method signature key after :=
  ParsedWith.continueWith path step

/-- After a successful key parse, the second service returns the
signature decision at the saved link. -/
theorem EncodingState.parseSignatureWith {bits : Word}
    (held : EncodingState t w method bits)
    (frame : ParseFrame t w) (ok : keyParses key.data = true)
    (request : ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
      (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast)
    (limit : signature.data.length ≤ 520) (next : Memory) :
    ∃ y, ParseAnswer next w y (signatureParses signature.data.dropLast) ∧
      ParseExitWith bits t method signature key y := by
  have bound : signature.data.dropLast.length < 520 := by rw [List.length_dropLast]; omega
  have reply := signatureAnswer request.pc request.ret request.stack bound request.length
    request.input next
  obtain ⟨y, ans⟩ := parseAnswer request.stack reply
  refine ⟨y, ans, held.answerWith ans, frame.after ans, ?_⟩
  rw [ite_eq_left ok]
  exact ⟨ans.pc.trans request.ret, ans.result⟩

/-- The original zero-word path also returns the same signature parse answer. -/
theorem EncodingState.parseSignature (held : EncodingState t w method)
    (frame : ParseFrame t w) (ok : keyParses key.data = true)
    (request : ParseRequest w btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses
      (btcdRV64ParseBaseSigAndPubkeyBase + 270) signature.data.dropLast)
    (limit : signature.data.length ≤ 520) (next : Memory) :
    ∃ y, ParseAnswer next w y (signatureParses signature.data.dropLast) ∧
      ParseExit t method signature key y :=
  held.parseSignatureWith frame ok request limit next

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
