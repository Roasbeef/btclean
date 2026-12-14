import BtcLean.Impl.ISA.X86.EngineWitnessInstalledReady
import BtcLean.Impl.ISA.X86.EngineWitnessEqualDecision

/-!
  # Checking equality over the installed x86-64 caller image

  Checked claims:
  * The charged dispatch retains the same constructor through the handler call.
  * The two measured operands determine the tested bit and the next branch
    for each earlier choice of primitive scratch memory.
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

/-- A charged operation's handler receives the fixed transaction and
script fields of the constructor at the preceding Step. -/
theorem FromConstructor.handler {bp ra g data index cap pos d count ordinal byte bytes dest link}
    (held : FromConstructor m i sig h t.mem)
    (path : ReadOpcode permissions t (child old) (window 0) data bytes pos cap ⟨byte, []⟩
      (bytes.drop (pos + 1)) ordinal (word count) u)
    (jump : AtCounted live m old 0 (window 0) (window 2) bp ra g data index bytes
      pos cap d count ordinal byte t u w)
    (call : HandlerEntry live m old 0 (window 0) (window 2) g d byte dest link t w v) :
    FromConstructor m i sig h v.mem := by
  apply held.after
  intro a n read
  rw [call.memory]
  exact ((read.dup.2.1.storeField 128 8 (by decide)).read_store _ _).trans
    (read.counted path jump)

/-- The tested Boolean comes from the same call that retained the
transaction. Its postcondition may mention the original hash dispatch. -/
def EqualThroughIn (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (post : State → State → Prop) : Prop :=
  EqualReadyIn m i sig h signature key fun ret z =>
    ∃ s t v u, EqualCall m sig h signature key z s ∧
      FromConstructor m i sig h s.mem ∧ TestedEqual m sig h signature key s t v u ∧ post ret u

/-- Strengthening a postcondition uses the very same handler and tested bit. -/
theorem EqualThroughIn.continueWith {post next : State → State → Prop}
    (path : EqualThroughIn m i sig h signature key post)
    (step : ∀ ret z s t v u, HashOrigin m i sig h ret.mem →
      EqualCall m sig h signature key z s → FromConstructor m i sig h s.mem →
      TestedEqual m sig h signature key s t v u → post ret u → next ret u) :
    EqualThroughIn m i sig h signature key next := by
  apply HashThroughIn.continueWith path
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, via, ready, items,
    pushed, trace, again, operands, code, s, result, last, u, call, fixed, test, done⟩
  exact ⟨origin, t, v, out, z, back, kept, via, ready, items, pushed, trace, again,
    operands, code, s, result, last, u, call, fixed, test,
    step _ _ _ _ _ _ origin call fixed test done⟩

/-- The measured hash and locking commitment lead to the corresponding
EQUALVERIFY branch when the selected scripts and runtime images are installed. -/
theorem installedEqual
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualThroughIn m i sig h signature key fun _ => EqualBranch h key := by
  obtain ⟨src, ctx⟩ := installedInputs unlock size ok
  apply HashThroughIn.continueWith (installedReady valid fit unlock size ok)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, text, fixed⟩
  obtain ⟨s, call⟩ := origin.enterEqual again operands (DigestLayout.setupIn ok)
    (DigestLayout.executeCodeIn ok) (DigestLayout.parserIn ok) src ctx
    (DigestLayout.dispatchCodeIn ok) (equalCodeIn ok)
    (ok.readField (i := 6) rfl) pushed.2.2.2.1 size
  obtain ⟨_, _, read, _, jump, _, handler⟩ := call.1
  obtain ⟨second, both⟩ := call.both (DigestLayout.codeIn ok 39 rfl (by decide +kernel))
  obtain ⟨result, test⟩ := both.compare call.2.2.2.2.2.2.2.1
  have compared : ComparisonAt sig h signature key s result :=
    ⟨test, test.main call.2.2.2.2.2.1, test.readback call src ctx size⟩
  obtain ⟨last, placed⟩ := compared.placeIn ok call src
  obtain ⟨u, tested⟩ := placed.testIn ok src
  exact ⟨origin, t, v, out, z, back, kept, path, ready, items, pushed, trace, again,
    operands, text, s, result, last, u, call, fixed.handler read jump handler, tested,
    tested.branch (equalCodeIn ok) (verifyFieldsIn ok)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
