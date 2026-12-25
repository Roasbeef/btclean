import BtcLean.Impl.ISA.X86.EngineWitnessKeyHashPushed

/-!
  # Entering x86-64 btcd EQUALVERIFY

  Checked claims:
  * The depth check accepts the four items and Step is called again
    at byte 23 with both operand slices and their comparison intact.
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

/-- The two remaining operations are the comparison and signature check. -/
theorem afterPushParses : Parses [136, 172] :=
  (parses_cons _ _).mpr ⟨⟨136, []⟩, [172], rfl,
    (parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, parses_nil⟩⟩

/-- The loop advances from the 20-byte push to EQUALVERIFY with all
four headers and the corresponding bytes preserved. -/
theorem HashOriginWith.equalReadyFramed {arg : Word} {heap : Memory}
    (origin : HashOriginWith m i arg sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 2 25 3 2 2 v)
    (push : PushedHash m sig h signature key v out)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (size : h.length = 20) :
    ∃ z, CheckedTrace permissions out z ∧
      PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
        0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 z ∧
      HashOperands z.mem sig h signature key ∧
      PushFrame (child old) (window 0) (window 2) v.mem z.mem := by
  obtain ⟨_, _, _, _, ret, _⟩ := origin
  have clear := (objectsClear ret apart).1
  have away := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := id ret
  have engine := (returnedFrame success).engine
  have access := StepAccess.ofParseInput env images image ctx engine stackClear clear
  have space : PushSpace permissions (child old) (window 0) (window 2)
      0x9000 (Script.payToPubKeyHashScript h).length 3 1003 :=
    {PushSpace.ofReturned (.of success) env image ctx away with room := by decide}
  obtain ⟨⟨_, path, _, after⟩, _, _, _, _, items⟩ := push
  obtain ⟨_, _, _, _, thread, fs, _⟩ := ready.entry
  rw [← thread] at access
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨_, z, trace, mem, _, fresh, same⟩ := after.done.nextStepFramed path access space
    engine stackClear images after.saved after.err after.kept ready.context (by decide)
    bound afterPushParses (by decide)
  have width : 2 + (Script.Token.mk 20 h).byteSize = 23 := by
    simp [Script.Token.byteSize, Script.Token.lengthFieldSize, size]
  rw [width, thread, fs] at fresh
  have kept := items.1.keep src after.kept fresh.kept (fun off n fits => same off n (by omega))
    (by rw [mem]; exact PushFrame.again _ _ _ _ _)
  refine ⟨z, trace, fresh, kept.operands
    (after.item.keep (capacity := word 25) ctx after.kept fresh.kept same) size, ?_⟩
  apply (after.done.frame path (by decide)).trans
  rw [mem]
  exact PushFrame.again _ _ _ _ _

/-- The clear-flags caller keeps both operands through the next Step. -/
theorem HashOrigin.equalReadyFramed {heap : Memory} (origin : HashOrigin m i sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 2 25 3 2 2 v)
    (push : PushedHash m sig h signature key v out)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (size : h.length = 20) :
    ∃ z, CheckedTrace permissions out z ∧
      PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
        0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 z ∧
      HashOperands z.mem sig h signature key ∧
      PushFrame (child old) (window 0) (window 2) v.mem z.mem :=
  HashOriginWith.equalReadyFramed origin.clear ready push env images image src ctx size

/-- The original caller obtains the same Step and stack after advancing. -/
theorem HashOrigin.equalReady {heap : Memory} (origin : HashOrigin m i sig h heap)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
      0x9000 1 (Script.payToPubKeyHashScript h) 2 25 3 2 2 v)
    (push : PushedHash m sig h signature key v out)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (size : h.length = 20) :
    ∃ z, CheckedTrace permissions out z ∧
      PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
        0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 z ∧
      HashOperands z.mem sig h signature key := by
  obtain ⟨z, trace, step, items, _⟩ :=
    origin.equalReadyFramed ready push env images image src ctx size
  exact ⟨z, trace, step, items⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
