import BtcLean.Impl.ISA.X86.EngineWitnessDispatchDrop
import BtcLean.Impl.ISA.X86.ExecutePositiveReturn

/-!
  # The true byte survives the last x86-64 script transition

  Checked claims:
  * The reached conversion and checked call retain both the slice and its byte.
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

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


open BtcLean.Impl.Btcd.RiscV (readByte)

/-- DropN consumes the supplied conversion response before Step calls
its final condition. The checked one-byte item remains in slot zero. -/
theorem TrueStep.conditionWith {bits : Word}
    (state : TrueStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ t, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
      28 0xad7d6f 46 last t ∧
      PushCondition live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
        acceptedPtr 1 1 0 t ∧ Payload permissions old (window 0) acceptedPtr 1 t.mem := by
  let r := sigRegisters i (Script.payToPubKeyHashScript h) bits
  obtain ⟨_, ret, _⟩ := state.controls.fixed
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have env := DigestLayout.setupIn ok
  have images := DigestLayout.executeCodeIn ok
  have image := DigestLayout.parserIn ok
  have drop := DigestLayout.dropCodeIn ok
  have arrival := state.dropWith (returnedFrame success).engine env images ctx
  have ctx' : ParseInput permissions live m old (r 14) (r 0) (r 1)
      (Script.payToPubKeyHashScript h) := by
    have cap : r 1 = word 25 := congrArg word (keyHashLength size)
    rw [cap]
    exact ctx
  have engine := (returnedFrame success).engine
  have parser := frameAccess image ctx'
  have outside : DisjointRead (window 2) (24 * 1003) (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have space := PushSpace.ofReturned (.of success) env image ctx' outside
  obtain ⟨_, _, run, call⟩ := arrival
  obtain ⟨v, via, dropped, keep⟩ :=
    call.afterLive (r := r) run state.kept engine env parser drop dropLive stackClear
      (conversion last)
  have slot := outside.storeField 0 24 (by decide)
  have away := space.away.storeField 0 24 (by decide)
  obtain ⟨saved, retained⟩ :=
    (state.dataWith clean).dropped state.leave.saved dropLive stackClear clear slot away engine keep
  obtain ⟨_, t, tail, mem, final⟩ :=
    retained.finishExact saved dropped engine env images parser clear stackClear slot away
  have byte : Payload permissions old (window 0) acceptedPtr 1 v.mem := by
    refine ⟨?_, readable (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
    rw [keep _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), readByte, state.one]
    rfl
  exact ⟨t, via.append tail, final, mem.symm ▸ byte.check⟩

/-- With clear flags the final condition receives the same one-byte item. -/
theorem TrueStep.condition (state : TrueStep m i sig h s e f last)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ t, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
      28 0xad7d6f 46 last t ∧
      PushCondition live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
        acceptedPtr 1 1 0 t ∧ Payload permissions old (window 0) acceptedPtr 1 t.mem :=
  by
    exact TrueStep.conditionWith (bits := 0) (s := s) (e := e) (f := f)
      (by rw [sigRegisters_clear]; exact state) (by decide) ok ctx size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
