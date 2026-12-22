import BtcLean.Impl.ISA.X86.EngineWitnessDispatchCondition

/-!
  # Acceptance after a checked x86-64 signature

  Checked claims:
  * The final condition pops the actual byte and accepts at zero depth.
  * The public RET restores the caller with both error words zero.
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

/-- The actual one-byte pop returns true at depth zero and does
not change the backing byte. -/
theorem TrueStep.observeWith {bits : Word}
    (state : TrueStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ t, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
      28 0xad7d6f 46 last t ∧ Observed live m old 0 (window 0) 0x7318 0x5000 0x6000 1 t ∧
      t.mem acceptedPtr = 1 := by
  let r := sigRegisters i (Script.payToPubKeyHashScript h) bits
  obtain ⟨_, ret, _⟩ := state.controls.fixed
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have env := DigestLayout.setupIn ok
  have checks := terminalImages ok
  have ctx' : ParseInput permissions live m old (r 14) (r 0) (r 1)
      (Script.payToPubKeyHashScript h) := by
    have cap : r 1 = word 25 := congrArg word (keyHashLength size)
    rw [cap]
    exact ctx
  have parser := frameAccess (DigestLayout.parserIn ok) ctx'
  obtain ⟨v, via, cond, byte⟩ := state.conditionWith clean ok ctx size
  obtain ⟨_, w, path, removed⟩ := cond.removeLength (by decide) success env checks parser
    clear (separate (by decide) (by decide) (by decide)) stackClear
  have positive : Execute.Removed live m v.mem old 0 (window 0) 0x7318 0x5000 0x6000
      acceptedPtr 1 1 w := removed
  obtain ⟨_, t, run, _, final, kept, observed⟩ :=
    positive.numberAt (r := r) byte (by decide) (by decide) env checks parser
  refine ⟨t, via.append (path.trans (run.tail final)), observed, ?_⟩
  rw [readByte] at kept
  simpa using congrArg (BitVec.truncate 8) kept

/-- The clear-flag condition pops the actual true byte. -/
theorem TrueStep.observe (state : TrueStep m i sig h s e f last)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ t, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
      28 0xad7d6f 46 last t ∧ Observed live m old 0 (window 0) 0x7318 0x5000 0x6000 1 t ∧
      t.mem acceptedPtr = 1 :=
  by
    exact TrueStep.observeWith (bits := 0) (s := s) (e := e) (f := f)
      (by rw [sigRegisters_clear]; exact state) (by decide) ok ctx size

/-- A successful public return restores both caller pointers, carries
a nil error, leaves depth zero and preserves the actual byte. -/
def VerifierAccepted (m : Memory) (last t : State) : Prop :=
  ∃ before, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76)
    28 0xad7d6f 46 last before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before t ∧
    Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true t ∧ t.mem acceptedPtr = 1

/-- The reached CHECKSIG true item yields a checked nil Execute
return through the actual condition, loop and wrapper. -/
theorem TrueStep.acceptWith {bits : Word}
    (state : TrueStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ t, VerifierAccepted m last t := by
  obtain ⟨t, via, observed, one⟩ :=
    state.observeWith clean ok (installedInputs unlock size ok).2 size
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨before, out, path, decoded, step, same, final⟩ :=
    ObservedAt.finishExact (d := 0) observed (DigestLayout.executeCodeIn ok)
      (terminalImages ok) read (by decide)
  exact ⟨out, before, via.append path, decoded, step, final, by rw [same, one]⟩

/-- With clear flags the public return accepts the same true byte. -/
theorem TrueStep.accept (state : TrueStep m i sig h s e f last)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ t, VerifierAccepted m last t :=
  by
    exact TrueStep.acceptWith (bits := 0) (s := s) (e := e) (f := f)
      (by rw [sigRegisters_clear]; exact state) (by decide) ok unlock size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
