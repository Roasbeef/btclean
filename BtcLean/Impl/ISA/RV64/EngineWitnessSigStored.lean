import BtcLean.Impl.ISA.RV64.EngineWitnessSigLeave

/-!
  # RV64 false-result checkpoint on the selected parser chain

  Checked claims:
  * Both nil-result paths resume Step through the checked dispatcher.
  * A parse failure reaches Step with the complete locking script
    consumed and a single empty item.
  * The constructor, saved execution context and script bytes all
    refer to the same starting memory.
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

variable {p e f result : State} {count : Nat}

/-- The false push returns to Step through the two handlers and preserves
the caller's receiver, engine state and item until the depth check. -/
def SigStep (m : Memory) (i : Nat) (sig h : List UInt8) (a e f result : State)
    (init : Nat → Word := Split.regs i (Script.payToPubKeyHashScript h))
    (bits : Word := 0) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  SigOrigin a e bits ∧ SigStored e f ∧ EqualReturns f result ∧
  PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 25 25 1 4 4 result ∧
  SliceAt result.mem (window 2) 0 0 0 ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      init m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem result.mem

/-- Once CHECKSIG has published the nil slice and returned through
its dispatcher, the checked outer epilogues restore Step at depth one. -/
theorem SigOrigin.stepStoredWith {init : Nat → Word} {bits : Word} {f : State}
    (orig : SigOrigin a e bits)
    (stored : SigStored e f)
    (call : CheckSigCallFrom m init sig h signature key s a)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) :
    ∃ result, SigStep m i sig h a e f result init bits := by
  have env := (DigestLayout.setupIn ok).1
  obtain ⟨result, leave⟩ := SigPlaced.leaveWith (addr := 0) (width := 0) stored orig call
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
  have after := SigPlaced.afterWith (addr := 0) (width := 0) stored orig call leave
    env (DigestLayout.imageIn ok)
    (lockingContextIn size ok).2
  obtain ⟨_, _, _, _, _, _, _, start, ret, control⟩ := id call
  refine ⟨result, orig, stored, leave, after, ?_, start, ret, ?_⟩
  · rw [leave.2.2.2.2.1]
    exact (SigPlaced.fieldsWith (addr := 0) (width := 0) stored orig).2
  rw [leave.2.2.2.2.1]
  exact control.trans (SigPlaced.higherWith (addr := 0) (width := 0) stored orig).control

/-- The selected execution reaches the depth check with one false item
after fetching CHECKSIG at the last locking-script byte. -/
theorem Skipped.stepWith {init : Nat → Word} {bits : Word} (skip : Skipped signature p e)
    (orig : SigOrigin a e bits)
    (mask : (bits &&& 512) = 0)
    (call : CheckSigCallFrom m init sig h signature key s a) (code : CheckSigCode a.mem)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) :
    ∃ f result, SigStep m i sig h a e f result init bits := by
  have env := (DigestLayout.setupIn ok).1
  obtain ⟨f, stored⟩ := skip.storeWith orig mask code (env.after call.2.1.2.2.kept)
  exact ⟨f, orig.stepStoredWith stored call ok size⟩

/-- The original clear-flag entry reaches the same one-item depth test. -/
theorem Skipped.step (skip : Skipped signature p e) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) (code : CheckSigCode a.mem)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) :
    ∃ f result, SigStep m i sig h a e f result :=
  skip.stepWith orig (by decide) call code ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
