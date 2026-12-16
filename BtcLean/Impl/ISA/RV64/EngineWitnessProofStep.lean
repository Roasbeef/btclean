import BtcLean.Impl.ISA.RV64.EngineWitnessProofPlace

/-!
  # Both RV64 CHECKSIG outcomes return to the depth check

  Checked claims:
  * The reached stack contains exactly the empty slice or the measured byte.
  * The saved caller words and selected receiver survive both linked returns.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

variable {result : State} {count : Nat} {verdict : Bool}

/-- Only the true result uses an allocated byte. -/
def placedPtr (verdict : Bool) : Word := if verdict then acceptedPtr else 0

/-- Both handler epilogues and the original constructor result refer
to this same one-item stack at the end of the locking script. -/
def ProofStep (m : Memory) (i : Nat) (sig h : List UInt8) (verdict : Bool)
    (a e f result : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  SigOrigin a e ∧ SigPlaced e f (placedPtr verdict) (parseBit verdict) ∧
  EqualReturns f result ∧
  PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 25 25 1 4 4 result ∧
  SliceAt result.mem (window 2) (placedPtr verdict) (parseBit verdict) (parseBit verdict) ∧
  (verdict = true → result.mem acceptedPtr = 1) ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      (Split.regs i pk) m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem result.mem

/-- A negative verification result reaches the same final nil-slice
state as a parse failure, through its own checked path. -/
theorem ProofStep.negative (step : ProofStep m i sig h false a e f result) :
    SigStep m i sig h a e f result := by
  obtain ⟨origin, put, leave, after, nil, _, rest⟩ := step
  exact ⟨origin, put, leave, after, nil, rest⟩

/-- The same two checked epilogues preserve the published result, its
byte when present, and the earlier selected input's control fields. -/
theorem SigPlaced.step (stored : SigPlaced e f (placedPtr verdict) (parseBit verdict))
    (orig : SigOrigin a e) (byte : verdict = true → e.mem acceptedPtr = 1)
    (call : CheckSigCall m i sig h signature key s a)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) :
    ∃ result, ProofStep m i sig h verdict a e f result := by
  have env := (DigestLayout.setupIn ok).1
  obtain ⟨result, leave⟩ := stored.leave orig call
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
  have after := stored.after orig call leave env (DigestLayout.imageIn ok)
    (lockingContextIn size ok).2
  obtain ⟨_, _, _, _, _, _, _, start, ret, control⟩ := id call
  refine ⟨result, orig, stored, leave, after, ?_, ?_, start, ret, ?_⟩
  · rw [leave.2.2.2.2.1]
    exact (stored.fields orig).2
  · intro yes
    have one := stored.read (x := acceptedPtr) (n := 1)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
    rw [readByte, readByte, byte yes] at one
    rw [leave.2.2.2.2.1]
    simpa using congrArg (BitVec.truncate 8) one
  rw [leave.2.2.2.2.1]
  exact control.trans (stored.higher orig).control

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
