import BtcLean.Impl.ISA.RV64.EngineWitnessShaLive

/-!
  # RV64 SHA-256 entry on the selected key

  Checked claims:
  * The original btcd caller reaches the mapped SHA-256 function.
  * Its incoming slice reads the entire second scriptSig payload.
  * The 32-byte stack return area is writable. No SHA-256 result
    or runtime response is assumed.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {t u : State}


/-- The same checked caller reaches SHA-256 with readable input bytes
and writable stack space for its 32-byte output. -/
def ShaAt (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (u : State) : Prop :=
  (∃ t, HashAt m i sig h signature key t ∧ ShaCall sig signature key t u) ∧
  HashLive m u.mem sig signature key ∧
  Loaded live old u.mem btcdRV64Sha256Base btcdRV64Sha256
    (TextAccess permissions btcdRV64Sha256Base btcdRV64Sha256.size) ∧
  0 < key.data.length ∧ key.data.length ≤ 520 ∧
  u.regs 11 = word key.data.length ∧
  Span permissions.readable (u.regs 10) key.data.length ∧
  Span permissions.writable (u.regs 2 + 8) 32 ∧
  ∀ j (hj : j < key.data.length), u.mem (u.regs 10 + word j) = key.data[j].toBitVec

/-- The checked call to SHA-256 writes only in the Hash160 frame.
Both the call and the frame relate to this exact helper entry. -/
theorem HashAt.shaFramed (run : HashAt m i sig h signature key t)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (jump : Loaded live old m btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline
      (TextAccess permissions btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size))
    (code : Loaded live old m btcdRV64Sha256Base btcdRV64Sha256
      (TextAccess permissions btcdRV64Sha256Base btcdRV64Sha256.size)) :
    ∃ u, ShaAt m i sig h signature key u ∧
      Scan.Framed t.mem u.mem (hashBase old) 296 := by
  obtain ⟨u, call⟩ := run.toSha guard jump
  have frame : Scan.Framed t.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have data := run.views.after frame
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pos, bound, _⟩ := id run
  refine ⟨u, ?_, frame⟩
  refine ⟨⟨t, run, call⟩, data, code.after data.kept, pos, bound, call.len, ?_, ?_, ?_⟩
  · rw [call.ptr]
    exact (data.second.2.2 pos).access
  · rw [call.stack]
    exact writable (by decide) (by decide)
  · rw [call.ptr]
    exact data.second.2.1

/-- The reached Hash160 call supplies the complete SHA-256 input and
the checked call preserves the earlier payloads and the result object. -/
theorem HashAt.sha (run : HashAt m i sig h signature key t)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (jump : Loaded live old m btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline
      (TextAccess permissions btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size))
    (code : Loaded live old m btcdRV64Sha256Base btcdRV64Sha256
      (TextAccess permissions btcdRV64Sha256Base btcdRV64Sha256.size)) :
    ∃ u, ShaAt m i sig h signature key u := by
  obtain ⟨u, sha, _⟩ := run.shaFramed guard jump code
  exact ⟨u, sha⟩

/-- The represented caller uses the same transaction, scripts and images
from the constructor through the first cryptographic primitive. -/
def ShaEntryIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u

/-- The same checkpoint in the original zero-filled caller. -/
def ShaEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ShaEntryIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- For any two nonempty unlocking pushes the selected key reaches
crypto/sha256.Sum256 after the linked OP_DUP and OP_HASH160 calls. -/
theorem sha256In {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ShaEntryIn initial i sig h signature key := by
  obtain ⟨t, run⟩ := hashIn valid fit unlock size ok
  exact run.sha (DigestLayout.guardIn ok) (DigestLayout.codeIn ok 19 rfl (by decide +kernel))
    (DigestLayout.codeIn ok 15 rfl (by decide +kernel))

/-- The original caller specializes this path to its initial memory. -/
theorem sha256 (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ShaEntry i count sig h signature key :=
  sha256In valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
