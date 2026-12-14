import BtcLean.Impl.ISA.X86.EngineWitnessShaLive

/-!
  # The linked x86-64 SHA-256 entry for the selected key

  Checked claims:
  * The checked Hash160 CALL enters Sum256 on the original key slice.
  * The input, saved link and the ABI's 32-byte stack result region
    have the required permissions in the concrete caller.
  * This proof stops at entry and assumes no hash output.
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

/-- The selected caller reaches the linked SHA-256 entry, with its
input in RAX and RBX and room for the result above the pushed link. -/
def ShaAt (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (u : State) : Prop :=
  (∃ t, HashAt m i sig h signature key t ∧ ShaCall sig signature key t u) ∧
    HashLive m u.mem sig signature key ∧
    0 < key.data.length ∧ key.data.length ≤ 520 ∧
    u.regs 3 = word key.data.length ∧
    UserSpan permissions.readable (u.regs 0) key.data.length ∧
    UserSpan permissions.readable (u.regs 4) 8 ∧
    UserSpan permissions.writable (u.regs 4 + 8) 32 ∧
    (∀ j (hj : j < key.data.length), u.mem (u.regs 0 + word j) = key.data[j].toBitVec)

/-- The SHA-256 caller uses exactly the selected unlocking and locking
scripts from the represented memory. -/
def ShaEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key u

/-- The SHA-256 call retains the original key bytes for this same run. -/
theorem HashAt.enteredSha {t u : State}
    (run : HashAt m i sig h signature key t)
    (call : ShaCall sig signature key t u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (unlock : PushSequence sig [signature, key]) :
    ShaAt m i sig h signature key u := by
  have writes : Scan.Framed t.mem u.mem hashFrame 448 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have data := run.views.after src writes
  obtain ⟨pos, bound⟩ := unlock.bounds key (by simp)
  refine ⟨⟨t, run, call⟩, data, pos, bound, call.len, ?_, ?_, ?_, ?_⟩
  · rw [call.ptr]
    exact data.second.readable pos
  · rw [call.top]
    exact readable (by decide)
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.ptr]
    exact data.second.contents

/-- Every selected input with a pair of nonempty pushes reaches the
linked SHA-256 entry on the actual public-key payload. -/
theorem sha256 (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ShaEntry i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small pkSmall
  obtain ⟨t, run⟩ := hash valid fit unlock size
  obtain ⟨u, call⟩ :=
    run.toSha (Segment.readField (i := 6) ok rfl) (DigestLayout.parser ok)
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  exact ⟨u, run.enteredSha call src unlock⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
