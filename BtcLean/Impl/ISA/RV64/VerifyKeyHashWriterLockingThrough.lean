import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterWriteThrough

/-!
  # Execution after the linked output size writer

  An empty script takes a checked path to the return. Every other
  script first submits its actual bytes and continues from the
  state returned by the SHA service.

  Checked claims:
  * Every permitted reply continues to the output writer's return.
  * A concrete return exists in either case.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize
variable {ptr : Word} {n : Nat} {code : List UInt8}
variable {P Q : State → Prop} {tx : Tx} {coin : Coin} {input : TxIn}


/-- A trace from the last reply must end at the linked return with
the completed receiver and the original cursor. -/
def OutputExit (entry : State) (bytes : List UInt8) (s : State) (next : State → Prop) : Prop :=
  ∃ out, CheckedTrace permissions s out ∧ OutputPost entry bytes out ∧ next out

/-- The script contributes one further write precisely when nonempty. -/
def LockingThrough (entry : State) (bytes code : List UInt8) (s : State)
    (next : State → Prop) : Prop :=
  if code = [] then OutputExit entry (bytes ++ code) s next
  else WriteThrough bytes code (coreRV64OutputWriterBase + 116) s fun back =>
    OutputExit entry (bytes ++ code) back next

/-- The completed frame at the final checked return is available
for any continuation of the caller. -/
theorem LockingThrough.extend (h : LockingThrough entry bytes code s P)
    (step : ∀ {out}, OutputPost entry (bytes ++ code) out → P out → Q out) :
    LockingThrough entry bytes code s Q := by
  have finish {last : State} (exit : OutputExit entry (bytes ++ code) last P) :
      OutputExit entry (bytes ++ code) last Q := by
    obtain ⟨out, path, post, result⟩ := exit
    exact ⟨out, path, post, step post result⟩
  unfold LockingThrough at h ⊢
  split at h <;> rename_i e
  · rw [ite_eq_left e]
    exact finish h
  rw [ite_eq_right e]
  exact h.extend fun exit => finish exit

/-- Some execution from the count return reaches the saved
link with the entire locking script in the receiver. -/
theorem LockingThrough.witness (h : LockingThrough entry bytes code s P) :
    ∃ out, OutputPost entry (bytes ++ code) out ∧ P out := by
  unfold LockingThrough at h
  split at h
  · obtain ⟨out, _, result⟩ := h
    exact ⟨out, result⟩
  obtain ⟨_, _, _, _, _, out, _, result⟩ := h.witness
  exact ⟨out, result⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both branches after the count call execute to the loop.
Every SHA response permits the guard check and register restoration. -/
theorem OutputWork.locking (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (stack : entry.regs 2 = hashFrame) (ret : entry.regs 1 = coreRV64SignatureHashBase + 1168)
    (pc : s.pc = coreRV64OutputWriterBase + 66)
    (source : LockingSource s.mem p ptr code) (fits : bytes.length + code.length < 2 ^ 64) :
    LockingThrough entry bytes code s (fun _ => True) := by
  obtain ⟨call, path, live, atSite⟩ := h.payload image size pc source fits
  unfold LockingThrough
  split at atSite
  · rename_i empty
    rw [ite_eq_left empty, empty, List.append_nil]
    obtain ⟨out, run, post⟩ := live.finish image size guard stack ret atSite
    exact ⟨out, path.trans run, post, trivial⟩
  rename_i nonempty
  rw [ite_eq_right nonempty]
  refine ⟨call, path, atSite, ?_⟩
  intro back reply
  obtain ⟨site, after⟩ := live.returned atSite reply
  obtain ⟨last, jump, ready, dest⟩ := after.afterPayload image size site
  obtain ⟨out, run, post⟩ := ready.finish image size guard stack ret dest
  exact ⟨out, jump.trans run, post, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
