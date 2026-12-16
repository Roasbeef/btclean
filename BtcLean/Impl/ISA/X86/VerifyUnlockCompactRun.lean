import BtcLean.Impl.ISA.X86.VerifyUnlockCompactShort
import BtcLean.Impl.ISA.X86.VerifyUnlockCompactMedium
import BtcLean.Impl.ISA.X86.VerifyUnlockCompactExit

/-!
  # Complete x86-64 serialization of a bounded input count

  The helper selects a single direct byte or an FD marker followed by
  a little-endian word. The second write starts from the state reached
  by the first. The direct case requests only one response.

  Checked claims:
  * For any scratch contents the helper returns with the exact independent
    CompactSize encoding appended to its earlier stream.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open BtcLean.Serialize

/-- The checked width decision, one or two nested SHA writes and checked
helper return for a count at most 32768. -/
def CompactRun (start out : State) (n : Nat) (bytes : List UInt8) (first second : Memory) : Prop :=
  CompactEntry start n bytes ∧
  ∃ arm last, CheckedTrace permissions start arm ∧
    arm.pc = coreAMD64WriteCompactSizeBase + (if n < 253 then 192 else 144) ∧
    (if n < 253 then
      CompactWrite arm last (coreAMD64WriteCompactSizeBase + 212) bytes
        (CompactSize.encode (UInt64.ofNat n)) first
    else
      ∃ mid, CompactWrite arm mid (coreAMD64WriteCompactSizeBase + 164) bytes [0xfd] first ∧
        CompactWrite mid last (coreAMD64WriteCompactSizeBase + 187) (bytes ++ [0xfd])
          (CompactSize.encodeFixedWidth 2 (UInt64.ofNat n)) second) ∧
    CompactExit start last out (bytes ++ CompactSize.encode (UInt64.ofNat n))

/-- For every pair of scratch memories the writer reaches its original
caller with the exact CompactSize suffix, using just one reply below 253. -/
theorem CompactEntry.run (entry : CompactEntry start n bytes) (first second : Memory) :
    ∃ out, CompactRun start out n bytes first second := by
  obtain ⟨arm, path, site, count, obj, live⟩ := entry.begin
  by_cases short : n < 253
  · obtain ⟨last, written, done⟩ := live.direct entry (by simpa [short] using site)
      count obj short first
    obtain ⟨out, exit⟩ := done.finish entry written.pc (.inl rfl)
    exact ⟨out, entry, arm, last, path, site, by rw [ite_eq_left short]; exact written, exit⟩
  obtain ⟨mid, last, tag, value, done⟩ := live.medium entry (by simpa [short] using site)
    obj (Nat.le_of_not_lt short) first second
  obtain ⟨out, exit⟩ := done.finish entry value.pc (.inr rfl)
  refine ⟨out, entry, arm, last, path, site, ?_, exit⟩
  rw [ite_eq_right short]
  exact ⟨mid, tag, value⟩

/-- The actual return retains the appended count, the original register
values and every caller byte outside the exact helper footprint. -/
theorem CompactRun.exit {first second : Memory} (h : CompactRun start out n bytes first second) :
    ∃ last, CompactExit start last out (bytes ++ CompactSize.encode (UInt64.ofNat n)) := by
  obtain ⟨_, _, last, _, _, _, done⟩ := h
  exact ⟨last, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
