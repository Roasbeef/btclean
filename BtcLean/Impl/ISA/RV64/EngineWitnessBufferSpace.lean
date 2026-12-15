import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.RV64.EngineWitnessPatternEntry

/-!
  # Two disjoint byte buffers for the RV64 deletion code

  Checked claims:
  * Each allocation leaves all earlier slots and caller data live.
  * Scratch may change every stack byte below the saved link down
    to the guard, including the allocator's private frame.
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

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- The encoder writes its pattern after the Boolean slot in window six. -/
def patternPtr : Word := window 6 + 128

/-- The second buffer starts beyond any legal signature's encoding. -/
def deletionPtr : Word := window 6 + 1024

/-- The allocator preserves addresses below the new object except
for the callee's private stack. -/
def bufferLive (sp buf x : Word) : Prop :=
  x.toNat < buf.toNat ∧ sp.toNat - 0x7000 ≤ (x - 0x7000).toNat

/-- A sufficiently small aligned allocation in the final window
preserves every earlier object and the entire caller stack. -/
theorem bufferSpace (base : window 6 + 128 ≤ buf) (align : buf.toNat % 8 = 0)
    (room : buf.toNat + n ≤ 0x4070000) (high : sp.toNat + 296 ≤ buf.toNat) :
    Allocated permissions (bufferLive sp buf) sp buf n := by
  have ge : 0x4000000 ≤ buf.toNat := le_trans (by decide : 0x4000000 ≤ patternPtr.toNat) base
  exact ⟨⟨ne_of_apply_ne BitVec.toNat (by change buf.toNat ≠ 0; omega), readable room,
    interval (by omega) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by omega) (fun _ lo hi => .inr ⟨ge.trans lo, hi.trans_le room⟩),
    align, separate (by omega) (by omega) (.inr high)⟩

/-- Addresses above the current link and below the new allocation
stay live even when every private stack byte changes. -/
theorem bufferCaller {x : Word} (floor : 0x7000 ≤ sp.toNat) (low : sp.toNat ≤ x.toNat)
    (high : x.toNat + n ≤ buf.toNat) : Span (bufferLive sp buf) x n := by
  have endp := buf.isLt
  have gap : DisjointRead 0x7000 (sp.toNat - 0x7000) x n :=
    separate (by change 0x7000 + _ ≤ _; omega) (by omega) (.inl (by change 0x7000 + _ ≤ _; omega))
  have before : Span (fun j : Word => j.toNat < buf.toNat) x n :=
    interval (by omega) (fun _ _ hi => hi.trans_le high)
  exact ⟨before.1, fun i hi => ⟨before.2 i hi, gap i hi⟩⟩

/-- The byte allocator gets arbitrary private stack contents and
clears the exact requested range at the specified fresh address. -/
def bufferHeap (sp buf cap : Word) (scratch m : Memory) : Memory :=
  let priv : Memory := fun x => if (x - 0x7000).toNat < sp.toNat - 0x7000 then scratch x else m x
  LegacyBuffer.clear priv buf cap

/-- Stack use and allocation respect every protected byte. -/
theorem bufferKeeps (cap : Word)
    (space : Allocated permissions (bufferLive sp buf) sp buf cap.toNat) :
    Keeps (bufferLive sp buf) m (bufferHeap sp buf cap scratch m) := by
  intro x kept
  have gap : cap.toNat ≤ (x - buf).toNat := by
    have one : Span (bufferLive sp buf) x 1 := by
      refine ⟨x.isLt, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [word]
    simpa [word] using space.apart one 0 (by decide)
  simp only [bufferHeap, LegacyBuffer.clear, LegacyBuffer.replace,
    ite_eq_right (Nat.not_lt.mpr gap), ite_eq_right (Nat.not_lt.mpr kept.2)]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
