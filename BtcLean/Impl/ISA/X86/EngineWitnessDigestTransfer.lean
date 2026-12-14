import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.X86.EngineWitnessSumResult
import BtcLean.Impl.ISA.X86.ExecuteDigestReturn
import BtcLean.Impl.ISA.X86.ExecuteRipemdReturn

/-!
  # Reading HASH160 through the linked x86-64 vector moves

  Checked claims:
  * Each of the three transfers before the handler preserves all
    active script data, link words, the guard and the allocation.
  * The SHA-256 and RIPEMD-160 results supplied by the actual calls
    give all twenty HASH160 bytes after each move.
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

variable {u s : State} {heap : Memory} {a b : Word}

/-- The twenty bytes starting at this location are exactly Bitcoin's
HASH160 digest of the public key in the second unlocking push. -/
def DigestAt (heap : Memory) (a : Word) (key : Script.Token) : Prop :=
  ∀ j (hj : j < (Hash160.hash160 key.data).length),
    heap (a + word j) = (Hash160.hash160 key.data)[j].toBitVec

/-- Both vectors together preserve the entire digest at its destination. -/
theorem DigestAt.transfer (data : DigestAt heap a key) (b : Word) :
    DigestAt (digestTransfer heap a b) b key := by
  intro j hj
  exact (digestTransfer_byte _ _ _ _ (hj.trans_le (Hash160.hash160_length _).le)).trans
    (data j hj)

/-- The service's actual destination is the local buffer read by the linked code. -/
theorem AfterSum.localDigest (result : AfterSum m sig signature key u s out)
    (call : SumCall key v s) : DigestAt out.mem (methodBase + 44) key := by
  rw [← call.dest]
  exact result.digest

/-- Each transfer lies within the stack and misses both saved base
pointers, both return links, the saved input and output addresses. -/
theorem RipemdLive.move (held : RipemdLive m heap sig signature key u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (a : Word) (site : b = hashFrame + 168 ∨ b = hashFrame + 260 ∨ b = hashFrame + 296) :
    RipemdLive m (digestTransfer heap a b) sig signature key u := by
  have frame := digestTransfer_framed heap a b
  have low : 0x7000 ≤ b.toNat := by rcases site with rfl | rfl | rfl <;> decide
  have hi : b.toNat + 20 ≤ old.toNat + 296 := by rcases site with rfl | rfl | rfl <;> decide
  have keep : Core.Heap.Preserved live old 296 heap (digestTransfer heap a b) :=
    fun _ _ h gap => frame _ _ (outside low hi h gap)
  refine ⟨held.data.afterStack src low hi frame, held.code.after keep,
    (frame _ _ ?_).trans held.guard, (frame _ _ ?_).trans held.saved,
    (frame _ _ ?_).trans held.outer, (frame _ _ ?_).trans held.base,
    (frame _ _ ?_).trans held.handler, (frame _ _ ?_).trans held.spill,
    (frame _ _ ?_).trans held.result⟩
  all_goals
    rcases site with rfl | rfl | rfl <;> exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
