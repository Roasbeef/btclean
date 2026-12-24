import BtcLean.Impl.ISA.X86.VerifyUnlockKeyHash
import BtcLean.Impl.ISA.X86.VerifyDupPool
import BtcLean.Impl.ISA.X86.VerifySequencePoolRuntime

/-!
  # The two populated script arguments for a concrete x86-64 caller

  The unlock object has a separate external data page. Its execution
  record is at +2176. The first reader starts with the same empty stack
  and zero counter used by the existing locking interpreter service.

  Checked claims:
  * The caller represents both scripts at their original encoded lengths.
  * The fixed responder supplies every reached scriptSig request.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash : List UInt8} {tokens : List Script.Token}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Any push sequence that fits the scriptSig page can use
the same concrete linked caller and fixed allocator. -/
theorem entry (seq : Spend.PushSequence sig tokens) (short : sig.length ≤ 3840)
    (small : pk.length ≤ 10000) (limit : tokens.length ≤ 1000) :
    UnlockEntry permissions live live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data (data + word pk.length) registers .unknown
      (Split.memory sig pk) sig pk tokens := by
  have srcAt : src.toNat = 0x2100 := rfl
  have pkAt : data.toNat = 0x10000 := rfl
  have supply := Split.supply (sig := sig) small
  refine ⟨Split.context small, (Split.original small).1, rfl, rfl,
    Split.unlockingInPage small short,
    ⟨held (by decide), separate (by decide) (by decide) (by decide)⟩,
    ⟨held (by omega), separate (by decide) (by omega)
      (.inr (le_trans (by omega : src.toNat + sig.length ≤ 0x3000) (by decide))),
      readable (by omega)⟩,
    Split.locking small, ⟨held (by decide), separate (by decide) (by decide) (by decide)⟩,
    ⟨held (by omega), separate (by decide) (by omega)
      (.inr (by change 0x10000 + _ ≤ 0x27538; omega)), readable (by omega)⟩,
    held (by decide +kernel), (Split.caller small).1, Split.guards, held (by decide), ?_⟩
  intro s path call
  have start : Supply s.mem 0 := supply.frame (fun _ safe => path.frame safe)
  exact interpreterAt start call (.inl rfl) rfl seq (limit.trans (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
