import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.AcceptPhase
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The hash of a header in maybeAcceptBlockHeader of btcd on x86-64

  Checked claims:
  * `leads_acceptHash`: the function computes the hash of the header and copies it
    to a local variable.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given copy_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m heap : Memory} {f g : Flags}
  {i v p a w₁ w₂ fs : Word} {cost e : Nat} {h : BlockHeader}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The second stretch of the function computes the hash of the header. -/
theorem leads_acceptHash (hashes : HashLibrary G)
    (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (head : HeaderAt G S (u 3) h) (st : AcceptState G S u m i v p a cost e q heap)
    (word : readLE heap (u 0 + 240#64) 8 = w₁) (word' : readLE heap (u 0 + 248#64) 8 = w₂)
    (cheap : G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a4728#64, q, g, heap, fs⟩
      (AcceptPhase G S u f m fs i v p cost (e - G.fee) out 0x7a4754#64 fun _ heap =>
        Symbolic.Bytes heap (u 4 + 18446744073709551368#64) h.hash.bytes ∧
          readLE heap (u 0 + 240#64) 8 = w₁ ∧ readLE heap (u 0 + 248#64) 8 = w₂) := by
  obtain ⟨mid, now, ⟨chain, header, flags, skip, previous, parent, node⟩, free, free'⟩ := st
  delta acceptWrites at now ready
  xgo_resume 248
  xgo_run
  xgo_call hashes.headerHash _ _ _ _ _ h with q₂ heap hash
  refine .done (.inr ⟨rfl, rfl, _, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩, hash, ?_, ?_⟩)
  all_goals dsimp only
  · xgo_midway
  · go_state
  all_goals first
    | with_reducible assumption
    | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
