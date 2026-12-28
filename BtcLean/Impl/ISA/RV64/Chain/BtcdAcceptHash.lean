import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AcceptParts
import BtcLean.Impl.ISA.RV64.Chain.AcceptPhase
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The hash of a new header in maybeAcceptBlockHeader of btcd on RV64

  Checked claims:
  * `leads_acceptHash`: the function writes the hash of the header into its
    frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m heap : Memory} {i v p a w₁ w₂ : Word}
  {cost e : Nat} {h : BlockHeader} {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The second stretch of the function computes the hash of the header. -/
theorem leads_acceptHash (hashes : HashLibrary G)
    (parts : Linked G.p AcceptPart.image heap) (site : AcceptFrame G u i v)
    (head : HeaderAt G S (u 11) h) (st : AcceptState G S u m i v p a cost e q heap)
    (word : readLE heap (u 10 + 240#64) 8 = w₁) (word' : readLE heap (u 10 + 248#64) 8 = w₂)
    (cheap : G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2dc35a#64, q, heap⟩
      (AcceptPhase G S u m i v p cost (e - G.fee) out 0x2dc412#64 fun _ heap =>
        Symbolic.Bytes heap (u 2 + 18446744073709551432#64) h.hash.bytes ∧
          readLE heap (u 10 + 240#64) 8 = w₁ ∧ readLE heap (u 10 + 248#64) 8 = w₂) := by
  obtain ⟨now, top, thread, ⟨back, chain, header, flags, skip, previous, parent, node⟩, free,
    free'⟩ := st
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃⟩ := site
  delta acceptWrites at now away
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call hashes.headerHash _ _ _ h with q₂ heap hash
  · simp only [readMemory]
    decide
  · simpa only [readMemory] using head
  go_run 30
  go_copy heap
  replace hash : Symbolic.Bytes heap (u 2 + 18446744073709551464#64) h.hash.bytes :=
    fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
  clear copy
  go_run 10
  go_copy heap
  replace hash : Symbolic.Bytes heap (u 2 + 18446744073709551432#64) h.hash.bytes :=
    fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
  clear copy
  refine .done (.inr ⟨rfl, _, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩, hash, ?_,
    ?_⟩)
  all_goals dsimp only
  · go_state
  all_goals first
    | with_reducible assumption
    | simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
