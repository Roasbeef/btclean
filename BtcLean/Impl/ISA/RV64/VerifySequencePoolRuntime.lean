import BtcLean.Impl.ISA.RV64.VerifySequencePoolHistory
import BtcLean.Impl.ISA.RV64.EvalPayloadExcessPath
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # An RV64 response for every supported push sequence

  A pending push bounds both the depth before insertion and every
  payload on that prefix, including the incoming one. This is enough
  to supply the existing indexed runtime, even for the first excess
  item. The construction imposes no initial index or verdict premise.

  Checked claims:
  * The pool supplies the ordinary runtime up to depth 1,001.
  * The same service supports cleanup after first-excess failure.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open BtcLean.Impl.ISA.EvalImages
open SequencePool
open Eval.Payload.Sequence (Pending Reached)

variable {live : Word → Prop} {items : Items} {bytes program : List UInt8}
  {tokens : List Script.Token} {sp array buf : Word} {s t : State} {cap count : Nat}

/-- A pending push identifies a legal, reached prefix and bounds
the existing stack and incoming payload. -/
theorem pending (low : Low live)
    (seq : Spend.PushSequence program tokens) (bound : tokens.length ≤ 1001)
    (path : Reached permissions live respond coreRV64EvalScriptBase 0x5300 sp s
      items array count buf cap t) (next : Pending tokens items bytes) :
    Earlier live items ∧ array = headers count ∧ count ≤ 2000 ∧
      buf = reader cap ∧ cap ≤ 520 ∧ index t.mem = items.length ∧
      items.length ≤ 1000 ∧ bytes.length ≤ 520 := by
  obtain ⟨_, later, order⟩ := next
  have lengths := congrArg List.length order
  simp only [List.length_map, List.length_append, List.length_cons] at lengths
  have legal : ∀ b ∈ items.map Prod.snd ++ bytes :: later, b.length ≤ 520 := by
    rw [← order]
    intro b member
    obtain ⟨tok, inside, rfl⟩ := List.mem_map.mp member
    exact (seq.bounds tok inside).2
  obtain ⟨early, old, limit, source, size, mark⟩ :=
    reached low path (by omega) fun b h => legal b (List.mem_append_left _ h)
  exact ⟨early, old, limit, source, size, mark, by omega,
    legal bytes (List.mem_append_right _ List.mem_cons_self)⟩

/-- The common reader delete preserves every live byte. -/
theorem releases (live : Word → Prop) (sp buf : Word) (cap : Nat) (t : State) :
    Eval.Payload.Releases permissions live respond coreRV64EvalScriptBase sp buf cap t := by
  intro call req
  exact ⟨_, atDelete req.2.1, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For every complete push sequence of at most 1,001 items the same
deterministic service meets the reached interpreter runtime contract. -/
theorem runtime (low : Low live) (sp : Word) (s : State)
    (seq : Spend.PushSequence program tokens) (bound : tokens.length ≤ 1001) :
    Eval.Payload.Sequence.Runtime permissions live respond 0 0x5300 sp s tokens := by
  refine ⟨readerRuntime low sp s, ?_, fun _ _ _ _ _ _ _ _ => moves _, ?_, ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => releases _ _ _ _ _⟩
  · rintro token tail rfl
    exact initial low (seq.bounds token List.mem_cons_self).2 sp s
  · intro items array count buf cap t path _ _ bytes next
    obtain ⟨early, rfl, limit, rfl, size, _, depth, _⟩ := pending low seq bound path next
    exact nextReader early depth limit size sp t _
  intro items array count buf cap t dest bytes u path _ next transfer _ _ _ _
  obtain ⟨early, rfl, limit, rfl, size, mark, depth, legal⟩ := pending low seq bound path next
  obtain ⟨rfl, same⟩ := read transfer legal
  exact insertion early depth limit (max_le size legal) legal (same.trans mark)

/-- The same service supplies the reached delete after a depth error. -/
theorem excess (low : Low live) (sp : Word) (s : State)
    (seq : Spend.PushSequence program tokens) (bound : tokens.length ≤ 1001) :
    Eval.Payload.Excess.Runtime permissions live respond 0 0x5300 sp s tokens :=
  ⟨runtime low sp s seq bound, fun _ _ _ _ _ _ _ _ _ _ _ => releases _ _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
