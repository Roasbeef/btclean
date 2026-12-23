import BtcLean.Impl.ISA.X86.VerifySequencePoolRuntime

/-!
  # Pool replies along the maximal decoded prefix

  A truncated final read leaves no next payload. Track the complete
  tokens at each checkpoint independently of the existence of a parse
  for the remaining bytes. This gives the same allocation bounds for
  both insertion branches and all replacements of the reader.

  Checked claims:
  * Every reached history preserves the concrete pool layout and depth.
  * The same concrete responder serves all calls through item 1,000.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Suffix

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool
open VerifyWitness (sp low)
open VerifyPairExample (resumed)
open Eval.Payload Eval.Payload.Sequence
open Script (Token)

set_option maxRecDepth 65536

variable {s : State} {data stop : Word} {h : Mark} {r : Nat → Word}
  {bytes : List UInt8}

private def Layout (h : Mark) : Prop :=
  h.items.length + (Token.readAll h.rest).length ≤ 1000 ∧
  (∀ token ∈ Token.readAll h.rest, token.data.length ≤ 520) ∧
  Supply h.state.mem h.items.length ∧ Earlier live h.items ∧
  h.buf = reader h.cap ∧ h.cap ≤ 520 ∧ h.array = headers h.count ∧ h.count ≤ 2000

private theorem history (start : Supply s.mem 0)
    (depth : (Token.readAll bytes).length ≤ 1000)
    (sizes : ∀ token ∈ Token.readAll bytes, token.data.length ≤ 520)
    (path : History permissions live respond 0 move sp low 0x6000 data stop bytes s h) :
    Layout h := by
  obtain ⟨initial, beginAt, steps⟩ := path
  induction steps with
  | refl =>
    obtain ⟨op, tail, token, rest, buf, array, ptr, entry, copied, state,
      rfl, parse, read, insert, path, _, rfl⟩ := beginAt
    rw [Token.readAll_of_read_some parse] at depth sizes
    obtain ⟨size, more⟩ := List.forall_mem_cons.mp sizes
    obtain ⟨buffer, supply⟩ := start.reader size read
    obtain ⟨slots, rfl, body⟩ := supply.first insert
    exact ⟨by simpa [Nat.add_comm] using depth, more, body.path path,
      lower.empty.append (by decide) size, buffer, size, slots, (by decide : 1 ≤ 2000)⟩
  | tail _ step ih =>
    obtain ⟨op, tail, token, rest, buf, loaded, array, count, ptr, state,
      input, parse, read, insert, rfl⟩ := step
    obtain ⟨limit, bounds, counter, earlier, buffer, small, slots, bound⟩ := ih
    rw [input, Token.readAll_of_read_some parse] at limit bounds
    obtain ⟨size, more⟩ := List.forall_mem_cons.mp bounds
    rw [List.length_cons] at limit
    obtain ⟨fresh, before⟩ := counter.loaded buffer size read
    obtain ⟨place, fits, rfl, done⟩ := before.added (by omega) bound slots insert
    refine ⟨?_, more, ?_, earlier.append (by omega) size, fresh, max_le small size, place, fits⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simpa using done

/-- Every reached allocation, copy and delete in the prefix is
served by the original responder, even when the next read fails. -/
theorem runtime (supply : Supply s.mem 0)
    (call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 r 324 (r 7) 2176 s)
    (err : r 9 = 0x4000)
    (depth : (Token.readAll bytes).length ≤ 1000)
    (sizes : ∀ token ∈ Token.readAll bytes, token.data.length ≤ 520) :
    Eval.Payload.Sequence.Runtime permissions live respond 0 move sp low 0x6000 (r 9)
      0xc0ffee (0 + coreAMD64VerifyScriptBase + 324) data stop s.regs s.flags s.mem
      bytes (Token.readAll bytes) := by
  have start : Supply (⟨0 + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ :
      State).mem 0 := supply
  refine ⟨firstRead _, ?_, ?_, ?_, ?_⟩
  · intro token rest eq
    have size := sizes token (by simp [eq])
    exact ⟨start.allocations size, supply.firstLibraryAt call.2.2.2.2.2.2.2.2.2.2.1
      (.inl rfl) err⟩
  · intro mark _ path _ _ _
    obtain ⟨limit, _, _, earlier, buffer, small, slots, bound⟩ := history start depth sizes path
    rw [slots, buffer]
    intro call _ pc _ top link n grow bound' arg
    refine ⟨_, readAt pc rfl link arg bound', resumed _ _ _,
      reader_fresh access (earlier.belowReader (by omega) bound) small grow bound', ?_⟩
    intro release _ _ pc' _ _ _ _ _
    exact ⟨_, deleteAt pc', resumed _ _ _, fun _ _ => rfl⟩
  · intro mark op tail token rest buf loaded path input parse read _ _
    obtain ⟨limit, bounds, counter, earlier, buffer, small, slots, bound⟩ :=
      history start depth sizes path
    rw [input, Token.readAll_of_read_some parse] at bounds
    have size := (List.forall_mem_cons.mp bounds).1
    obtain ⟨rfl, state⟩ := counter.loaded buffer size read
    rw [slots]
    unfold AddRuntime
    split
    · rename_i eq
      rw [← eq]
      intro call trace _
      exact fullAt (state.path trace) earlier (by omega) (max_le small size) size
    exact inplace state earlier (by omega) (max_le small size) size bound
  intro _ _ _ _ _ _
  exact readerRelease _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Suffix
