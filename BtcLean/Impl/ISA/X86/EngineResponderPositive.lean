import BtcLean.Impl.ISA.X86.EngineResponderRegions

/-!
  # AMD64 number and error responses

  The five allocation windows agree with the RV64 witness. The
  conversion uses the same bytewise copy at an address separate
  from the runtime caller. Each response pops the stacked return
  address and restores the callee-saved AMD64 state.

  Checked claims:
  * The responder meets the entered conversion and makeslice contracts.
  * It supplies PositiveCalls for each returned constructor result.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness
  (old live Before outside separate window prior priorSpan destination copyError
    copySpace copyKeeps copyRead)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute

set_option maxRecDepth 16384

/-- The conversion copies the input error to canonical user memory
outside the caller's frame and all prior windows. -/
theorem conversion (start : State) : Runtime permissions respond (prior 5) start := by
  intro s _ pc _ typ _ _ _ _
  let dst := destination (s.regs 4)
  have reply : respond s = some (resume s dst (copyError s.mem (s.regs 3) dst)) := by
    simp only [respond, pc, typ]
    rfl
  obtain ⟨⟨nz, read, fresh⟩, aligned, sep⟩ := copySpace (s.regs 4)
  exact ⟨_, reply, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, copyKeeps _ _ _⟩,
    ⟨nz, readUser read, fresh⟩, aligned, sep, fun off fit => copyRead _ _ _ off 8 fit⟩

/-- The PushInt frame has user permissions and is separate from
the engine, first item and caller reads. -/
theorem numberStack : NumberStack permissions live old (window 0) (window 2) :=
  ⟨readable (by decide), writable (by decide) (by decide),
    fun _ _ => outside (by decide) (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The number allocation preserves the caller data, suspended
frames and both stack windows. -/
theorem numberLive : NumberLive live (prior 4) old (window 0) (window 2) :=
  ⟨fun _ h => lt_of_lt_of_le h.1 (by decide), priorSpan (by decide), priorSpan (by decide),
    priorSpan (by decide), priorSpan (by decide)⟩

/-- The conversion also preserves the encoded byte. -/
theorem dropLive : DropLive live (prior 5) old (window 0) (window 2) :=
  ⟨fun _ h => lt_of_lt_of_le h.1 (by decide), priorSpan (by decide),
    priorSpan (by decide), priorSpan (by decide), priorSpan (by decide)⟩

/-- PushInt receives a fresh writable nine-byte buffer. -/
theorem numberAllocation (fs g : Word) (start : State) :
    NumberRuntime permissions (prior 4) respond (numberBase old) fs g start := by
  intro s _ request
  have before : Before (prior 4) 4 := fun _ h => h
  have storage := allocate (n := 9) before (by decide) (by decide)
  refine ⟨_, numberReply request, resumes _ _ _, storage.1, storage.2.1, ?_⟩
  exact separate (a := window 4) (by decide) (by decide) (by decide)

/-- The same AMD64 responder supplies both Execute calls for every
engine returned from the four constructor allocations. -/
theorem positiveCalls {r : Nat → Word} {f : Flags} {m : Memory} {fs script cap ra : Word}
    {op : UInt8} {num : Nat} :
    ∀ vm pair main alt s, Returned permissions live respond old fs vm pair main alt r f m
      script 0 cap s →
      PositiveCalls permissions live respond m s.mem old fs vm main (r 5) ra (r 14) op num
        (invoke s ra) := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  refine ⟨numberStack, separate (by decide) (by decide) (by decide),
    prior 4, numberLive, numberAllocation _ _ _, ?_⟩
  intro buf t via _
  rw [numberPtr via]
  exact ⟨prior 5, dropLive, priorSpan (by decide), conversion _⟩

end BtcLean.Impl.ISA.X86.EngineWitness
