import BtcLean.Impl.ISA.RV64.EngineResponderBox

/-!
  # Execute runtime obligations at the OP_1 entry

  The dispatch and number frames lie below the original SP. All live
  reads outside NewEngine avoid those frames. The fifth allocation
  preserves both earlier stacks, and the conversion preserves the
  encoded byte as well.

  Checked claims:
  * The nested frames have every needed permission and separation.
  * For each constructor result under the pure responder, the same
    responder satisfies PositiveCalls without a verdict assumption.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 16384

variable {a b : Word} {n k : Nat}

/-- Each range in the fixture below the end of the heap is readable. -/
theorem readable (fit : a.toNat + n ≤ 0x4070000) : Span permissions.readable a n := by
  apply interval (by omega)
  intro x _ hi
  exact lt_of_lt_of_le hi fit

/-- The entire reserved stack region is writable. -/
theorem writable (lo : 0x7000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x9000) :
    Span permissions.writable a n := by
  apply interval (by omega)
  intro x lower upper
  exact .inl ⟨lo.trans lower, upper.trans_le hi⟩

/-- Every live read outside the constructor misses its nested frames. -/
theorem outside (lo : 0x7000 ≤ b.toNat) (hi : b.toNat + k ≤ old.toNat + 296)
    (held : Span live a n) (sep : DisjointRead old 296 a n) :
    DisjointRead b k a n := by
  intro j hj
  have ok := held.2 j hj
  have safe := sep j hj
  generalize a + BitVec.ofNat 64 j = x at ok safe ⊢
  unfold live at ok
  rw [BitVec.toNat_sub] at safe ⊢
  change 0x7000 ≤ b.toNat at lo
  have addr : old.toNat = 0x7f38 := rfl
  omega

/-- The constructor's live external inputs avoid all parser slots. -/
theorem stackClear : StackClear live old := by
  intro a n held sep
  exact ⟨sep, outside (by decide) (by decide) held sep,
    outside (by decide) (by decide) held sep⟩

/-- The dispatcher and number frames have room, are aligned and
cannot overlap the live caller data, engine or first item. -/
theorem numberStack : NumberStack permissions live old (window 0) (window 2) := by
  refine ⟨⟨readable (by decide), writable (by decide) (by decide), by decide, ?_, ?_, ?_⟩,
    readable (by decide), writable (by decide) (by decide), by decide, ?_, ?_, ?_⟩
  all_goals first
    | exact fun _ _ => outside (by decide) (by decide)
    | exact separate (by decide) (by decide) (by decide)

/-- Each range below a protected bound is live. -/
theorem priorSpan {i : Nat} (fit : a.toNat + n ≤ (window i).toNat) :
    Span (prior i) a n := by
  have top := (window i).isLt
  exact interval (by omega) (fun _ _ hi => hi.trans_le fit)

/-- The number response preserves the caller data and all four
constructor allocations. -/
theorem numberLive : NumberLive live (prior 4) old (window 0) (window 2) :=
  ⟨fun _ h => lt_of_lt_of_le h.1 (by decide), ⟨priorSpan (by decide), priorSpan (by decide)⟩,
    priorSpan (by decide), priorSpan (by decide), priorSpan (by decide)⟩

/-- The conversion also preserves the new number buffer. -/
theorem dropLive : DropLive live (prior 5) old (window 0) (window 2) :=
  ⟨fun _ h => lt_of_lt_of_le h.1 (by decide), priorSpan (by decide),
    priorSpan (by decide), priorSpan (by decide), priorSpan (by decide)⟩

/-- The encoded number gets a fresh writable nine-byte buffer. -/
theorem numberAllocation (g : Word) (start : State) :
    NumberRuntime permissions (prior 4) respond (numberBase old) g start := by
  intro s _ request
  have earlier : Before (prior 4) 4 := fun _ h => h
  have storage := earlier.allocate (n := 9) (by decide) (by decide)
  refine ⟨_, numberReply request, resumes _ _ _, storage.1, storage.2.1, ?_⟩
  exact separate (a := window 4) (by decide) (by decide) (by decide)

/-- The responder provides the buffer and the ignored error copy
for every returned constructor result, including for the OP_1 caller. -/
theorem positiveCalls {r : Nat → Word} {m : Memory} {script cap ra : Word}
    {op : UInt8} {num : Nat} :
    ∀ vm pair main alt s, Returned permissions live respond old vm pair main alt r m
      script 0 cap s →
      PositiveCalls permissions live respond m s.mem old vm main ra (r 27) op num
        (invoke s ra) := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  refine ⟨numberStack, clear (by decide) (by decide), prior 4, numberLive,
    numberAllocation _ _, ?_⟩
  intro buf t via _
  rw [numberPtr via]
  exact ⟨prior 5, dropLive, priorSpan (by decide), conversion _⟩

end BtcLean.Impl.ISA.RV64.EngineWitness
