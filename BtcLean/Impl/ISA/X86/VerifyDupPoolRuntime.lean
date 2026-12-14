import BtcLean.Impl.ISA.X86.VerifyDupPoolRequest

/-!
  # x86-64 OP_DUP on the existing sequence pool

  The checked unlocking path fixes the old slot and payload. The
  growth call uses the same pool after the temporary copy, with
  the allocation count still at one.

  Checked claims:
  * Each reached OP_DUP service has a deterministic response.
  * The final cleanup releases both allocations and the array.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (reader headers payload Earlier reader_fresh)
open Core.StackItems (withItems withRegion)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)

set_option maxRecDepth 32768

variable {s t u : State} {m : Memory} {buf old ptr : Word} {n : Nat}
  {keep : Word → Prop} {sig bytes : List UInt8}

/-- The actual growth service doubles a full array and allocates
the duplicate next to the earlier payload pool. -/
theorem growthAt {items : Core.StackItems.Items} {stack : Word}
    (ready : Supply s.mem items.length) (prior : Earlier live items)
    (depth : items.length ≤ 1000) (bound : n ≤ 520) :
    Eval.Dup.Grow permissions (withItems live items) respond 0 move sp low 0x6000
      stack (headers items.length) buf n s items.length := by
  intro ptr t path _ _
  obtain ⟨rfl, state⟩ := prepared ready bound path
  have grow := fullAt state prior depth bound bound
  rw [show Eval.Payload.Sequence.inserting live (reader n) n items =
      Eval.Payload.withBuffer (withItems live items) (reader n) n from
      Core.StackItems.withItems_region] at grow
  exact grow

/-- The full growth service uses the protected temporary and the
same one-slot layout inherited from the unlocking push. -/
theorem growth {stack : Word} (h : Supply s.mem 1) (bound : bytes.length ≤ 520) :
    Eval.Dup.Grow permissions (withItems live [(payload 0, bytes)]) respond 0 move sp low 0x6000
      stack (headers 1) (payload 0) bytes.length s := by
  have prior : Earlier live [(payload 0, bytes)] := lower.empty.append (by decide) bound
  exact growthAt h prior (by simp) bound

/-- Both copies, the temporary release and the caller's destructor
run on the same deterministic service. The first script's reader
has already been deleted when the temporary request arrives. -/
theorem runtime (h : Supply m 0) (pos : 0 < bytes.length) (bound : bytes.length ≤ 520) :
    DupRuntime permissions live live respond 0 move sp low 0x6000 0xc0ffee
      registers .unknown m bytes := by
  intro old ptr s path
  obtain ⟨rfl, rfl, ready⟩ := Split.inherited h bound path
  refine ⟨?_, fun _ _ _ k _ _ _ => stackReleases _ k⟩
  intro t trace _
  have init := ready.path trace
  refine ⟨allocator init pos bound, ?_, ?_, ?_⟩
  · intro _
    exact ⟨init.2, Core.StackItems.prior _ (held (by decide +kernel)),
      Core.StackItems.prior _ (held (by decide)),
      separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), library _⟩
  · exact growth init bound
  rintro _ _ _ _ _ _ _ _ call ⟨_, pc, _⟩
  exact ⟨_, deleteAt pc, resumed _ _ _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup
