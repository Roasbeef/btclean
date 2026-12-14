import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitSetup

/-!
  # RV64 constructor and conversion responses with WITNESS

  The first two script slices retain their ordinary layout. Enabling
  the helper adds a saved link to the bytes the constructor conversion
  must protect. The existing responder already covers this range.

  Checked claims:
  * All checked witness constructor requirements hold.
  * The same responder covers every reached conversion.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute

/-- The updated memory retains every parser mapping and the stack guard. -/
theorem parser (ok : Segment.ordered 0 (parts i count n bytes) = true) :
    ParserImage permissions live (memory i count n bytes) old (regs i bytes 27) := by
  have h := EngineWitness.unlocking.image
  exact ⟨reload ok 25 rfl h.parser, reload ok 30 rfl h.next, h.guard, h.apart,
    by rw [guard ok]; decide, h.pointer, h.records, h.hits, tables ok⟩

/-- The caller supplies the ordinary script bytes and the same slice permissions. -/
theorem locking (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000) :
    ParseInput permissions live (memory i count n bytes) old (regs i bytes 27) (regs i bytes 10)
      (regs i bytes 12) bytes := by
  have h := Sequence.locking (Sequence.ordered valid fit small) seq small
  exact ⟨h.access, h.outside, h.backing, script (ordered valid fit small), h.fits, h.limit, h.valid⟩

private theorem protects (a : Word) (held : BuildWitness.protect live old a) : prior 5 a := by
  rcases held with base | ⟨j, hj, rfl⟩
  · exact base.1.trans (by decide)
  exact (priorSpan (i := 5) (a := BuildWitness.frame old) (n := 8) (by decide)).2 j hj

/-- The conversion copies the actual Go error header into separate storage.
Its live range includes the saved helper link and constructor data. -/
theorem box {r : Nat → Word} {m : Memory} : WitnessRuntime permissions live respond old r m := by
  intro _ _ _ _ s _ _ call path pc mapped typ access
  obtain ⟨back, reply, ⟨link, stack, thread, keep⟩, ⟨nonzero, seen, free⟩, rest⟩ :=
    conversion s call path pc mapped typ access
  exact ⟨back, reply, ⟨link, stack, thread, fun a h => keep a (protects a h)⟩,
    ⟨nonzero, seen, free.mono fun a absent h => absent (protects a h)⟩, rest⟩

/-- The represented witness field and two linked helper images
suffice for the checked constructor's unexpected-witness entry. -/
theorem machineUnexpected {flags : Script.Flags}
    (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (on : flags.witness = true) (hash : flags.p2sh = true)
    (fits : n < 2 ^ 63) :
    UnexpectedEntry permissions live respond (memory i count n bytes) (regs i bytes) old
      (entry valid fit small n) bytes n flags := by
  have ok := ordered (n := n) valid fit small
  have empty := EngineWitness.unlocking
  have bits : regs i bytes 15 = 4097 := rfl
  refine ⟨setup ok, observed valid fit small fits, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    objects, apart, stackClear, parser ok,
    ⟨empty.access, empty.outside, empty.backing, by simp, Nat.zero_le _,
      show (0 : Word).toNat < 2 ^ 63 by decide, parses_nil⟩,
    locking valid fit seq small, rfl, stackSetup ok, stackAllocations, witness ok, box,
    show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide⟩
  all_goals first | rw [guard ok]; decide | simp only [bits, on, hash]; decide

/-- The responder preserves every occupied main-stack header across
the DropN conversion and answers a subsequent false-top conversion. -/
theorem calls {d : Nat} (depth : d ≤ 1003) :
    ∀ vm pair main alt s, Returned permissions live respond old vm pair main alt
      (regs i bytes) (memory i count n bytes) 0 0 0 s →
      DispatchStack permissions live old vm main ∧
      DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
      PushSequenceCalls permissions live respond (memory i count n bytes) old vm main 0x5000
        (regs i bytes 27) (invoke s 0x5000) d := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have room : (window 2).toNat + 24 * d ≤ (window 5).toNat :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 24 depth) _).trans (by decide)
  exact ⟨numberStack.caller, separate (by decide) (by decide) (by decide), prior 5,
    dropLive, priorSpan room, conversion _,
    fun _ t _ _ _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.SequenceWit
