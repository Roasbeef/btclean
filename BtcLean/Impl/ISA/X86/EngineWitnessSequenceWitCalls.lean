import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitSetup

/-!
  # x86-64 constructor and conversion responses with WITNESS

  The witness helper saves RBP and the incoming link. Both slots
  are already protected by the concrete conversion responder.

  Checked claims:
  * The checked constructor has the actual witness length and flags.
  * The existing responder supports each reached conversion.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan window)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open BtcLean.Impl.ISA.X86.Execute

/-- Both returned objects avoid the parser frame and the two Next spills. -/
theorem clear :
    ∀ vm pair t, ViaPair permissions live respond old 0 vm pair (regs i bytes) .unknown
      (memory i count n bytes) t → ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
  intro vm pair t path
  obtain ⟨engine, scripts⟩ := apart vm pair t path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  exact ⟨⟨engine, separate (by decide) (by decide) (by decide)⟩,
    ⟨scripts, separate (by decide) (by decide) (by decide)⟩⟩

/-- The caller supplies the ordinary script bytes and the same slice permissions. -/
theorem locking (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000) :
    ParseInput permissions live (memory i count n bytes) old (regs i bytes 14) (regs i bytes 0)
      (regs i bytes 1) bytes := by
  have h := Sequence.locking (Sequence.ordered valid fit small) seq small
  exact ⟨h.access, h.outside, h.backing, script (ordered valid fit small), h.fits, h.limit, h.valid⟩

private theorem protects (a : Word) (held : witnessLive live old a) : prior 5 a := by
  rcases held with base | ⟨j, hj, rfl⟩
  · exact base.1.trans (by decide)
  exact (priorSpan (i := 5) (a := BuildWitness.frame old + 88)
    (n := 16) (by decide)).2 j hj

/-- The conversion copies the actual Go error header into separate storage.
Its live range includes the saved RBP, helper link and constructor data. -/
theorem box {r : Nat → Word} {m : Memory} :
    WitnessRuntime permissions live respond old 0 r .unknown m := by
  intro _ _ _ _ s _ _ call path pc mapped typ access addr low up
  obtain ⟨back, reply, ⟨link, stack, bp, thread, fs, lo, hi, keep⟩, ⟨nonzero, seen, free⟩, rest⟩ :=
    conversion s call path pc mapped typ access addr low up
  exact ⟨back, reply, ⟨link, stack, bp, thread, fs, lo, hi,
      fun a h => keep a (protects a h)⟩,
    ⟨nonzero, seen, free.mono fun a absent h => absent (protects a h)⟩, rest⟩

/-- The selected witness count and linked helper images supply
the checked constructor's unexpected-witness entry. -/
theorem machineUnexpected {flags : Script.Flags}
    (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (on : flags.witness = true) (hash : flags.p2sh = true)
    (fits : n < 2 ^ 63) :
    UnexpectedEntry permissions live respond (memory i count n bytes) (regs i bytes)
      .unknown old 0 (entry valid fit small n) bytes n flags := by
  have ok := ordered (n := n) valid fit small
  have empty := Push.unlocking
  have bits : regs i bytes 8 = 4097 := rfl
  have link : readLE (memory i count n bytes) (regs i bytes 4) 8 = 0x5000 :=
    Segment.readField (i := 8) ok rfl
  refine ⟨setup ok, observed valid fit small fits, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl,
    by rw [link]; decide, objects, clear, Push.free, parser ok,
    ⟨empty.access, empty.outside, empty.backing, by simp, empty.fits, empty.limit, parses_nil⟩,
    locking valid fit seq small, rfl, stackSetup ok, stackAllocations, witness ok, box⟩
  all_goals simp only [bits, on, hash]; decide

private theorem top {n : Nat} (depth : n ≤ 1003) :
    RV64.Span (prior 5) (StackPush.slot (window 2) (n - 1)) 24 :=
  (priorSpan (a := window 2) (n := 24 * 1003) (i := 5) (by decide)).field
    (24 * (n - 1)) 24 (by omega)

/-- The responder preserves the occupied top across DropN and handles
the next conversion if the actual Boolean pop returns false. -/
theorem calls {d : Nat} (depth : d ≤ 1003) :
    ∀ vm pair main alt s, Returned permissions live respond old 0 vm pair main alt
      (regs i bytes) .unknown (memory i count n bytes) 0 0 0 s →
      DisjointRead main (24 * 1003) (child old) 440 ∧
      PushSequenceCalls permissions live respond (memory i count n bytes) old 0 vm main
        (regs i bytes 5) 0x5000 (regs i bytes 14) (invoke s 0x5000) d := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨separate (by decide) (by decide) (by decide), prior 5,
    ⟨dropLive.original, dropLive.link, dropLive.stack, dropLive.engine, top depth⟩,
    conversion _, fun t _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

end BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit
