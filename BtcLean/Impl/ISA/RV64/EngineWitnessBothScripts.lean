import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitCalls
import BtcLean.Impl.ISA.RV64.EngineWitnessSplitSetup
import BtcLean.Impl.ISA.Spend.WitnessCaller

/-!
  # Both script slices with the linked RV64 witness methods

  The extra unlocking slice occupies the same space as in the
  ordinary split caller. The witness code and all table bindings
  come from the same installed memory.

  Checked claims:
  * The parser and both witness methods are loaded with the constructor.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open SpendImages TokenizerImages Tokenizer
open RV64.NewEngine Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {m : Memory}
  (ok : Segment.Installed m (SplitFixture.parts i count sig pk SequenceWit.images))

include ok

private theorem reload {a : Word} {code : Array (BitVec 8)} {access : Prop} {before : Memory}
    (j : Nat) (idx : (SplitFixture.parts i count sig pk SequenceWit.images)[j]? =
      some (.image a code))
    (prior : Loaded live old before a code access) : Loaded live old m a code access :=
  ⟨ok.mapped idx, prior.2⟩

private theorem disabled : readLE m btcdRV64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → m (btcdRV64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    ok.installed (seg := .field btcdRV64Barrier 0) (Segment.listed (i := 41) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Installing both scripts leaves the linked constructor, the
allocators, the parser and both witness methods ready to run. -/
theorem prepared :
    Setup permissions live old m ∧ StackSetup permissions live old m ∧
    ParserImage permissions live m old 0x6000 ∧ BuildWitness.Image permissions live m old := by
  have engine := EngineWitness.setup
  have allocation := EngineWitness.stackSetup
  have parsing := EngineWitness.unlocking.image
  have checks := SequenceWit.witness (SequenceWit.ordered (i := 0) (count := 1) (n := 0)
    (bytes := []) (by decide) (by decide) (by decide))
  have guard : readLE m (0x6000 + 16) 8 = 0x7000 := ok.readField (i := 6) rfl
  exact ⟨⟨reload ok 22 rfl engine.engine, reload ok 13 rfl engine.jump,
    reload ok 11 rfl engine.allocator, reload ok 35 rfl engine.engineType,
    reload ok 33 rfl engine.pairType, engine.flag, engine.protectedFlag, engine.separate,
    disabled ok, engine.frame, engine.read, engine.write, engine.aligned⟩,
    ⟨reload ok 15 rfl allocation.jump, reload ok 12 rfl allocation.allocator,
      reload ok 31 rfl allocation.element⟩,
    ⟨reload ok 25 rfl parsing.parser, reload ok 30 rfl parsing.next, parsing.guard, parsing.apart,
      by rw [guard]; decide, parsing.pointer, parsing.records, parsing.hits,
      live_rv64 (ok.readField (i := 40) rfl) (ok.records (i := 39) rfl)
        (ok.mapped (i := 38) rfl)⟩,
    ⟨reload ok 21 rfl checks.build, reload ok 24 rfl checks.test, reload ok 14 rfl checks.jump,
      reload ok 10 rfl checks.box, reload ok 37 rfl checks.table⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
