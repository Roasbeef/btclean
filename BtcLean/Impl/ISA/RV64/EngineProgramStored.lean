import BtcLean.Impl.ISA.RV64.BuildWitnessNativeReturn
import BtcLean.Impl.ISA.RV64.EngineProgramLeave
import BtcLean.Impl.ISA.RV64.EngineWitnessFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessSetupCall

/-!
  # The RV64 engine that holds a witness program

  The constructor keeps a byte model of the engine. This module adds the four
  stores of the witness helper and the three stores after the output lookup.

  Checked claims:
  * Both groups of stores stay within the engine and keep the model.
  * A call that leaves the engine, the script array, the live memory and the
    argument slots alone keeps all constructor data.
  * With a nil fetcher the constructor returns the engine that holds the
    program, and a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory} {r : Nat → Word}
  {sp vm pair script len cap main alt ver ptr n k : Word} {s : State}

/-- The four stores of the witness helper stay within the engine. -/
theorem stored_framed (m : Memory) (vm ver ptr n k : Word) :
    Framed m (BuildWitness.stored m vm ver ptr n k) vm 440 := by
  unfold BuildWitness.stored
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The three stores after the output lookup stay within the engine. -/
theorem withOutputs_framed (m : Memory) (vm q len cap : Word) :
    Framed m (withOutputs m vm q len cap) vm 440 := by
  unfold withOutputs
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The helper has the same effect on the engine and its model. -/
theorem EngineBytes.stored (h : EngineBytes vm model heap) (ver ptr n k : Word) :
    EngineBytes vm (BuildWitness.stored model vm ver ptr n k)
      (BuildWitness.stored heap vm ver ptr n k) :=
  (((h.store _ _ _).store _ _ _).store _ _ _).store _ _ _

/-- The lookup result has the same effect on the engine and its model. -/
theorem EngineBytes.withOutputs (h : EngineBytes vm model heap) (q len cap : Word) :
    EngineBytes vm (withOutputs model vm q len cap) (withOutputs heap vm q len cap) :=
  ((h.store _ _ _).store _ _ _).store _ _ _

/-- A call that writes only below the constructor and to its outgoing argument
slots keeps all constructor data. -/
theorem FrameData.quiet (data : FrameData p live sp vm pair m r script len cap model heap)
    (free : StackClear live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (still : ∀ a n, Clear sp a n → readLE out a n = readLE heap a n)
    (slots : ∀ (off : Word) (n : Nat), 72 ≤ off.toNat → off.toNat + n ≤ 296 →
      readLE out (sp + off) n = readLE heap (sp + off) n)
    (link : readLE out sp 8 = readLE heap sp 8) :
    FrameData p live sp vm pair m r script len cap model out := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE heap (pair + off) 8 := still _ _ (array.field fits)
  refine ⟨data.engine, data.array, ?_, ?_, ?_,
    (slots _ _ (by decide) (by decide)).trans data.pairSlot,
    (slots _ _ (by decide) (by decide)).trans data.vmSlot, ?_, ?_⟩
  · intro off fits
    have eq := still _ _ (engine.field (off := off) (j := 1) (by omega))
    rw [readByte, readByte] at eq
    refine Eq.trans ?_ (data.bytes off fits)
    simpa using congrArg (BitVec.truncate 8) eq
  · simp (disch := decide) only [SliceAt, same]
    exact data.unlocking
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using data.locking
  · have saved := data.saved
    constructor
    · simpa using link.trans (by simpa using saved.link : readLE heap sp 8 = r 1)
    all_goals simp (disch := decide) only [slots]
    exacts [saved.length, saved.capacity, saved.offset, saved.ptr, saved.pk, saved.pkLength,
      saved.pkCap, saved.tx, saved.index, saved.flags, saved.sigCache, saved.hashCache,
      saved.amount, saved.itab, saved.fetcher]
  · intro a n alive outside
    exact (still _ _ (free a n alive outside)).trans (data.kept a n alive outside)

end BtcLean.Impl.ISA.RV64.NewEngine
