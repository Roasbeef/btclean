import BtcLean.Impl.ISA.Spend.ConstructorCaller
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagLayout
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagView
import BtcLean.Impl.ISA.X86.EngineWitnessFlagLayout
import BtcLean.Impl.ISA.X86.EngineWitnessFlagView

/-!
  # Both btcd constructors on the same ordinary script pair

  The selected input has a stripped witness header. Each caller
  has the original digest and signature code and the two witness
  methods. Neither path requires the signature or public key to parse.

  Checked claims:
  * For complete scripts and a nonempty ordinary locking script, both
    constructors return a nonnil engine and a nil error.
  * Both callers also contain the mappings needed by the digest path.
  * At both public returns, the entire consensus word and the same
    stripped body can be read through the returned engine pointer.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Tokenizer (word)
open RV64.EngineWitness (Segment old live window)

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig pk : List UInt8} {rv : Btcd.RiscV.State} {x : X86.State}

/-- Both NewEngine calls retired their real return instruction using the
two represented callers, with identical inputs and consensus flags. -/
structure Returned (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (input : TxIn) (sig pk : List UInt8) (rv : Btcd.RiscV.State) (x : X86.State) : Prop where
  /-- The RV64 caller includes the transaction, scripts and helpers. -/
  rvCaller : ConstructorCaller mr body i input sig pk RV64.EngineWitness.WithWitness.segments
  /-- The x86-64 caller includes the same transaction and scripts. -/
  xCaller : ConstructorCaller mx body i input sig pk X86.EngineWitness.WithWitness.segments
  /-- The RV64 path reaches the checked successful return. -/
  rvPath : RV64.EngineWitness.WithWitness.Constructed mr flags i sig pk rv
  /-- The x86-64 path reaches the checked successful return. -/
  xPath : X86.EngineWitness.WithWitness.Constructed mx flags i sig pk x

/-- The same callers install both linked digest layouts for the original
scripts and selected input, including the comparison and CHECKSIG code. -/
theorem Returned.digestImages (run : Returned mr mx flags body i input sig pk rv x) :
    Segment.Installed mr
      (RV64.EngineWitness.DigestLayout.parts i body.inputs.val.length sig pk) ∧
    Segment.Installed mx
      (X86.EngineWitness.DigestLayout.parts i body.inputs.val.length sig pk) := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).2.1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).2.1
  exact ⟨ri, xi⟩

/-- For any two represented callers with complete ordinary scripts
and the stripped transaction, both targets finish the constructor. -/
theorem construct
    (r : ConstructorCaller mr body i input sig pk RV64.EngineWitness.WithWitness.segments)
    (g : ConstructorCaller mx body i input sig pk X86.EngineWitness.WithWitness.segments)
    (first : Parses sig) (second : Parses pk) (nonempty : word pk.length ≠ 0)
    (ordinary : isPayToScriptHash pk = false) (absent : witnessProgram? pk = none)
    (combo : flags.witness = true → flags.p2sh = true) :
    ∃ rv x, Returned mr mx flags body i input sig pk rv x := by
  have valid := r.loader.valid
  have fit := r.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have small := r.loader.sigSmall
  have short := r.loader.pkSmall
  have ri := RV64.EngineWitness.WithWitness.installed valid fit small short r.installed
  have xi := X86.EngineWitness.WithWitness.installed valid fit small short g.installed
  have allowed := fun on => And.intro (combo on) (rfl : (0 : Nat) = 0)
  obtain ⟨rv, rvPath⟩ := RV64.EngineWitness.WithWitness.construct
    (r.loader.complete.witnessCaller ri.2.2) valid fit first second small short
    nonempty ordinary absent allowed
  obtain ⟨x, xPath⟩ := X86.EngineWitness.WithWitness.construct
    (g.loader.complete.witnessCaller xi.2.2) valid fit first second small short
    nonempty ordinary absent allowed
  exact ⟨rv, x, r, g, rvPath, xPath⟩

/-- Each public interface exposes a nonnil engine, a nil error and the
original consensus flags and selected input through the engine pointer.
All live caller regions outside the frame retain their initial bytes. -/
def Observed (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rv.regs 10 ≠ 0 ∧ x.regs 0 ≠ 0 ∧
  rv.regs 11 = 0 ∧ rv.regs 12 = 0 ∧ x.regs 3 = 0 ∧ x.regs 1 = 0 ∧
  readLE rv.mem (rv.regs 10) 4 = btcdFlagArgument flags ∧
  readLE x.mem (x.regs 0) 4 = btcdFlagArgument flags ∧
  readLE rv.mem (rv.regs 10 + 72) 8 = word i ∧ readLE x.mem (x.regs 0 + 72) 8 = word i ∧
  TxFixture.BodyAt rv.mem (rv.regs 10 + 8) i body ∧ TxFixture.BodyAt x.mem (x.regs 0 + 8) i body ∧
  Core.Heap.Preserved live old 296 mr rv.mem ∧ Core.Heap.Preserved live old 296 mx x.mem

/-- Reading the fields of the actual returned objects on both targets
recovers the caller's selected input, stripped transaction and flags. -/
theorem Returned.observed (run : Returned mr mx flags body i input sig pk rv x) :
    Observed mr mx flags body i rv x := by
  have g := run.xCaller.loader
  have xi := X86.EngineWitness.WithWitness.installed g.valid (g.bounds.inputs.trans (by decide))
    g.sigSmall g.pkSmall run.xCaller.installed
  obtain ⟨pc, _, _, vm, ne, err, data, keep⟩ := run.rvPath.observed
  obtain ⟨link, _, _, _, _, _, _, ptr, nz, nil, out, held⟩ := run.xPath.observed xi.2.2
  have r := run.rvPath.view
  have xView := run.xPath.view
  refine ⟨pc, link, ne, nz, err, data, nil, out, ?_⟩
  rw [vm, ptr]
  exact ⟨r.argument, xView.argument, r.index, xView.index,
    run.rvCaller.embedded r (RV64.EngineWitness.KeyHash.transactionKept keep),
    run.xCaller.embedded xView (X86.EngineWitness.KeyHash.transactionKept held), keep, held⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
