import RattleZeroPushCycles
import RattleOpcodeStep

/-!
  # The empty CHECKSIG branch and the public Go return

  Checked claims:
  * Both enclosing returns forward the nil error to Step in the same 68-cycle run.
  * The linked Execute path tests the false item and returns ErrEvalFalse.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {op : UInt8} {m left right : Memory} {i count : Nat} {sig hash : List UInt8}
  {key : BtcLean.Script.Token} {s z a : State} {flags : BtcLean.Script.Flags}

/-- Both successful pops, the direct key check, the false result
and both checked returns to Step occur on the same path as the
final Execute return. The processor runs share that path's endpoints. -/
def ZeroPushExecution (m : Memory) (flags : Script.Flags) (i : Nat) (sig hash : List UInt8)
    (op : UInt8) (key : Script.Token) (a out : State) (verdict : Bool) : Prop :=
  ∃ u t e f last, CheckSigPopped m sig ⟨op, []⟩ key a u ∧
    ZeroEncodingCall sig op key a u t ∧ EncodingReturned permissions (checkFrame + 240) t e ∧
    SigStep m i sig hash a e f last
      (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
    ParseErrorObserved m last out verdict ∧ ZeroPushRequest sig op key u t ∧
    Runs false t e 16 ∧ EmptyCycles a u f ∧
    Runs false f last 6 ∧ Runs false { u with flags := .unknown } last 68

/-- After a matching public-key hash, an empty signature fails with ErrEvalFalse
at the original Execute caller without consulting a signature parser. -/
theorem zero_push_execute
    (check : ReachedCheckSig m sig hash ⟨op, []⟩ key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (push : Spend.ZeroSignaturePush sig op key)
    (ok : RV64.EngineWitness.Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ out, ZeroPushExecution m flags i sig hash op key a out false ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  have seq : KeyHashPushes sig [⟨op, []⟩, key] := .inr ⟨op, key, rfl, push⟩
  obtain ⟨src, _⟩ := installedInputsForPushes seq size ok
  obtain ⟨u, pops, view⟩ := check.popAndView seen src
  obtain ⟨_, _, _, _, _, _, active⟩ := call.1
  have setup := (DigestLayout.setupIn ok).after active.kept
  obtain ⟨t, e, f, entry, back, orig, stored, request, answer, cycles⟩ :=
    zero_push_handler push pops call check.loaded setup view.witness view.argument view.taproot
  have fixed : SigConstructor m (registers flags i (Script.payToPubKeyHashScript hash)) sig a.mem :=
    ⟨s, start, check.fixed, check.reset⟩
  obtain ⟨_, _, last, _, outer, rfl, step⟩ := false_item_step orig stored call size fixed ok
  obtain ⟨before, out, path, decode, ret, final⟩ :=
    step.rejectForPushes (btcdFlagArgument_clean flags).2 ok seq size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := id final
  exact ⟨out, ⟨u, t, e, f, last, pops, entry, back, step,
    ⟨before, path, decode, ret, final, verdict⟩, request, answer, cycles, outer,
    Runs.append cycles.1 outer⟩,
    final.1, verdict⟩

#assert_axioms zero_push_execute

end BtcLean.Impl.ISA.X86.Rattle
