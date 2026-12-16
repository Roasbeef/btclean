import SailExecuteKeyLift
import SailExecuteKeyPaired

/-!
  # Reusing the same checked state at OP_HASH160

  The Sail execution uses narrower read and fetch sets than the
  existing P2PKH caller. Enlarging these sets preserves all of the
  reached instructions, objects, pointers and response frames.

  Checked claims:
  * The conversion, stack items and opcode read survive wider permissions.
  * The paired caller supplies the existing checked HashRunAt at the
    very same handler state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live respond permissions)
open PushFixture (ram ordinary)
open Execute (PushItem AtHash ViaConversion)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The certified instruction family and ordinary RAM restrict only
accesses that the checked caller already permits. -/
theorem allowed : policy.Within permissions :=
  ⟨(images_within ram DupImages).1, within.2⟩

private theorem transfer {protect : Word → Prop} {link code ptr len : Word}
    (via : ViaConversion policy protect respond link code ptr len s t) :
    ViaConversion permissions protect respond link code ptr len s t := by
  obtain ⟨call, back, before, addr, mapped, ex, pc, ty, read, fields, ret, abi,
    ⟨⟨nz, access, fresh⟩, rest⟩, tail⟩ := via
  exact ⟨call, back, before.mono allowed, addr, mapped, ⟨ex.1, ex.2.mono allowed.1⟩,
    pc, ty, read.mono allowed.2.1, fields, ret, abi,
    ⟨⟨nz, access.mono allowed.2.1, fresh⟩, rest⟩, tail.mono allowed⟩

private theorem item {main data : Word} {d pos cap : Nat} {heap : Memory}
    (saved : PushItem policy live m old main data d pos cap signature heap) :
    PushItem permissions live m old main data d pos cap signature heap := by
  obtain ⟨header, payload, active⟩ := saved
  refine ⟨header, payload, ?_⟩
  intro pos
  have h := active pos
  exact ⟨h.access.mono allowed.2.1, h.backing, h.outside, h.limit, h.contents⟩

private theorem atHandler {vm main ra g data index : Word} {pos cap d ordinal count : Nat}
    (post : AtHash policy live m old vm main ra g data index pk pos cap d ordinal count t w) :
    AtHash permissions live m old vm main ra g data index pk pos cap d ordinal count t w := by
  refine ⟨?_, post.call, post.links, post.calls, post.fields, post.control, post.input,
    post.current, post.opcode, post.charged, post.header, post.previous, post.kept⟩
  obtain ⟨z, ⟨a, b, c, path, call, pre, pc, step, ret, tail, read, result⟩,
    trace, memory⟩ := post.path
  exact ⟨z, ⟨a, b, c, path.mono allowed, call, pre.mono allowed, pc, liftStep allowed step,
    ret, tail.mono allowed, read, result⟩, trace.mono allowed, memory⟩

/-- The original checked OP_HASH160 caller and the paired caller
have exactly the same reached handler, input bytes and machine state. -/
theorem Paired.client (path : Paired m i sig h signature key w) :
    EngineWitness.KeyHash.HashRunAt m i sig h signature key w := by
  obtain ⟨s, u, t, built, run, _⟩ := path
  obtain ⟨sigItem, keyItem, copy, control⟩ := run.items
  obtain ⟨⟨via, first, before, trace, ready, _⟩, step, post⟩ := run
  exact ⟨s, u, t, liftReturn within (execute_returned built.1), transfer via, first,
    fun j hj => item (before j hj), trace.mono allowed, ready, step.mono allowed,
    atHandler post, item sigItem, item keyItem, item copy, control, post.call.1,
    post.call.2.1, post.opcode, post.charged⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.allowed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
