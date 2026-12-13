import BtcLean.Impl.ISA.RV64.WitnessResume

/-!
  # A successful RV64 IsWitnessProgram call

  VerifyScript starts the helper with an unallocated vector.
  A matching script carries the bytes and version returned by the
  independent witness parser. Only operator new needs a response.

  Checked claims:
  * The linked helper returns one and publishes the parsed version
    and the exact program bytes in fresh storage.
  * The caller recovers the saved registers and all live reads
    outside the frame and the two outputs.
  * The trace exposes the one allocation, its linked target and
    the exact length requested.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

open Eval.Numeric (ViaNew)

variable {live : Word → Prop} {k : Nat} {program : List UInt8}
  {response : State → Option State}

/-- The caller receives a true result, both parsed outputs, ownership
of the new program vector and its preserved live memory. -/
def Matched (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (sp dst : Word) (k : Nat) (program : List UInt8) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
    (readLE t.mem (r 11) 4).truncate 32 = (word k).truncate 32 ∧
    Heap.Fresh live p.readable p.writable 0 0 dst program.length ∧
    Output.Holds t.mem (r 12) dst (dst + word program.length) program ∧
    ∀ a n, Span live a n → DisjointRead sp 96 a n → DisjointRead (r 11) 4 a n →
      DisjointRead (r 12) 24 a n → readLE t.mem a n = readLE m a n

/-- With an unallocated vector and a successful allocation contract,
a matching script returns one with the version and program from the
independent witness parser, preserving the caller outside the outputs. -/
theorem returns_some {bias : Word}
    (env : Inputs p live m (bias + coreRV64IsWitnessProgramBase) sp guard data stop r bytes)
    (ok : BtcLean.Script.witnessProgram? bytes = some (k, program))
    (runtime : Runtime p live response (bias + coreRV64IsWitnessProgramBase) sp
      ⟨bias + coreRV64IsWitnessProgramBase, r, m⟩) :
    let base := bias + coreRV64IsWitnessProgramBase
    ∃ before out dst, ViaNew p live response (bias + TokenizerImages.coreRV64OperatorNewBase)
        (base + 248) sp
        (word program.length) dst ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before out ∧
      Matched p live r m sp dst k program out := by
  intro base
  rw [← newAddress bias]
  obtain ⟨call, path, pc, link, length, pending, writes⟩ := reachNew env ok
  obtain ⟨image, access, stack, sep⟩ := env.alloc
  rw [← pc] at image access stack sep
  have target := writes.mapped stack sep image
  obtain ⟨_, _, low, high, _⟩ := range ok
  obtain ⟨back, answer, reply, fresh⟩ :=
    runtime call program.length path pc target access pending.1.1 env.dest.frame.2.2.1
      link length low high
  obtain ⟨before, out, run, ret, step, dest, restored, yes, contents, keep⟩ :=
    resume env ok pending writes link reply fresh
  refine ⟨before, out, back.regs 10,
    ⟨call, back, path, pc, target, access, pending.1.1, link, length, answer, reply, rfl, run⟩,
    ret, step, dest, restored, yes, ?_, fresh, contents, ?_⟩
  · rw [keep _ _ env.version.2.1 env.empty.2, reply.2.2.read env.version.2.1]
    exact writes.version env.version.2.2.2
  · intro a n hold frame version vec
    rw [keep _ _ hold vec, reply.2.2.read hold, writes.read frame version]

end BtcLean.Impl.ISA.RV64.Verify.Witness
