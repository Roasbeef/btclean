import BtcLean.Impl.ISA.RV64.EvalPayloadFullCall

/-!
  # The linked growth calls for a full RV64 stack

  The helper protects the old array through both allocation calls
  and the optional bulk copy. After moving the headers, it releases
  the old storage and returns to the interpreter.

  Checked claims:
  * The return follows two allocations, the actual copy path and a
    release of the original allocation.
  * Every protected executable span survives these calls.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Full

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)
open Spare (Held Ready)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp guard canary old array buf ptr a : Word} {m heap out : Memory}
  {s t u v : State} {r regs rs : Nat → Word} {d n k cap : Nat} {bytes : List UInt8}
  {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

/-- The same responder supplies the reached array, payload and release
calls. The memmove stub and response are needed for longer pushes only. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn old buf : Word) (d n : Nat) (r : Nat → Word) (m : Memory) : Prop :=
  let base := bias + coreRV64EvalScriptBase
  let sp := r 2 + -112
  StackCopy.GrowthBulk p live response bias fn sp old d n m ∧
  ∀ regs, CheckedTrace p ⟨base + 400, r, m⟩ ⟨base + -0x4b752, regs, m⟩ →
    Called base r regs old d →
    let entry := base + -0x4b752
    StackCopy.GrowRuntime p (beforeMove live old d) response entry sp d ⟨entry, regs, m⟩ ∧
    StackCopy.GrowDataRuntime p live response entry sp old d n ⟨entry, regs, m⟩ ∧
    StackCopy.GrowRelease p live response entry fn sp old buf d n ⟨entry, regs, m⟩

/-- The trace from helper entry includes the old array release and
the checked jalr returning to the interpreter. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp old array buf ptr : Word) (d n : Nat) (s t : State) : Prop :=
  ∃ moved back last,
    StackCopy.ToRelease p live response (base + -0x4b752) fn (sp + -112) old array buf ptr
      d n s moved ∧
    StackCopy.ViaRelease p (afterMove live array ptr d n) response (base + -0x4b752)
      (sp + -112) old d moved back ∧
    CheckedTrace p back last ∧ (∃ width, fetch last = some (.jalr 0 1 0, width)) ∧
    CheckedStep p last t

/-- The live code bytes remain mapped through every helper step,
including the copy, release and actual return. -/
theorem Calls.mapped {code : Array (BitVec 8)}
    (run : Calls p live response base fn sp old array buf ptr d n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, ⟨_, copied, ⟨_, alloc, data⟩, move, trace, _⟩,
    ⟨_, request, _, resume⟩, tail, _, step⟩ := run
  have first := StackCopy.beforeMove_prior (old := old) (count := d) span
  have both : Span (bothArrays live old array d) a code.size :=
    first.mono (fun _ h => .inl h)
  have before := data.mapped (alloc.mapped image ex first) ex both
  have kept : Text.Mapped a code copied.mem := by
    unfold StackCopy.ViaCopy at move
    split at move
    · exact move.mapped before ex.2
    obtain ⟨_, path, _, _, _, _, _, _, saved, _⟩ := move
    exact saved.2.2.mapped both (path.mapped before ex.2)
  have prior := request.1.mapped (trace.mapped kept ex.2) ex.2
  exact CheckedTrace.mapped (tail.tail step)
    (resume.2.2.mapped (StackCopy.afterMove_prior span) prior) ex.2

/-- The linked full-vector call grows the backing array, copies the
payload and releases just the old headers. The source can have excess
capacity, which does not contribute to the allocated payload size. -/
theorem Layout.insert
    (env : Layout p live m (bias + coreRV64EvalScriptBase) guard canary r old buf d cap bytes)
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase + 400, r, m⟩
      ⟨bias + coreRV64EvalScriptBase + -0x4b752, regs, m⟩)
    (site : Called (bias + coreRV64EvalScriptBase) r regs old d)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (runtime : Runtime p live response bias fn old buf d bytes.length r m) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array ptr t,
      Calls p live response base fn (r 2) old array buf ptr d bytes.length
        ⟨base + -0x4b752, regs, m⟩ t ∧
      Heap.Fresh (beforeMove live old d) p.readable p.writable 0 0 array (48 * d) ∧
      Heap.Fresh (bothArrays live old array d) p.readable p.writable 0 0 ptr bytes.length ∧
      Span (fun x => ¬afterMove live array ptr d bytes.length x) old (24 * d) ∧
      StackCopy.Grown live regs (r 2 + -112) old array ptr d m bytes t := by
  have setup := env.inputs site
  obtain ⟨header, data, release⟩ := runtime.2 regs path site
  have src : Span live buf bytes.length := by
    simpa using env.source.field 0 bytes.length (by simpa using env.fits)
  have payload : Output.Holds m (regs 12) buf (buf + word cap) bytes := by
    rw [site.2.2.2.1]
    exact env.reader
  rw [(copyTarget bias).1] at setup header data release
  obtain ⟨array, ptr, moved, back, before, block, fresh, free, via, last, t,
    trace, ret, step, grown⟩ :=
    StackCopy.returns_growth setup payload src env.readable
      (Output.narrow env.low.flip env.fits).flip pos bound header data runtime.1 release
  refine ⟨array, ptr, t, ⟨moved, back, last, ?_, ?_, trace, ret, step⟩, block, fresh,
    free, grown⟩
  · rw [(copyTarget bias).1]
    exact before
  · rw [(copyTarget bias).1]
    exact via

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
