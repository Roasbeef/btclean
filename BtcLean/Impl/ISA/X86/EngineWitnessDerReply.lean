import BtcLean.Impl.ISA.X86.EngineWitnessDerBox
import BtcLean.Impl.ISA.Spend.DerEffect
import BtcLean.Impl.ISA.X86.EngineWitnessRouteCode
import BtcLean.Impl.ISA.X86.EngineResponderPositive

/-!
  # The x86-64 reply to a malformed DER conversion

  The service uses the existing bytewise conversion responder. It can
  also spill both arguments and use the entire private stack area.
  The reply exposes its heap copy, link and reads at the actual call.

  Checked claims:
  * The service sees the pinned helper and a 24-byte error type.
  * The conversion result carries all three caller-supplied fields.
  * Every read outside the heap copy, two spills and scratch is preserved.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open DerFailure
open RV64.EngineWitness (low prior copyError copyRead copySpace Before)
open RV64.EngineWitness (destination)

variable {fault : DerFailure} {c back : State} {scratch : Memory}

/-- The external step is the existing conversion response, followed by
the two argument spills and arbitrary private stack contents. -/
def derService (scratch : Memory) (c : State) : Option State :=
  (respond c).map fun raw =>
    {raw with mem := effect (c.regs 4) (c.regs 0) (c.regs 3) scratch raw.mem}

/-- The caller reaches the mapped service with readable arguments.
The converted object and the service's writes occupy disjoint ranges. -/
structure DerReply (fault : DerFailure) (scratch : Memory) (z c back : State) : Prop where
  /-- The checked call supplies the concrete descriptor and object. -/
  box : DerBoxCall fault z c
  /-- The entry point belongs to the mapped conversion helper. -/
  code : Loaded live old c.mem btcdAMD64ConvTBase btcdAMD64ConvT
    (UserSpan permissions.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
  /-- The actual descriptor supplies the converted size. -/
  size : UserSpan permissions.readable (c.regs 0) 8 ∧ readLE c.mem (c.regs 0) 8 = 24
  /-- The guard is readable from the actual thread pointer. -/
  guard : c.regs 14 = 0x6000 ∧ UserSpan permissions.readable (c.regs 14 + 16) 8 ∧
    readLE c.mem (c.regs 14 + 16) 8 = 0x7000
  /-- The callee may use every private byte and the two argument slots. -/
  writable : UserSpan permissions.writable 0x7000 (stackSize derSlot) ∧
    UserSpan permissions.writable (derSlot + 8) 16 ∧ UserSpan permissions.writable (window 5) 24
  /-- The linked CALL left a readable return address. -/
  link : UserSpan permissions.readable (c.regs 4) 8
  /-- The response follows the explicit conversion and spill model. -/
  service : derService scratch c = some back
  /-- The service uses the existing ABI with its other registers poisoned. -/
  result : back = resume c (window 5) (effect derSlot (c.regs 0) (c.regs 3) scratch
    (copyError c.mem (c.regs 3) (window 5)))
  /-- The bytes returned to the caller still encode the original error. -/
  copied : Copies (prior 5) (fun x => x.toNat < 2 ^ 47 ∧ permissions.readable x)
    c.mem back.mem (c.regs 4) (c.regs 3) (window 5)

/-- The live encoding frame fixes the checked runtime response and the
preserved caller bytes for every permitted scratch choice. -/
theorem DerBoxCall.replyWithFrame (box : DerBoxCall fault z c)
    (run : DerErrorEntry u z fault) (entry : EncodingReturnFrame m t u method)
    (drop : DropImages permissions live old m) (route : RouteCode m) (scratch : Memory) :
    ∃ back, DerReply fault scratch z c back := by
  have kept := run.kept.trans box.kept
  have fromStart := entry.kept.trans kept
  have g : c.regs 14 = 0x6000 :=
    box.thread.2.1.trans (run.thread.1.trans entry.state.g)
  have target : c.regs 0 = btcdAMD64ScriptErrorTypeBase := box.descriptor
  have small : Before (prior 5) 5 := fun _ h => h
  have ok := EngineWitness.allocate (n := 24) small (by decide) (by decide)
  let heap := copyError c.mem (c.regs 3) (window 5)
  have raw : respond c = some (resume c (window 5) heap) := by
    simp only [respond, box.pc, box.descriptor, box.stack]
    rfl
  refine ⟨resume c (window 5) (effect derSlot (c.regs 0) (c.regs 3) scratch heap),
    box, drop.convert.after fromStart, ?_, ?_,
    ⟨writable (by decide) (by decide), writable (by decide) (by decide), ok.2.1⟩,
    by rw [box.stack]; exact readable (by decide), ?_, rfl, ?_⟩
  · rw [target]
    exact ⟨readable (by decide), (route.after fromStart).info.size⟩
  · rw [g]
    exact ⟨rfl, readable (by decide),
      (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans entry.guard⟩
  · rw [derService, raw]
    simp only [Option.map_some, box.stack]
    rfl
  rw [box.stack]
  obtain ⟨⟨nz, read, fresh⟩, aligned, sep⟩ := copySpace derSlot
  have copied : Copies (prior 5) (fun x => x.toNat < 2 ^ 47 ∧ permissions.readable x)
      c.mem heap derSlot (c.regs 3) (window 5) :=
    ⟨⟨nz, readUser read, fresh⟩, aligned, sep, fun off fit => copyRead _ _ _ off 8 fit⟩
  dsimp only [resume]
  exact copies_effect copied (c.regs 0) scratch (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))

/-- The runtime responder copies the three received words to a fresh
allocation and may use its private stack for arbitrary scratch. -/
theorem DerBoxCall.reply (box : DerBoxCall fault z c)
    (run : DerErrorEntry u z fault) (entry : EncodingRequest m flags i signature key t u method)
    (drop : DropImages permissions live old m) (route : RouteCode m) (scratch : Memory) :
    ∃ back, DerReply fault scratch z c back := by
  exact box.replyWithFrame run entry.returnFrame drop route scratch

/-- The converted object has the selected code and string header. -/
theorem DerReply.fields (reply : DerReply fault scratch z c back) :
    ErrorAt back.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2 :=
  reply.copied.fields reply.box.fields.2

/-- The response preserves every read outside the four write ranges. -/
theorem DerReply.read (reply : DerReply fault scratch z c back) (addr : Word) (n : Nat)
    (stack : DisjointRead 0x7000 (stackSize derSlot) addr n)
    (first : DisjointRead (derSlot + 8) 8 addr n)
    (second : DisjointRead (derSlot + 16) 8 addr n)
    (object : DisjointRead (window 5) 24 addr n) :
    readLE back.mem addr n = readLE c.mem addr n := by
  rw [reply.result]
  dsimp only [resume]
  rw [effect_read _ _ _ _ _ stack first second, copy_frame _ _ _ _ _ object]

/-- The caller's protected reads survive the entire runtime step. -/
theorem DerReply.kept (reply : DerReply fault scratch z c back) :
    Core.Heap.Preserved live old 296 c.mem back.mem := by
  have small : Before live 5 := fun _ h => lt_of_lt_of_le h.1 (by decide)
  have space := small.allocate (n := 24) (by decide) (by decide)
  intro addr n held gap
  exact reply.read addr n (outside (by decide) (by decide) held gap)
    (outside (by decide) (by decide) held gap) (outside (by decide) (by decide) held gap)
    (space.apart held)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
