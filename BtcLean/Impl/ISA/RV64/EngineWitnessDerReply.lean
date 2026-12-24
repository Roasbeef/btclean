import BtcLean.Impl.ISA.RV64.EngineWitnessDerBox
import BtcLean.Impl.ISA.Spend.DerEffect
import BtcLean.Impl.ISA.RV64.EngineWitnessRouteCode
import BtcLean.Impl.ISA.RV64.EngineResponderPositive

/-!
  # The RV64 reply to a malformed DER conversion

  The service uses the existing bytewise conversion responder. It can
  also spill both arguments and use the entire private stack area.
  The reply exposes its heap copy, link and reads at the actual call.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * The service sees the pinned helper and a 24-byte error type.
  * The conversion result carries all three caller-supplied fields.
  * Every read outside the heap copy, two spills and scratch is preserved.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open DerFailure
open RV64.EngineWitness (low)

variable {fault : DerFailure} {c back : State} {scratch : Memory}

/-- The external step is the existing conversion response, followed by
the two argument spills and arbitrary private stack contents. -/
def derService (scratch : Memory) (c : State) : Option State :=
  (respond c).map fun raw =>
    {raw with mem := effect (c.regs 2) (c.regs 10) (c.regs 11) scratch raw.mem}

/-- The caller reaches the mapped service with readable arguments.
The converted object and the service's writes occupy disjoint ranges. -/
structure DerReply (fault : DerFailure) (scratch : Memory) (z c back : State) : Prop where
  /-- The checked call supplies the concrete descriptor and object. -/
  box : DerBoxCall fault z c
  /-- The entry point belongs to the mapped conversion helper. -/
  code : Loaded live old c.mem btcdRV64ConvTBase btcdRV64ConvT
    (TextAccess permissions btcdRV64ConvTBase btcdRV64ConvT.size)
  /-- The actual descriptor supplies the converted size. -/
  size : Span permissions.readable (c.regs 10) 8 ∧ readLE c.mem (c.regs 10) 8 = 24
  /-- The guard is readable from the actual thread pointer. -/
  guard : c.regs 27 = 0x6000 ∧ Span permissions.readable (c.regs 27 + 16) 8 ∧
    readLE c.mem (c.regs 27 + 16) 8 = 0x7000
  /-- The callee may use every private byte and the two argument slots. -/
  writable : Span permissions.writable 0x7000 (stackSize derSlot) ∧
    Span permissions.writable (derSlot + 8) 16 ∧ Span permissions.writable (window 5) 24
  /-- The response follows the explicit conversion and spill model. -/
  service : derService scratch c = some back
  /-- The service uses the existing ABI with its other registers poisoned. -/
  result : back = resume c (window 5) (effect derSlot (c.regs 10) (c.regs 11) scratch
    (copyError c.mem (c.regs 11) (window 5)))
  /-- The bytes returned to the caller still encode the original error. -/
  copied : Copies (prior 5) permissions.readable
    c.mem back.mem (c.regs 2) (c.regs 11) (window 5)

/-- The conversion service copies the reached descriptor and error
words while preserving the caller outside its private scratch. -/
theorem DerBoxCall.replyWithFrame (box : DerBoxCall fault z c)
    (run : DerErrorEntry u z fault)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (drop : DropImages permissions live old m) (route : RouteCode m) (scratch : Memory) :
    ∃ back, DerReply fault scratch z c back := by
  have kept := run.kept.trans box.kept
  have fromStart := entry.kept.trans kept
  have g : c.regs 27 = 0x6000 :=
    box.thread.trans run.thread
  have target : c.regs 10 = btcdRV64ScriptErrorTypeBase := box.descriptor
  have small : Before (prior 5) 5 := fun _ h => h
  have ok := small.allocate (n := 24) (by decide) (by decide)
  let heap := copyError c.mem (c.regs 11) (window 5)
  have raw : respond c = some (resume c (window 5) heap) := by
    simp only [respond, box.pc, box.descriptor, box.stack]
    rfl
  refine ⟨resume c (window 5) (effect derSlot (c.regs 10) (c.regs 11) scratch heap),
    box, drop.convert.after fromStart, ?_, ?_,
    ⟨writable (by decide) (by decide), writable (by decide) (by decide), ok.2.1⟩,
    ?_, rfl, ?_⟩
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
  have copied : Copies (prior 5) permissions.readable
      c.mem heap derSlot (c.regs 11) (window 5) :=
    ⟨⟨nz, read, fresh⟩, aligned, sep, fun off fit => copyRead _ _ _ off 8 fit⟩
  dsimp only [resume]
  exact copies_effect copied (c.regs 10) scratch (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))

/-- The runtime responder copies the three received words to a fresh
allocation and may use its private stack for arbitrary scratch. -/
theorem DerBoxCall.reply (box : DerBoxCall fault z c)
    (run : DerErrorEntry u z fault) (entry : EncodingRequest m flags i signature key t u method)
    (drop : DropImages permissions live old m) (route : RouteCode m) (scratch : Memory) :
    ∃ back, DerReply fault scratch z c back :=
  box.replyWithFrame run entry.signatureFrame drop route scratch

/-- The converted object has the selected code and string header. -/
theorem DerReply.fields (reply : DerReply fault scratch z c back) :
    ErrorAt back.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2 :=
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

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
