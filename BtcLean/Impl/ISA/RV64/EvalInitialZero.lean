import BtcLean.Impl.ISA.RV64.EvalCopyBegin
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceCurrent

/-!
  # The first empty signature slot in RV64 EvalScript

  OP_0 allocates a slot but leaves its payload and the reader null.
  The next key push will allocate its own reader buffer.

  Checked claims:
  * At the next token the linked loop owns exactly one empty slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor array a : Word} {r regs : Nat → Word}
  {m : Memory} {s : State} {count : Nat} {op : UInt8} {tail : List UInt8}

/-- At the loop head the first occupied slot stores three null
pointers. Only the outer array is allocated. -/
structure AfterZero (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (r : Nat → Word) (m : Memory) (array cursor : Word) (s : State) : Prop where
  /-- The next token starts at the saved loop entry. -/
  pc : s.pc = base + 372
  /-- The position advanced once and the stack register is live. -/
  regs : Registers r sp stop 1 s.regs
  /-- The caller frame and prior reads are preserved. -/
  frame : Stable p live base sp guard canary r m s.mem
  /-- The occupied slot consumes the entire allocation. -/
  alloc : StackMove.Allocation live p array
  /-- The header refers to one slot. -/
  header : Output.Header s.mem (r 10) array (array + 24) (array + 24)
  /-- The signature has neither data nor a backing allocation. -/
  empty : Output.Header s.mem array 0 0 0
  /-- The temporary vector starts empty too. -/
  reader : Output.Header s.mem (sp + 312) 0 0 0
  /-- The next cursor is the byte after OP_0. -/
  cur : readLE s.mem (sp + 208) 8 = cursor
  /-- All loaded executable bytes survive. -/
  images : Images p live m s.mem

/-- With a nonempty suffix the real copy helper returns to the loop
after allocating only the one-element array for the empty signature. -/
theorem beginZero
    (setup : Setup p live m r bias fn sp guard canary data stop (0 :: op :: tail))
    (runtime : StackCopy.Runtime p live response (bias + coreRV64EvalScriptBase + -0x4b752)
      (sp + -112) ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array s, Eval.Copy.ViaCopy p live response base sp array ⟨base, r, m⟩ s ∧
      AfterZero p live base sp guard canary stop r m array (data + 1) s := by
  obtain ⟨s, array, run, alloc, empty, header, prior, wait, mask, saved, exit⟩ :=
    Eval.Copy.beginSuffix setup.prog setup.copy setup.off setup.small runtime
  obtain ⟨pc, args, ver, index, active, last, refs, depth, count, policy, cur,
    reader, alt, endAlt⟩ := wait
  refine ⟨array, s, run, pc, ⟨args, ver, index, active, last⟩,
    ⟨refs, depth, count, ⟨_, _, setup.prog.storage, by have := setup.small; omega, mask⟩,
      policy.trans setup.off, alt, endAlt, prior,
      exit.check, saved, exit.saved, exit.kept⟩,
    alloc, header, empty, reader, cur, ?_⟩
  intro a code image ex span
  exact Numeric.ViaNew.mapped run image ex span

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
