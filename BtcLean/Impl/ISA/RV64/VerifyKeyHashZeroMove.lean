import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertReach
import BtcLean.Impl.ISA.RV64.VerifyScriptImage

/-!
  # Zero-count memmove in the RV64 script builder

  Appending at the end of a prevector leaves an empty suffix to shift.
  The library stub still runs. The existing byte-copy service models
  this case without a new exception to the nonempty copy contract.

  Checked claims:
  * The checked stub uses the installed memmove slot.
  * The zero-count reply preserves all memory and nonvolatile registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable {link top src dst : Word}

/-- The zero-count call still has an aligned stack, valid source and
destination, and the actual even return link. No data is read or written. -/
def ZeroMove (link top src dst : Word) (s t : State) : Prop :=
  ∃ a, CheckedTrace permissions s a ∧ a.pc = 0x5300 ∧
    a.regs 1 = link ∧ link &&& ~~~1 = link ∧ a.regs 2 = top ∧ top.toNat % 16 = 0 ∧
    a.regs 11 = src ∧ a.regs 10 = dst ∧ a.regs 12 = 0 ∧
    DataAccess permissions.readable src 1 ∧ DataAccess permissions.writable dst 1 ∧
    respond a = some t ∧ Memmove.Moved (fun _ => True) 0 a t ∧ t.mem = a.mem

/-- Any number of checked instructions may precede the zero-count call. -/
theorem ZeroMove.prepend (call : ZeroMove link top src dst u t)
    (path : CheckedTrace permissions s u) : ZeroMove link top src dst s t := by
  obtain ⟨a, step, rest⟩ := call
  exact ⟨a, path.trans step, rest⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked stub and resolved jump slot remain available throughout
checked execution in the installed interpreter image. -/
theorem ScriptImage.move {script : List UInt8} (h : ScriptImage script m)
    (small : script.length ≤ 10000) : Memmove.Resolved permissions 0 0x5300 m :=
  ⟨h.mapped small (imageIndex coreRV64MemmovePLTBase) rfl (by decide),
    executable .memmove (by decide), access (by decide),
    h.field (base := coreRV64MemmoveSlot) small rfl (by decide), by decide⟩

/-- The P2PKH image supplies the same resolved copy service. -/
theorem ImageAt.move (h : ImageAt hash m) (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 m :=
  h.toScript.move (keyHashSmall size)

omit supplied in
/-- The linked stub dispatches to the existing copy service. At count
zero its concrete response returns the destination and leaves memory and
the saved registers unchanged. -/
theorem zeroMove (loaded : Memmove.Resolved permissions 0 0x5300 s.mem)
    (pc : s.pc = coreRV64MemmovePLTBase) (ra : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = top) (aligned : top.toNat % 16 = 0)
    (source : s.regs 11 = src) (dest : s.regs 10 = dst) (zero : s.regs 12 = 0)
    (read : DataAccess permissions.readable src 1)
    (write : DataAccess permissions.writable dst 1) :
    ∃ t, ZeroMove link top src dst s t ∧ t.pc = link ∧ t.mem = s.mem ∧
      ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] →
        t.regs j = s.regs j := by
  obtain ⟨image, ex, slot, target, bit⟩ := loaded
  obtain ⟨a, path, atMove, _, _, mem, keep⟩ :=
    Memmove.arrives (r := s.regs) image slot target bit ex
  change CheckedTrace permissions ⟨coreRV64MemmovePLTBase, s.regs, s.mem⟩ a at path
  rw [← pc] at path
  have count := (keep 12 (by decide) (by decide)).trans zero
  have saved := (keep 1 (by decide) (by decide)).trans ra
  have same : (VerifySequencePool.move a).mem = a.mem := by
    funext p
    simp [VerifySequencePool.move, count]
  refine ⟨VerifySequencePool.move a, ⟨a, path, atMove, saved, even,
    (keep 2 (by decide) (by decide)).trans stack, aligned,
    (keep 11 (by decide) (by decide)).trans source, (keep 10 (by decide) (by decide)).trans dest,
    count, read, write, ?_, ⟨⟨rfl, fun _ _ => rfl, ?_⟩, rfl, fun i hi => by omega⟩, same⟩,
    saved, same.trans mem, ?_⟩
  · rw [respond, ite_eq_left atMove]
  · rw [same]
    exact fun _ _ => rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  exact keep j (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
