import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualPair
import BtcLean.Impl.ISA.RV64.EvalEqualArguments

/-!
  # RV64 Core compares the selected key digest and commitment

  The two 20-byte vectors share neither their headers nor their
  backing bytes. The service sees the actual arguments after the PLT.

  Checked claims:
  * A reached equality handler calls the resolved comparison service.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The comparison call reads the two live 20-byte vectors in
stack order. The indirect jump retains the actual return address,
the stack bounds and the interpreter state. -/
def AtCompare (hash signature key : List UInt8) (ptr address array : Word) (t : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  Memcmp.Request permissions 0x5200 20 t ∧
  t.regs 1 = coreRV64EvalScriptBase + 11180 ∧
  t.regs 10 = payload 2 ∧ t.regs 11 = payload 3 ∧
  t.regs 25 = array ∧ t.regs 26 = array + 96 ∧
  t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  readLE t.mem (child sp + 204) 4 = 136 ∧
  Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  Active hash (hashItems ptr address signature key hash) array 3 3 (0x10000 + 24) t ctx

/-- The actual depth, operand sizes and linked call target lead
to a valid memcmp request, with the original stack unchanged. -/
theorem Entered.compare {ctx : LoopFrame}
    (entry : Entered hash (hashItems ptr address signature key hash)
      array 3 3 (0x10000 + 24) 136 1994 s ctx)
    (size : hash.length = 20) (addr : array = headers 4) :
    CheckedArrives permissions s
      (fun u => AtCompare hash signature key ptr address array u ctx) := by
  obtain ⟨v, path, pc, bottom, endAt, total, inv, held, same⟩ := entry.select size
  obtain ⟨_, _, _, code, empty, state⟩ := entry
  have second := state.preserved same held
  obtain ⟨digest, literal⟩ := second.pair size
  have dl := digest.1.2.1
  have ll := literal.1.2.1
  rw [BitVec.add_assoc, Hash160.hash160_length] at dl
  rw [BitVec.add_assoc, size] at ll
  obtain ⟨image, ex⟩ := second.image.interpreter size
  obtain ⟨w, steps, target, link, left, right, len, start, stop, kept, saved, mem⟩ :=
    Eval.Equal.arguments image ex
      (by rw [addr]; exact (poolSpan (by decide)).mono (fun _ h => h.1))
      (by rw [addr]; decide)
      digest.1.1 dl literal.1.1 ll held bottom endAt total
  rw [← pc] at steps
  have same' := mem.trans same
  have third := state.preserved same' saved
  obtain ⟨u, stub, reached, current, keep⟩ := third.image.compare size w.regs
  change w.pc = coreRV64MemcmpPLTBase at target
  rw [← target] at stub
  have unchanged := current.trans same'
  have loop : LoopRegs s.regs u.regs := by
    intro j hj
    apply Eq.trans _ (saved j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact keep _ (by omega) (by omega)
  have ra := (keep 1 (by decide) (by decide)).trans link
  have l := (keep 10 (by decide) (by decide)).trans left
  have r := (keep 11 (by decide) (by decide)).trans right
  obtain ⟨_, _, _, regs⟩ := state.regs
  refine ⟨u, (path.trans steps).trans stub, ⟨reached, by decide, by rw [ra]; decide,
    by rw [loop 2 (by decide), regs.1.1]; decide, (keep 12 (by decide) (by decide)).trans len,
    by decide, ?_, ?_⟩, ra, l, r, (keep 25 (by decide) (by decide)).trans start,
    (keep 26 (by decide) (by decide)).trans stop,
    (keep 20 (by decide) (by decide)).trans (kept.trans inv), unchanged.symm ▸ code,
    unchanged.symm ▸ empty,
    state.preserved unchanged loop⟩
  · rw [l]
    exact (poolSpan (by decide)).mono (fun _ h => h.1)
  rw [r]
  exact (poolSpan (by decide)).mono (fun _ h => h.1)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
