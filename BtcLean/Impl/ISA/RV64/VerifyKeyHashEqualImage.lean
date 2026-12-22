import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualEntry
import BtcLean.Impl.ISA.RV64.Memcmp

/-!
  # RV64 equality handler data and external call target

  The dispatcher and the service call see the same static data.
  The runtime resolves memcmp at the fixed address 0x5200.

  Checked claims:
  * The inverse of three and the resolved target survive the earlier writes.
  * The PLT transfer preserves the link, stack and arguments.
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

variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A word installed in the static portion of the image remains
available at its linked address with its original contents. -/
theorem ImageAt.field {base val : Word} (h : ImageAt hash m) (size : hash.length = 20)
    (entry :
      (VerifySequenceFixture.parts (118 :: 169 :: 20 :: (hash ++ [136, 172])))[imageIndex base]? =
        some (.field base val))
    (loc : 0x8000 ≤ base.toNat ∧ base.toNat + 8 ≤ 0x1000000) :
    readLE m base 8 = val := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  rw [Keeps.read h (staticSpan (by omega))]
  exact Segment.readFieldWith (ordered small) entry

/-- The equality handler still sees its linked inverse of three. -/
theorem ImageAt.factor (h : ImageAt hash m) (size : hash.length = 20) :
    Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree m :=
  h.mapped size (imageIndex coreRV64InverseThreeBase) rfl (by decide)

/-- The loaded comparison stub reaches the resolved service.
The transfer preserves every argument and callee-saved register. -/
theorem ImageAt.compare (h : ImageAt hash m) (size : hash.length = 20)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MemcmpPLTBase, r, m⟩ (fun t =>
      t.pc = 0x5200 ∧ t.mem = m ∧ ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j) := by
  have slot : readLE m coreRV64MemcmpSlot 8 = 0x5200 :=
    h.field size rfl (by decide)
  exact Memcmp.throughStub
    (h.mapped size (imageIndex coreRV64MemcmpPLTBase) rfl (by decide))
    (access (by decide)) slot (by decide) (executable .memcmp (by decide))

omit supplied in
/-- The caller passes the comparison service only ranges in the
readable heap. The same intervals admit later replacement stores. -/
theorem poolSpan {p : Word} {n : Nat}
    (fit : 0x4000000 ≤ p.toNat ∧ p.toNat + n ≤ 0x90000000) :
    Span (fun x => permissions.readable x ∧ permissions.writable x) p n := by
  apply EngineWitness.interval (by omega)
  intro x lo hi
  exact VerifySequencePool.access x (by omega) (by omega)

/-- Any read-only path that keeps the loop registers preserves
the complete active interpreter state. -/
theorem Active.preserved {items : Items} {position count : Nat} {cursor : Word}
    (h : Active hash items array position count cursor s ctx)
    (mem : t.mem = s.mem) (keep : LoopRegs s.regs t.regs) :
    Active hash items array position count cursor t ctx := by
  obtain ⟨r, dst, obj, caller, ⟨top, gp, tp, stk, script, err⟩, ver, idx, active, last⟩ :=
    h.caller
  refine ⟨mem.symm ▸ h.image, mem.symm ▸ h.control,
    (keep 21 (by decide)).trans h.baseVersion, ⟨r, dst, obj, mem.symm ▸ caller,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩, mem.symm ▸ h.current, mem.symm ▸ h.vector, mem.symm ▸ h.store⟩
  · exact (keep 2 (by decide)).trans top
  · exact (keep 3 (by decide)).trans gp
  · exact (keep 4 (by decide)).trans tp
  · exact (keep 9 (by decide)).trans stk
  · exact (keep 18 (by decide)).trans script
  · exact (keep 19 (by decide)).trans err
  · exact (keep 22 (by decide)).trans ver
  · exact (keep 23 (by decide)).trans idx
  · exact (keep 24 (by decide)).trans active
  exact (keep 27 (by decide)).trans last

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
