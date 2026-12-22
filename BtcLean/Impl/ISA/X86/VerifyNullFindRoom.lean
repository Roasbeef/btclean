import BtcLean.Impl.ISA.X86.VerifyNullFindTest

/-!
  # Measuring one inline byte at the current script cursor

  Checked claims:
  * Exactly the end cursor skips the one-byte comparison.
  * The checker uses the measured count and inline address.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- A single inline byte always fits before exhaustion and never
fits after exhaustion. Both paths leave the slots live. -/
theorem NullFindTest.room
    (test : NullFindTest hash r (lockAt i) bytes s)
    (size : hash.length = 20) (limit : i ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧
      t.pc = coreAMD64FindAndDeleteBase + (if 25 - i < 1 then 377 else 571) ∧
      t.mem = s.mem ∧ t.fsBase = s.fsBase ∧ FindSlots i 0 t ∧
      t.regs 7 = word 1 ∧ t.regs 10 = pushObject + word 1 := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := test.inputs.source.findCode size
  have rem : s.regs 15 - lockAt i = word (25 - i) := by
    rw [test.stop, lockAt_remaining limit]
  obtain ⟨_, u, path, site, tls, mem, stack, cursor, left, signed, gone, pat, hi, width,
    _, top, _⟩ := compareSize (n := 1) (f := s.flags) (fs := s.fsBase) code ex
    test.frame.1 test.pattern rem (readable (by decide)) (readable (by decide))
    test.locals.input test.inputs.count (by omega) (by decide) rfl
  rw [← test.pc] at path
  change CheckedTrace permissions s u at path
  have slots : FindSlots i 0 u :=
    ⟨stack, cursor, left, signed, gone.trans test.removed, pat, hi.trans test.stop⟩
  change u.pc = coreAMD64FindAndDeleteBase + 562 at site
  obtain ⟨_, v, jump, pc, fs, kept, regs⟩ :=
    directTest (f := u.flags) (fs := u.fsBase) code ex width signed (by omega) (by decide)
  rw [← site, ← mem] at jump
  exact ⟨v, path.trans jump, pc, kept, fs.trans tls,
    slots.keep (fun j _ _ _ _ => congrFun regs j),
    (congrFun regs 7).trans width, (congrFun regs 10).trans top⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
