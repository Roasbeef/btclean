import BtcLean.Impl.ISA.X86.VerifyUnlockFindSlots

/-!
  # Testing the measured signature length at each cursor

  The physical count comes from the same object as the bytes. The
  available length bounds every direct comparison and excludes every
  allocated signature even before its pointer is dereferenced.

  Checked claims:
  * The linked branches prepare comparison only for a full pattern.
  * The memory and the seven reader registers survive either path.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Testing both representations reaches the comparison or the reader
according to the remaining space. On the comparing path the object
pointer and both size registers are those of the direct script. -/
theorem FindTest.room
    (test : FindTest hash signature buffer r (lockAt i) bytes deleted s)
    (size : hash.length = 20) (limit : i ≤ 25)
    (len : n = (Script.pushEncoding signature).length) :
    ∃ t, CheckedTrace permissions s t ∧
      t.pc = coreAMD64FindAndDeleteBase + (if 25 - i < n then 377 else 571) ∧
      t.mem = s.mem ∧ t.fsBase = s.fsBase ∧ FindSlots i deleted t ∧
      (n ≤ 25 - i → t.regs 7 = word n ∧ t.regs 6 = word n ∧
        t.regs 10 = pushObject + word n) := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := test.inputs.source.findCode size
  have small : n ≤ 523 := len ▸ test.inputs.size.2
  have rem : s.regs 15 - lockAt i = word (25 - i) := by
    rw [test.stop, lockAt_remaining limit]
  have tag := test.inputs.count
  rw [← len] at tag
  obtain ⟨_, u, path, site, tls, mem, stack, cursor, left, signed, gone, pat, hi, width,
    count, top, external⟩ := compareSize (f := s.flags) (fs := s.fsBase) code ex
    test.frame.1 test.pattern rem (readable (by decide)) (readable (by decide))
    test.locals.input tag (by omega) small rfl
  rw [← test.pc] at path
  change CheckedTrace permissions s u at path
  have slots : FindSlots i deleted u :=
    ⟨stack, cursor, left, signed, gone.trans test.removed, pat, hi.trans test.stop⟩
  by_cases direct : n ≤ 28
  · have same : physicalCount n = n := ite_eq_left direct
    rw [same] at width count top
    rw [ite_eq_left direct] at site
    obtain ⟨_, v, jump, pc, fs, kept, regs⟩ :=
      directTest (f := u.flags) (fs := u.fsBase) code ex width signed (by omega) direct
    rw [← site, ← mem] at jump
    refine ⟨v, path.trans jump, pc, kept, fs.trans tls,
      slots.keep (fun j _ _ _ _ => congrFun regs j), ?_⟩
    intro _
    rw [regs]
    exact ⟨width, count, top⟩
  rw [ite_eq_right direct] at site
  obtain ⟨_, v, jump, pc, fs, kept, regs⟩ :=
    allocatedSkip (f := u.flags) (fs := u.fsBase) code ex (external (by omega))
      signed (by omega) (by omega) small
  rw [← site, ← mem] at jump
  rw [ite_eq_left (show 25 - i < n by omega)]
  exact ⟨v, path.trans jump, pc, kept, fs.trans tls,
    slots.keep (fun j _ _ _ _ => congrFun regs j), fun h => by omega⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
