import BtcLean.Impl.ISA.X86.VerifyZeroKeyReserve
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupRuntime
import BtcLean.Impl.ISA.X86.EvalDupEmptyGrown

/-!
  # Growing the active stack for an empty OP_DUP copy

  The null copy needs one array of four headers. That reply reserves
  payload index two in the private counter, so the later digest and
  commitment use the same slots as after a nonempty key copy.

  Checked claims:
  * The array request receives the ordinary four-slot response.
  * The payload counter equals three when the handler returns.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low resume)
open StackItems (withItems withRegion restrictFresh)
open Core.SequencePool (Earlier reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyPairExample (resumed)

set_option maxRecDepth 65536

variable {s t u : State} {address : Word} {items : StackItems.Items}

/-- A 96-byte header request at the linked stack-copy site returns the
four-slot array and reserves index two. Other calls use the usual service. -/
def reserveCopy (s : State) : Option State :=
  if s.pc = coreAMD64OperatorNewBase ∧
      readLE s.mem (s.regs 4) 8 = coreAMD64StackCopyBase + 540 ∧ s.regs 7 = 96 then
    some { resume s (Core.SequencePool.headers 4) with mem := (give s 2).mem }
  else respond s

private theorem reserveCopyAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = address)
    (link : readLE s.mem address 8 = coreAMD64StackCopyBase + 540) (arg : s.regs 7 = 96) :
    reserveCopy s =
      some { resume s (Core.SequencePool.headers 4) with mem := (give s 2).mem } := by
  rw [reserveCopy, ite_eq_left ⟨pc, top ▸ link, arg⟩]

private theorem reserveCopy_delete (pc : s.pc = coreAMD64SizedDeleteBase) :
    reserveCopy s = some (resume s 0) := by
  rw [reserveCopy, ite_eq_right, deleteAt pc]
  rw [pc]
  exact fun h => absurd h.1 (by decide)

/-- The growth helper's only two calls have responses that protect
the saved region and the original items. -/
theorem emptyGrowth (prior : Earlier live items) (depth : items.length = 2) (s : State) :
    Eval.Payload.NullService permissions (withItems reserved items) reserveCopy 0 low
      (Core.SequencePool.headers 2) 2 s := by
  intro call _
  have more := (extendedItems items).region (Core.SequencePool.headers 2) 48
  have base : Extended (withRegion (withItems (withRegion live (reader 0) 0) items)
      (Core.SequencePool.headers 2) 48)
      (withRegion (withItems reserved items) (Core.SequencePool.headers 2) 48) := by
    intro x held
    exact (more x held).imp_left fun h => h.imp_left fun h => h.imp_left Or.inl
  have space := (prior.reserve (cap := 0) (by decide)).array (count := 2) (by decide)
  rw [depth] at space
  constructor
  · intro request _ pc _ _ top _ link arg
    have fresh := prior.arrayFresh access (by omega) (cap := 0) (by decide)
      (d := 2) (count := 4) (by decide) (by decide)
    exact ⟨_, reserveCopyAt pc top link arg,
      ⟨rfl, rfl, rfl, (resumed (fun _ => False) request
        (Core.SequencePool.headers 4)).2.2.2.1, (base.counter space request).2.2.2.2⟩,
      base.alloc fresh (show (Core.SequencePool.headers 4).toNat + 48 * 2 ≤ vector.toNat by decide)⟩
  rintro _ _ request ⟨_, pc, _⟩
  exact ⟨_, reserveCopy_delete pc, resumed _ _ _⟩

/-- The insertion selects the four-slot array and reserves the third
payload index without allocating a payload. -/
theorem afterEmptyDup {keep : Word → Prop} {array : Word} (ready : Supply t.mem 2)
    (run : Eval.Dup.EmptyInserted permissions keep reserveCopy 0 sp low 0x6000 address
      (Core.SequencePool.headers 2) array 2 t u) :
    array = Core.SequencePool.headers 4 ∧ Supply u.mem 3 := by
  obtain ⟨call, back, path, _, ⟨moved, released, before, ⟨mid, alloc, move⟩, delete, trace, _,
    step⟩, tail⟩ := run
  obtain ⟨request, reply, start, pc, _, _, top, link, arg, answer, _, value, rest⟩ := alloc
  rw [reserveCopyAt pc top link arg, Option.some.injEq] at answer
  subst reply
  obtain ⟨done, ⟨last, site, _⟩, freed, _⟩ := delete
  rw [reserveCopy_delete site, Option.some.injEq] at freed
  subst released
  have given : Supply (give request 2).mem 3 := ((ready.path path).path start).give (by decide)
  have installed := Supply.path
    (s := { resume request (Core.SequencePool.headers 4) with mem := (give request 2).mem })
    given ((rest.trans move).trans last)
  exact ⟨value.symm, (Supply.path (s := resume done 0) installed (trace.tail step)).path tail⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
