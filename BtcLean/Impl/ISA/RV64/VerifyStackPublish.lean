import BtcLean.Impl.ISA.RV64.VerifyStackReply
import BtcLean.Impl.ISA.RV64.VerifyBackupResultStack

/-!
  # Replacing the operands with the decision

  After a signature check the interpreter releases the key and the
  signature, puts one Boolean on the stack and returns to its loop. The
  array keeps its address and capacity.

  Checked claims:
  * Both payloads are released, with their own sizes.
  * The stack holds an empty item for false and the byte one for true.
  * The interpreter's registers survive, up to the head of its loop.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open SequencePool (headers payload Earlier)
open Eval.Dup (LoopRegs)
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Eval.Payload.Sequence (protect)
open KeyHash (StackRoom ScriptImage SignatureStore DeleteAt ResultAllocation emptyItems
  releaseKey releaseSignature selectResult publishFalse allocateTrueResult)
open Flagged (resultStack resultStack_read)
open Core.StackItems (prior)

set_option maxRecDepth 65536

variable {c w : State} {pk signature key : List UInt8} {p q : Word} {ok : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]
variable [room : StackRoom (BitVec 64)]

/-- The run from the helper's return `w` to the head of the loop. -/
structure Published (signature key : List UInt8) (p q : Word) (ok : Bool) (w z : State) :
    Prop where
  /-- The key and then the signature are released, and a true decision
  allocates one byte. -/
  path : ∃ a b d, DeleteAt q key.length (coreRV64EvalScriptBase + 7398) w a ∧
    DeleteAt p signature.length (coreRV64EvalScriptBase + 7438) a b ∧
    CheckedTrace permissions b d ∧
    if ok then ∃ e, ResultAllocation (fun x => live x) d e ∧ CheckedTrace permissions e z
    else CheckedTrace permissions d z
  /-- Control is at the head of the loop. -/
  pc : z.pc = coreRV64EvalScriptBase + 508
  /-- The interpreter's registers are intact. -/
  loop : LoopRegs w.regs z.regs
  /-- The stack holds the decision alone. -/
  mem : z.mem = resultStack ok w.mem

omit supplied room in
/-- The byte for a true decision lies apart from the caller's memory. -/
theorem trueSpace : Heap.Fresh live permissions.readable permissions.writable 0 0
    (payload 2) 1 := by
  apply SequencePool.space VerifySequencePool.access (by decide) (by decide) (by decide)
  intro x lo _ held
  change 0x4000800 ≤ x.toNat at lo
  change x.toNat < 0x4000000 at held
  omega

/-- Either decision takes the place of the two operands. -/
theorem Reply.publish (h : Reply pk ok c w) (small : pk.length ≤ 10000)
    (store : SignatureStore w.mem signature key p q (headers room.slots))
    (keyed : 0 < key.length) (top : w.regs 2 = child sp)
    (dst : w.regs 9 = sp + 56) (op : readLE w.mem (child sp + 204) 4 = 172)
    (depth : readLE w.mem (child sp + 336) 8 = 0)
    (limit : readLE w.mem (child sp + 344) 8 = 0) :
    ∃ z, Published signature key p q ok w z ∧ ScriptImage pk z.mem := by
  obtain ⟨contents, owned, slots⟩ := store.contents
  have two := room.two
  have few := room.few
  have wide : 48 ≤ 24 * room.slots := by omega
  have align : (headers room.slots).toNat % 8 = 0 := by have := slots.2.2.1; omega
  have place := SequencePool.headers_nat room.few
  have gap : DisjointRead (sp + 64) 8 (headers room.slots) (24 * room.slots) :=
    EngineWitness.separate (by decide) (by omega)
      (.inl ((by decide : (sp + 64 : Word).toNat + 8 ≤ 0x4200000).trans (by omega)))
  have pub := (owned.fresh (ptr := q) (by simp) keyed).1.1
  have sig := (owned.fresh (ptr := p) (by simp) store.signed).1.1
  obtain ⟨code, ex⟩ := h.image.interpreter small
  obtain ⟨a, path, pc, link, arg, count, keep, mem⟩ :=
    releaseKey wide code ex h.success dst store.header slots.1.2.1 align gap
      contents.tail.head pub
  rw [← h.pc] at path
  have first := h.image.deleteAt (length := key.length) small path pc link (by decide)
    ((keep.1 2 (by decide)).trans top) arg pub count
  have mapped := path.mapped code ex.2
  rw [mem] at mapped
  obtain ⟨b, steps, target, ret, buf, len, hold, same⟩ :=
    releaseSignature (r := a.regs) wide mapped ex ((keep.1 9 (by decide)).trans dst)
      store.header.1 slots.1.2.1 align gap contents.head sig
  rw [← link, ← mem] at steps
  have second := (first.image h.image).deleteAt (length := signature.length) small steps
    target ret (by decide) ((hold.1 2 (by decide)).trans ((keep.1 2 (by decide)).trans top))
    buf sig len
  have loaded := second.image (first.image h.image)
  have held := keep.trans hold
  have header : Core.Output.Header b.mem (sp + 56) (headers room.slots) (headers room.slots)
      (headers room.slots + word (24 * room.slots)) := by
    rw [same, emptyItems]
    exact store.header.setFinish _
  have value : readLE b.mem (child sp + 202) 1 = if ok then 1 else 0 := by
    have gone : DisjointRead (sp + 64) 8 (child sp + 202) 1 := away (by decide)
    rw [same, emptyItems, store64, gone.read_store]
    exact h.byte
  have spare : headers room.slots ≠ headers room.slots + word (24 * room.slots) := by
    intro same
    have := congrArg BitVec.toNat same
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, place] at this
    omega
  obtain ⟨text, _⟩ := loaded.interpreter small
  obtain ⟨d, choose, loc, slot, source, _, kept, still⟩ :=
    selectResult (r := b.regs) (m := b.mem) ok
      (last := headers room.slots + word (24 * room.slots)) spare text ex
      ((held.1 2 (by decide)).trans top) ((held.1 9 (by decide)).trans dst) value header
  rw [← ret] at choose
  have now := loaded.trace choose
  have all := held.trans kept
  have stack := (all.1 2 (by decide)).trans top
  have front := (all.1 9 (by decide)).trans dst
  have clear : d.mem = emptyItems w.mem (headers room.slots) := still.trans same
  cases ok with
  | false =>
    obtain ⟨y, push, site, pub, mem⟩ :=
      publishFalse now small loc stack front slot source clear op
    have live := all.trans pub
    obtain ⟨view, ey⟩ := (now.trace push).interpreter small
    obtain ⟨z, check, stop, final, after⟩ :=
      KeyHash.checkResultDepth (array := headers room.slots)
        (last := headers room.slots + word (24 * room.slots)) view ey
        ((live.1 2 (by decide)).trans top) ((live.1 9 (by decide)).trans dst)
        (live.2.trans h.inverse) (mem.symm ▸ (KeyHash.falseStack_header store.header).1)
        (by rw [mem, KeyHash.falseStack_read _ (KeyHash.baseAway (by decide)) (away (by decide))
          (away (by decide)), depth])
        (by rw [mem, KeyHash.falseStack_read _ (KeyHash.baseAway (by decide)) (away (by decide))
          (away (by decide)), limit])
    rw [← site] at check
    exact ⟨z, ⟨⟨_, _, d, first, second, choose, push.trans check⟩, stop,
      fun i hi => (final i hi).trans (live.1 i hi), after.trans mem⟩,
      (now.trace push).trace check⟩
  | true =>
    obtain ⟨t, alloc⟩ := allocateTrueResult now small loc stack slot source trueSpace
    obtain ⟨y, push, site, pub, mem⟩ := alloc.publish now small stack front clear op
    have live := all.trans pub
    have fresh := (alloc.image now).trace push
    obtain ⟨view, ey⟩ := fresh.interpreter small
    obtain ⟨z, check, stop, final, after⟩ :=
      KeyHash.checkResultDepth (array := headers room.slots)
        (last := headers room.slots + word (24 * room.slots)) view ey
        ((live.1 2 (by decide)).trans top) ((live.1 9 (by decide)).trans dst)
        (live.2.trans h.inverse) (mem.symm ▸ (KeyHash.trueStack_header store.header).1)
        (by rw [mem, KeyHash.trueStack_read _ (KeyHash.baseAway (by decide)) (away (by decide))
          (away (by decide)) (away (by decide)), depth])
        (by rw [mem, KeyHash.trueStack_read _ (KeyHash.baseAway (by decide)) (away (by decide))
          (away (by decide)) (away (by decide)), limit])
    rw [← site] at check
    exact ⟨z, ⟨⟨_, _, d, first, second, choose, t, alloc, push.trans check⟩, stop,
      fun i hi => (final i hi).trans (live.1 i hi), after.trans mem⟩, fresh.trace check⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
