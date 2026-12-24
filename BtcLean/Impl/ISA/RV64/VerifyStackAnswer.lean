import BtcLean.Impl.ISA.RV64.VerifyStackArrive
import BtcLean.Impl.ISA.RV64.VerifyStackOperands

/-!
  # VerifyScript's answer after a final signature check

  This module joins the interpreter's last steps with the verifier's return.
  Its input is the helper's decision on two operands. Its result is the
  verdict and the status that the caller of VerifyScript reads.

  Checked claims:
  * A false decision returns zero with error two.
  * A true decision returns one, or zero with the witness error.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers payload reader signatureBuffer Earlier)
open StackItems (Items withItems withRegion Owned restrictFresh)
open Eval.Payload.Sequence (Position protect)
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open KeyHash (StackRoom ScriptImage SignatureStore)
open Flagged (registers resultStack)

set_option maxRecDepth 65536

variable {m : Memory} {c t w z out : State} {sig pk signature key : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array p q : Word} {capacity index : Nat}
  {items : Items} {ok empty : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]
variable [room : StackRoom (BitVec 64)]

/-- The helper leaves both operands and the array in place. -/
theorem Reply.store (reply : Reply pk ok c w)
    (old : SignatureStore c.mem signature key p q (headers room.slots))
    (early : Earlier live [(p, signature), (q, key)]) :
    SignatureStore w.mem signature key p q (headers room.slots) := by
  have own : BtcLean.Impl.ISA.Barrier.Private
      (protect live [(p, signature), (q, key)] (headers room.slots) room.slots)
      signatureBuffer 0x300000 := by
    apply EngineWitness.interval (by decide)
    intro x lo _ taken
    have below := early.belowReader (by simp) room.few x taken
    change 0x4600000 ≤ x.toNat at lo
    omega
  have inside {a : Word} {k : Nat} (fit : a.toNat + k ≤ 0x1000000) : Span live a k :=
    VerifySequenceFixture.kept fit
  refine old.after (fun i hi => ?_) fun a k span sep => ?_
  · have gap {b : Word} {n : Nat} (safe : DisjointRead b n (sp + 56) 24) := safe.field i 8 hi
    exact reply.reads _ _ (gap (away (by decide))) (gap (away (by decide)))
      (gap (away (by decide))) (gap (away (by decide)))
  exact reply.reads _ _ (sep _ _ (inside (by decide))) (sep _ _ (inside (by decide)))
    (sep _ _ (inside (by decide))) (own.apart span)

omit supplied in
/-- The decision's stack holds one empty item for false. -/
theorem falseItem (store : SignatureStore w.mem signature key p q (headers room.slots))
    (mem : m = storeLE 4 (resultStack false w.mem) 0x4000 0) :
    Output.Header m (sp + 56) (headers room.slots) (headers room.slots + 24)
      (headers room.slots + word (24 * room.slots)) ∧
    Output.Header m (headers room.slots) 0 0 0 := by
  obtain ⟨head, slot⟩ := KeyHash.falseStack_header store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers room.slots) 24 := KeyHash.awayBase (by decide)
  rw [mem, show resultStack false w.mem = KeyHash.falseStack w.mem from rfl]
  exact ⟨head.after fun i hi => (frame.field i 8 hi).read_store ..,
    slot.after fun i hi => (buffer.field i 8 hi).read_store ..⟩

omit supplied in
/-- The decision's stack holds the byte one for true. -/
theorem trueItem (store : SignatureStore w.mem signature key p q (headers room.slots))
    (mem : m = storeLE 4 (resultStack true w.mem) 0x4000 0) :
    MainStack permissions live m sp (headers room.slots) room.slots [(payload 2, [1])] := by
  obtain ⟨head, slot, byte⟩ := KeyHash.trueStack_header store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers room.slots) 24 := KeyHash.awayBase (by decide)
  have data : DisjointRead 0x4000 4 (payload 2) 1 := away (by decide)
  have pool : Heap.Fresh live permissions.readable permissions.writable 0 0
      (headers room.slots) (24 * room.slots) :=
    Eval.Payload.freshPrior store.contents.2.2 fun x old => .inl old
  have slots := restrictFresh (more := withItems live []) pool
    (fun _ h => by simpa [withItems] using h)
  have fresh : Heap.Fresh (withRegion (withItems live []) (headers room.slots) (24 * room.slots))
      permissions.readable permissions.writable 0 0 (payload 2) 1 := by
    apply SequencePool.space VerifySequencePool.access (by decide) (by decide) (by decide)
    intro x lo hi held
    change 0x4000800 ≤ x.toNat at lo
    change x.toNat < 0x4000801 at hi
    rcases held with old | array
    · have old : live x := by simpa [withItems] using old
      change x.toNat < 0x4000000 at old
      omega
    have := (SequencePool.in_headers room.few array).1
    omega
  obtain ⟨owned, storage⟩ :=
    Owned.nil.appendWithArray (bytes := [1]) (by decide) slots fresh
  have two := room.two
  rw [mem, show resultStack true w.mem = KeyHash.trueStack w.mem from rfl]
  refine ⟨by decide, by simp; omega, head.after fun i hi => (frame.field i 8 hi).read_store ..,
    storage, owned, ?_⟩
  intro i hi
  have zero : i = 0 := by simp at hi; omega
  subst i
  rw [show word (24 * 0) = 0#64 from rfl, BitVec.add_zero]
  refine ⟨slot.after fun i hi => (buffer.field i 8 hi).read_store .., ?_⟩
  intro j hj
  have zero : j = 0 := by change j < 1 at hj; omega
  subst j
  have one := (data.read_store (KeyHash.trueStack w.mem) 0).trans byte
  rw [readByte] at one
  change storeLE 4 (KeyHash.trueStack w.mem) 0x4000 0 (payload 2) = (1 : BitVec 8)
  simpa using congrArg (fun n : Word => n.truncate 8) one

/-- From the helper's decision to the return of VerifyScript. -/
structure Answered (flags : Flags) (items : Items) (signature key : List UInt8) (p q : Word)
    (cap : Nat) (ok empty : Bool) (w result : State) : Prop where
  /-- The decision replaces the operands, the interpreter returns and the
  verifier releases both stacks. -/
  path : ∃ z out, Published signature key p q ok w z ∧ Exited cap z out ∧
    Finished flags items (headers room.slots) room.slots
      (if ok then [(payload 2, [1])] else [])
      (if ok && !(flags.witness && !empty) then 1 else 0)
      (if ok then finalCode (!(flags.witness && !empty)) else 2) out result

/-- The decision determines the verdict of the whole call. -/
theorem AtLock.answer (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) (sized : Sized items) (nonempty : items ≠ [])
    (limit : items.length ≤ 1000) {cap : Nat} (pos : 0 < cap) (bound : cap ≤ 520)
    (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      (0x10000 + word pk.length) t.regs t.mem [(p, signature), (q, key)] (headers room.slots)
      room.slots (reader cap) cap (0x10000 + word pk.length) c index)
    (place : index < 10000) (old : SignatureStore c.mem signature key p q (headers room.slots))
    (early : Earlier live [(p, signature), (q, key)]) (keyed : 0 < key.length)
    (op : readLE c.mem (child sp + 204) 4 = 172)
    (view : WitnessView permissions (memory sig pk) 0x4900 empty)
    (hash : Script.isPayToScriptHash pk = false) (program : Script.witnessProgram? pk = none)
    (valid : flags.witness = true → flags.p2sh = true) (reply : Reply pk ok c w) :
    ∃ result, Answered flags items signature key p q cap ok empty w result := by
  have store := reply.store old early
  obtain ⟨_, _, dst, _⟩ := h.call
  obtain ⟨⟨top, _, _, obj, _⟩, _⟩ := at'.regs
  have slot {a : Word} {k : Nat} (low : DisjointRead 0x7000 1648 a k)
      (count : DisjointRead (child sp + 72) 8 a k) (byte : DisjointRead (child sp + 202) 1 a k)
      (high : DisjointRead signatureBuffer 0x300000 a k) : readLE w.mem a k = readLE c.mem a k :=
    reply.reads a k low count byte high
  obtain ⟨z, done, image⟩ := reply.publish small store keyed
    ((reply.loop 2 (by decide)).trans top) (((reply.loop 9 (by decide)).trans obj).trans dst)
    ((slot (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))).trans op)
    ((slot (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))).trans
      at'.frame.alt)
    ((slot (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))).trans
      at'.frame.last)
  obtain ⟨out, exited, restore, loaded⟩ :=
    h.exit small at' place pos bound reply done image
  have mem : out.mem = storeLE 4 (resultStack ok w.mem) 0x4000 0 := done.mem ▸ exited.mem
  have home := h.home small sized limit at' view (reply.untouched mem) exited.pc restore loaded
  have two := room.two
  cases ok with
  | false =>
    obtain ⟨head, item⟩ := falseItem store mem
    obtain ⟨result, finished⟩ := home.finishFalse exited.success small sized nonempty limit
      head item (by omega) (Eval.Payload.freshPrior store.contents.2.2 fun x old => .inl old)
    exact ⟨result, ⟨z, out, done, exited, finished⟩⟩
  | true =>
    obtain ⟨result, finished⟩ := home.finishTrue exited.success small sized nonempty limit
      (noTemplate loaded small hash program) (trueItem store mem) valid
    exact ⟨result, ⟨z, out, done, exited, by simpa using finished⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
