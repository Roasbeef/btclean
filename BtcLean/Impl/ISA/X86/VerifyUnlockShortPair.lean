import BtcLean.Impl.ISA.X86.VerifyUnlockShortFields
import BtcLean.Impl.ISA.X86.EvalPubKeyShortCall

/-!
  # Both short-form payloads at the x86-64 compact parser

  The two field copies use only the original signature bytes and
  the initialized local buffer. They continue from the shared call
  block, including when a copy skips its final iteration.

  Checked claims:
  * Every admitted initializer reply reaches the second checked
    compact call with the original result pointer and the exact
    64-byte input selected by the two measured payloads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m : Memory} {x z : Nat}
  {y k b e w q s t : State} {deep : Bool}

/-- From every initializer reply the checked scans and field stores
deliver the two compact integers to the real second parser call.
The result object, key, return link and caller survive the path. -/
theorem AtCompact.shortPair [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtCompact e w) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep) (size : hash.length = 20)
    (pair : ShortPair signature.dropLast left right x z)
    (first : CopiesSlot true left) (second : CopiesSlot false right)
    (reply : CompactReply w q) :
    ∃ s, AtPair (compactField left) (compactField right) b e q s := by
  have post := reply.zeroes
  have frame : Scan.Framed e.mem q.mem 0x27000 984 := fun a n gap =>
    (h.request.frame reply a n gap).trans (h.frame a n gap)
  have fields := entry.shortFields pair frame
  have images := (source.afterVerifier (nestedFrame entry.frame frame)).parsers size
  have pc := post.link.1.trans h.request.1.saved.1
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := post.kept
  have top : q.regs 4 = derSP := by rw [post.link.2, h.request.2.1]; rfl
  have gap : DisjointRead derSP 64 (payload 4) 130 :=
    separate (by decide) (by decide) (by decide)
  have len := pair.length
  have fit := pair.fit
  have small : signature.dropLast.length ≤ 130 := by omega
  have readableWide : UserSpan permissions.readable (payload 4) 130 := readable (by decide)
  have count : q.regs 3 = word signature.dropLast.length :=
    r3.trans (h.length.trans entry.args.2.2)
  obtain ⟨_, t, ran, site, fs, slots, value, mark, stack, output, buf, high, last⟩ :=
    fields.fill (f := q.flags) (fs := q.fsBase) pair first second images.der.1 images.der.2
      count (r5.trans (h.pointers.1.trans entry.args.2.1))
      (by simpa using readableWide.field 0 _ (by simpa using small))
      (r13.trans h.pointers.2.2) (writable (by decide) (by decide))
      (compactSlotAligned pair.left).1 (compactSlotAligned pair.right).2
      (h.request.padding reply) (fun j hj => gap j (hj.trans_le small))
  rw [← pc] at ran
  have path : CheckedTrace permissions q t := ran
  have pt : t.regs 12 = verifySP + 64 :=
    output.trans (r12.trans (h.pointers.2.1.trans entry.args.1))
  have low : Scan.Framed q.mem t.mem 0x27000 784 :=
    fun a n clear => slots a n (clear.storeField 720 64 (by decide))
  have under : Scan.Framed e.mem t.mem 0x27000 984 := fun a n clear =>
    (low a n (fun j hj => (by decide : 784 ≤ 984).trans (clear j hj))).trans (frame a n clear)
  have current := (source.afterVerifier (nestedFrame entry.frame under)).parsers size
  obtain ⟨_, s, called, target, thread, mem, sp, ctx, dest, input, _, _, _, _, a14, a15⟩ :=
    callShort (f := t.flags) (fs := t.fsBase) current.der.1 current.der.2
      (stack.trans top) buf pt mark (writable (by decide) (by decide)) current.slot.2 current.slot.1
  rw [← site] at called
  have step : CheckedTrace permissions t s := called
  have push : Scan.Framed t.mem s.mem (derSP - 8) 8 := by
    rw [mem]
    exact fun _ _ clear => clear.read_store _ _
  have below : Scan.Framed t.mem s.mem 0x27000 784 :=
    fun a n clear => push a n (clear.storeField 712 8 (by decide))
  have final : Scan.Framed e.mem s.mem 0x27000 984 := fun a n clear =>
    (below a n (fun j hj => (by decide : 784 ≤ 984).trans (clear j hj))).trans (under a n clear)
  have after := (source.afterVerifier (nestedFrame entry.frame final)).parsers size
  have kept := (h.saved.afterReply h.request reply).afterClear low
  have key := (belowKey low (by decide)).trans (h.keepsKey entry reply)
  have length := pair.split.1
  refine ⟨s, path.trans step, ⟨?_, sp, dest, input, length⟩,
    ⟨a14.trans (high.trans (r14.trans h.kept.1)), a15.trans (last.trans (r15.trans h.kept.2)),
      thread.trans (fs.trans (post.thread.1.trans h.thread))⟩,
    kept.afterClear below, (belowKey below (by decide)).trans key, final⟩
  refine ⟨target, after.compact, ⟨ctx, after.context⟩,
    ⟨step.direction.trans (path.direction.trans post.thread.2), by rw [sp]; decide⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp, mem]
    exact ⟨Scan.read_eight .., readable (by decide), by decide⟩
  · rw [sp]
    exact ⟨by decide, writable (by decide) (by decide)⟩
  · rw [dest]
    exact writable (by decide) (by decide)
  · rw [input]
    refine ⟨by rw [length]; exact readable (by decide), ?_⟩
    have free : DisjointRead (derSP - 8) 8 derSP 64 :=
      separate (by decide) (by decide) (by decide)
    exact fun j hj => (push.byte free (hj.trans_eq length)).trans (value j hj)
  rw [dest, input, sp, length]
  exact ⟨separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
