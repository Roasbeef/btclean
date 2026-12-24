import BtcLean.Impl.ISA.X86.VerifyUnlockStrictFrame

/-!
  # From strict DER initialization to the width decision

  The width tests use the original signature memory after the
  initializer. The earlier proof of the concrete compact alignment
  is needed only when a nonempty field fits.

  Checked claims:
  * All admitted initial replies reach the measured two-field decision.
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
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- The last width test sees the measured left overflow marker and
the original ordered slots. Its successor records the right width. -/
def StrictChoice (left right : List UInt8) (b e q t : State) : Prop :=
  CheckedTrace permissions q t ∧ StrictFrame b e t ∧ t.regs 4 = derSP ∧
    t.pc = coreAMD64ParseDerLaxBase + strictEnd false right.length ∧
    t.regs 1 = strictMarker left.length ∧ FieldAt t.mem derSP
      (compactField (writtenDigits left) ++ compactField (writtenDigits right))

/-- Each admitted initialization reply reaches the real compact
decision with both INTEGERs measured from this particular signature. -/
theorem AtCompact.strictChoice [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtCompact e w) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep) (size : hash.length = 20)
    (pair : StrictFields signature.dropLast left right x z)
    (reply : CompactReply w q) :
    ∃ t, StrictChoice left right b e q t := by
  have post := reply.zeroes
  have frame : Scan.Framed e.mem q.mem 0x27000 984 := fun a n gap =>
    (h.request.frame reply a n gap).trans (h.frame a n gap)
  have fields := entry.strictFields pair frame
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
    fields.strictFill (f := q.flags) (fs := q.fsBase) pair images.der.1 images.der.2
      count (r5.trans (h.pointers.1.trans entry.args.2.1))
      (by simpa using readableWide.field 0 _ (by simpa using small))
      (r13.trans h.pointers.2.2) (writable (by decide) (by decide))
      (fun fit => (compactSlotAligned fit).1) (fun fit => (compactSlotAligned fit).2)
      (h.request.padding reply) (fun j hj => gap j (hj.trans_le small))
  rw [← pc] at ran
  have path : CheckedTrace permissions q t := ran
  have pt : t.regs 12 = verifySP + 64 :=
    output.trans (r12.trans (h.pointers.2.1.trans entry.args.1))
  have low : Scan.Framed q.mem t.mem 0x27000 784 :=
    fun a n clear => slots a n (clear.storeField 720 64 (by decide))
  have under : Scan.Framed e.mem t.mem 0x27000 984 := fun a n clear =>
    (low a n (fun j hj => (by decide : 784 ≤ 984).trans (clear j hj))).trans (frame a n clear)
  have kept := (h.saved.afterReply h.request reply).afterClear low
  exact ⟨t, path, ⟨⟨pt, buf⟩,
    ⟨high.trans (r14.trans h.kept.1), last.trans (r15.trans h.kept.2)⟩,
    ⟨fs.trans (post.thread.1.trans h.thread), path.direction.trans post.thread.2⟩,
    kept, (belowKey low (by decide)).trans (h.keepsKey entry reply), under⟩,
    stack.trans top, site, mark, value⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
