import BtcLean.Impl.ISA.X86.VerifyItemBodyGrowth
import BtcLean.Impl.ISA.X86.VerifyUnlockSigExternalReads
import BtcLean.Impl.ISA.X86.VerifySavedPairBodyMove

/-!
  # The grown signature object at the empty suffix move with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The caller resolves a zero-length move with the actual pointers.
  * The original signature and locking script survive the move.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer Earlier)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned : State}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The code reached after growth calls the resolved move with count
zero and comes back to the payload loop with a live external pointer. -/
theorem moveItemExternal (g : Grew signature ptr y returned back)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (fresh : Core.Heap.Fresh (signatureLive array ptr address signature key)
      (UserPermit permissions.readable) (UserPermit permissions.writable)
      0 0 signatureBuffer (Spend.signatureCapacity (Script.pushEncoding signature).length))
    (size : hash.length = 20) (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ stub done, ExternalMove signature ptr back stub done := by
  have few : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  have ex := h.marker.start.start.exec
  obtain ⟨_, mid, first, next, tls, mem, sp', rbx, cursor, lo, len, hi, zero⟩ :=
    externalEnd (fs := back.fsBase) (f := back.flags) g.image ex g.target.1 g.target.2.1
      g.target.2.2 g.storage.1 g.storage.2.1 (readable (by decide)) few
  rw [← g.pc] at first
  obtain ⟨_, stub, call, pc, seg, saved, top, obj, off, arg, n, endAt, dst, src, count⟩ :=
    shiftPayload (f := mid.flags) (fs := mid.fsBase) (Eval.preserve first g.image ex) ex
      (sp'.trans g.frame.1) cursor (len.trans g.source.2.1) limit zero
      (writable (by decide) (by decide))
  rw [← next] at call
  have path : CheckedTrace permissions back stub := first.trans call
  have load := (g.reads.inputs h.source).1.memmove size
  have supply : Supply back.mem (issued back.mem) := ⟨rfl, load⟩
  have room := externalRoom large limit
  have writableAt : UserSpan permissions.writable
      (signatureBuffer + word (Spend.signatureHeader signature).length + word signature.length)
      1 := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact fresh.2.1.field _ 1 room
  obtain ⟨done, shift⟩ := BuilderShift.ofResolved
    (link := coreAMD64BuildSignatureScriptBase + 150) (supply.path path).2
    (path.direction.trans g.frame.2.2) pc top (by decide) (readable (by decide))
    (by rw [saved, Scan.read_eight]) (by decide) src dst
    (fresh.1.2.1.field _ 1 (by omega)) writableAt count
  obtain ⟨pc', rsp, fs, keep⟩ := shift.resumed
  refine ⟨stub, done, path, shift, ⟨pc', ⟨rsp, fs.trans (seg.trans (tls.trans g.frame.2.1))⟩,
    shift.direction, ⟨(keep 3 (by decide)).trans (obj.trans rbx), (keep 5 (by decide)).trans off⟩,
    (keep 12 (by decide)).trans (arg.trans (lo.trans g.source.1)),
    (keep 14 (by decide)).trans n, (keep 15 (by decide)).trans
      (endAt.trans (hi.trans g.source.2.2))⟩, ?_⟩
  intro a k gap
  rw [shift.mem, saved, gap.read_store, mem]

omit supplied in
/-- The two slots and any owned payloads are disjoint
from all three write regions and keep their exact contents. -/
theorem itemsKept (reads : BodyReads m heap)
    (earlier : Earlier live [(ptr, signature), (address, key)])
        (slots : array = Core.SequencePool.headers 4)
    (h : ItemStack permissions live m sp array 4 [(ptr, signature), (address, key)]) :
    ItemStack permissions live heap sp array 4 [(ptr, signature), (address, key)] := by
  subst array
  refine ⟨h.nonempty, h.fits, h.header.after ?_, h.storage.1.after
    (Core.StackItems.headersOfReads ?_) (h.storage.2.1.protectedReads ?_), h.storage.2⟩
  · intro i hi
    exact reads _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (insertSP - 8) 80 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead pushObject 32 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead signatureBuffer 784 (sp + 1984#64) 24).field i _ hi)
  · intro i j bound
    have fits := bound.trans (Nat.mul_le_mul_left 24 h.fits)
    exact reads _ _ ((h.apart (held (by decide))).field i j fits)
      ((h.apart (held (by decide))).field i j fits)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead signatureBuffer 784 (Core.SequencePool.headers 4) 96).field i j fits)
  intro a k span away
  exact reads a k (away _ _ (held (by decide))) (away _ _ (held (by decide)))
    (outsideSignature (fun p hp => (earlier p hp).trans
      (by simp only [List.length_cons, List.length_nil]; decide)) span)

/-- The original signature remains the byte source of the payload copy.
The heap reservation is strictly above its allocation. -/
theorem externalItemPayload (reads : BodyReads y.mem heap)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (earlier : Earlier live [(ptr, signature), (address, key)]) (nonempty : 0 < signature.length)
    (limit : signature.length ≤ 520) :
    Core.ScriptRange heap ptr (ptr + word signature.length) signature ∧
    DisjointRead signatureBuffer 784 ptr signature.length := by
  obtain ⟨_, range, away⟩ := h.input nonempty limit
  have span := h.stack.storage.2.1.span
    (show (ptr, signature) ∈ [(ptr, signature), (address, key)] by simp)
  have buf := outsideSignature (fun p hp => (earlier p hp).trans
    (by simp only [List.length_cons, List.length_nil]; decide)) span
  refine ⟨range.after ?_, buf⟩
  intro i hi
  have eq := reads _ _ ((away _ _ (held (by decide))).field i 1 hi)
    ((away _ _ (held (by decide))).field i 1 hi) (buf.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The builder's writes leave the other local script object and its
twenty-five locking bytes intact. -/
theorem externalItemLocking (reads : BodyReads y.mem heap)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (size : hash.length = 20) :
    Core.Storage heap (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange heap (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash) := by
  have field (i k : Nat) (fit : i + k ≤ 32) :=
    reads _ _ ((separate (by decide) (by decide) (by decide) :
      DisjointRead (insertSP - 8) 80 (helperSP + 48) 32).field i k fit)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead pushObject 32 (helperSP + 48) 32).field i k fit)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead signatureBuffer 784 (helperSP + 48) 32).field i k fit)
  constructor
  · have ptrEq : readLE heap (helperSP + 48) 8 = readLE y.mem (helperSP + 48) 8 :=
      field 0 8 (by decide)
    have count : readLE heap (helperSP + 48 + 28) 4 =
        readLE y.mem (helperSP + 48 + 28) 4 := field 28 4 (by decide)
    rw [Core.Storage, count, ptrEq]
    exact h.locking.1
  apply h.locking.2.after
  intro i hi
  rw [Spend.keyHashLength size] at hi
  have eq := field i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
