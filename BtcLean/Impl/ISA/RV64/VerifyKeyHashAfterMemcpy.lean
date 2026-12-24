import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthTransfer

/-!
  # The RV64 signature header after allocation

  The linked non-null path copies the old header before installing the
  new pointer. The service reads the source snapshot at the checked call.

  Checked claims:
  * Every allowed header reaches the copy service at its measured size.
  * The response preserves the frame, pointer, capacity and biased count.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)
open VerifySequencePool (move)
open VerifySequenceFixture (readable)

variable {cap : Nat} {keep : Word → Prop}

/-- The header has moved to the new allocation, while the old
object is still inline and retains its bytes. -/
structure AfterMemcpy (r : Nat → Word) (width cap : Nat) (s t : State) : Prop where
  /-- The non-null branch reaches the linked stub and executes the copy. -/
  path : ∃ call, CheckedTrace permissions s call ∧ HeaderTransfer width call t
  /-- The response returns at the pointer store. -/
  pc : t.pc = coreRV64PrevectorChangeBase + 134
  /-- The new capacity, biased size and pointer are ready to store. -/
  args : t.regs 9 = word cap ∧ t.regs 18 = word (width + 29) ∧ t.regs 20 = signatureBuffer
  /-- The live registers needed by the epilogue survive the call. -/
  regs : GrowthLive r t.regs
  /-- The new region contains exactly the header from the old object. -/
  copied : Core.Copy.Prefix s.mem t.mem pushObject signatureBuffer width width

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The resolved stub reaches the scoped copy service with disjoint,
accessible ranges and returns with the old header in fresh storage. -/
theorem AtMemcpy.invoke (h : AtMemcpy r s.mem width cap t)
    (path : CheckedTrace permissions s t) (image : ScriptImage script t.mem)
    (size : script.length ≤ 10000) (one : 1 ≤ width) (few : width ≤ 3) :
    ∃ u, AfterMemcpy r width cap s u := by
  obtain ⟨pc, link, dest, src, count, room, old, buf, liveAt, original⟩ := h
  obtain ⟨call, step, entry, same, regs⟩ := image.memcpy size t.regs
  rw [← pc] at step
  have ra := (regs 1 (by decide) (by decide)).trans link
  have top := (regs 2 (by decide) (by decide)).trans liveAt.1
  have dst := (regs 10 (by decide) (by decide)).trans dest
  have atSrc := (regs 11 (by decide) (by decide)).trans src
  have bytes := (regs 12 (by decide) (by decide)).trans count
  have copied := copyRegion call bytes few
  rw [dst, atSrc, same] at copied
  have lo : pushObject.toNat = 30152 := rfl
  have hi : signatureBuffer.toNat = 0x4600000 := rfl
  have write := poolSpan (p := signatureBuffer) (n := width) (by omega)
  have transfer : HeaderTransfer width t (move call) :=
    ⟨call, step, entry, ra, top, by decide, dst, atSrc, bytes, one, few, readable (by omega),
      write.mono (fun _ a => a.2), away (by omega),
      memcpyReply entry ra dst bytes one few, rfl, copied⟩
  refine ⟨move call, ⟨t, path, transfer⟩, ra,
    ⟨(regs 9 (by decide) (by decide)).trans room, (regs 18 (by decide) (by decide)).trans old,
      (regs 20 (by decide) (by decide)).trans buf⟩, liveAt.after ?_,
    by rw [← original]; exact copied⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  exact regs j (by omega) (by omega)

/-- The complete continuation from allocation through the copy
reads the live old count and leaves the saved slots untouched. -/
theorem AfterMalloc.copy (h : AfterMalloc keep width cap s t)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (one : 1 ≤ width) (few : width ≤ 3) : ∃ u, AfterMemcpy s.regs width cap t u := by
  have loaded := h.image image
  obtain ⟨call, path, args⟩ := callMemcpy
    (loaded.mapped size (imageIndex coreRV64PrevectorChangeBase) rfl (by decide))
    (executable .prevectorChange (by decide)) h.regs h.args.1 h.args.2.1 h.args.2.2 few
  rw [← h.pc] at path
  exact args.invoke path (loaded.trace path) size one few

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
