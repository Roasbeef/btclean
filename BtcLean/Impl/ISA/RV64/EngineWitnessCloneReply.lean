import BtcLean.Impl.ISA.RV64.EngineWitnessCloneGrant

/-!
  # The typed transaction-copy allocator on RV64

  The explicit runtime model reads the element size from the measured
  argument. The return address distinguishes the four requests. Each
  caller proves freshness before granting exactly the requested extent.

  Checked claims:
  * The mapped allocator call returns a fresh zeroed slice of exactly
    the requested size, for any private stack contents.
  * All prior permissions, the continuation and the caller survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

/-- The runtime response multiplies the type size at the actual
descriptor by the register capacity. No transaction fields are supplied. -/
def cloneReply (site : CloneArray) (scratch : Memory) (a : State) : Option State :=
  let count := (a.regs 12).toNat
  let size := readLE a.mem (a.regs 10) 8
  if a.pc = btcdRV64MakeSliceBase ∧ a.regs 1 = btcdRV64ShallowCopyTxBase + site.link ∧
      a.regs 2 = cloneSP ∧ a.regs 27 = 0x6000 ∧
      (readLE a.mem (a.regs 27 + 16) 8).toNat < (a.regs 2).toNat ∧
      a.regs 10 = site.kind ∧ size = word site.width ∧
      a.regs 11 = a.regs 12 ∧ count ≤ site.limit then
    some (resume a (site.address count)
      (bufferHeap cloneSP (site.address count) (word (size.toNat * count)) scratch a.mem))
  else none

/-- A successful runtime call extends the initial footprint with just
the allocation and resumes with the measured link and actual new pointer. -/
structure CloneReply (site : CloneArray) (n : Nat) {p : Permissions}
    (space : TxCopy.Allocation p site.base (site.width * n)) (scratch : Memory)
    (a b : State) : Prop where
  /-- The original runtime call and both count arguments were checked. -/
  request : CloneRequest (p := permissions) cloneSP site.link site.kind n a
  /-- All of the original permissions were available before this request. -/
  before : permissions.Within p
  /-- The allocator read a valid element size at the actual type pointer. -/
  typeRead : DataAccess p.readable (a.regs 10) 8
  /-- The mapped type gave the expected stride. -/
  size : readLE a.mem (a.regs 10) 8 = word site.width
  /-- The actual runtime guard word is readable. -/
  guardRead : DataAccess p.readable (a.regs 27 + 16) 8
  /-- The private stack sits inside the original writable region. -/
  stack : Span p.writable 0x7000 (cloneSP.toNat - 0x7000)
  /-- The concrete runtime model performs the service. -/
  reply : cloneReply site scratch a = some b
  /-- The measured link, stack, goroutine and older objects are retained. -/
  caller : Next.Resumes (bufferLive cloneSP site.base) a b
  /-- Only the correct destination is returned. -/
  ptr : b.regs 10 = site.address n
  /-- The extension preserves every earlier byte permission. -/
  prior : p.Within space.grant
  /-- The returned storage is outside the stack and caller data. -/
  fresh : Allocated space.grant (bufferLive cloneSP site.base) cloneSP (b.regs 10)
    (site.width * n)
  /-- The actual requested extent is cleared byte for byte. -/
  clear : ∀ j, j < site.width * n → b.mem (b.regs 10 + word j) = 0

variable {site : CloneArray} {n : Nat} {p : Permissions} {a b : State}
  {space : TxCopy.Allocation p site.base (site.width * n)} {scratch : Memory}

/-- At a reached site with its checked descriptor and bound, even an
empty request has a response preserving the old permissions and caller. -/
theorem answerClone (ask : CloneRequest (p := permissions) cloneSP site.link site.kind n a)
    (before : permissions.Within p)
    (space : TxCopy.Allocation p site.base (site.width * n))
    (small : n ≤ site.limit) (size : readLE a.mem site.kind 8 = word site.width)
    (guard : readLE a.mem (0x6000 + 16) 8 = 0x7000) (scratch : Memory) :
    ∃ b, CloneReply site n space scratch a b := by
  have limit : n < 2 ^ 64 := small.trans_lt (by cases site <;> decide)
  have cap : (a.regs 12).toNat = n := by
    rw [ask.capacity, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  have stride : (word site.width).toNat = site.width := by cases site <;> decide
  have exactSize : readLE a.mem (a.regs 10) 8 = word site.width := by rw [ask.descriptor, size]
  refine ⟨resume a (site.address n)
    (bufferHeap cloneSP (site.address n) (word (site.width * n)) scratch a.mem),
    ask, before, ?_, exactSize, ?_, ?_, ?_, ⟨rfl, rfl, rfl, CloneArray.keeps small space⟩,
    rfl, space.prior, CloneArray.returned space, ?_⟩
  · rw [ask.descriptor]
    exact ⟨by cases site <;> decide, (readable (by cases site <;> decide)).mono before.2.1⟩
  · rw [ask.thread]
    exact ⟨by decide, (readable (by decide)).mono before.2.1⟩
  · exact (writable (by decide) (by decide)).mono before.2.2
  · unfold cloneReply
    dsimp only
    rw [ite_eq_left ⟨ask.pc, ask.link, ask.stack, ask.thread,
      by rw [ask.stack, ask.thread, guard]; decide, ask.descriptor, exactSize,
      ask.length.trans ask.capacity.symm, cap.trans_le small⟩, cap, exactSize, stride]
  intro j hj
  change bufferHeap cloneSP (site.address n) (word (site.width * n)) scratch a.mem
    (site.address n + word j) = 0
  unfold bufferHeap
  apply LegacyBuffer.clear_byte
  exact hj.trans_eq (CloneArray.size small).symm

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
