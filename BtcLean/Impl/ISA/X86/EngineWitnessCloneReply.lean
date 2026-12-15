import BtcLean.Impl.ISA.X86.EngineWitnessCloneAsk

/-!
  # Typed slice replies for the x86-64 copy helper

  Checked claims:
  * The modeled response clears exactly the requested bytes and
    preserves all earlier storage outside its private stack.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The explicit runtime model computes the zeroed extent from
the actual capacity and the element size read through AX. -/
def cloneReply (site : CloneArray) (scratch : Memory) (a : State) : Option State :=
  let count := (a.regs 1).toNat
  let stride := readLE a.mem (a.regs 0) 8
  if a.pc = btcdAMD64MakeSliceBase ∧ a.regs 4 = cloneSP ∧
      readLE a.mem cloneSP 8 = btcdAMD64ShallowCopyTxBase + site.link ∧
      a.regs 14 = 0x6000 ∧ (readLE a.mem (a.regs 14 + 16) 8).toNat < cloneSP.toNat ∧
      a.regs 0 = site.kind ∧ stride = word site.width ∧
      readLE a.mem (a.regs 0 + 8) 8 = site.ptrs ∧ a.regs 3 = a.regs 1 ∧ count ≤ site.limit then
    some (resume a (site.address count)
      (LegacyBuffer.clear (clobber a.mem scratch cloneSP)
        (site.address count) (word (stride.toNat * count))))
  else none

/-- The service sees the original permissions at the request. Only the
result has access to the newly allocated range. -/
structure CloneReply (site : CloneArray) (n : Nat) {p : Permissions}
    (space : TxCopy.Allocation p site.base (site.width * n))
    (scratch : Memory) (a b : State) : Prop where
  /-- The request uses this exact descriptor, link and element count. -/
  ask : CloneAsk site n a
  /-- The prior map still covers the caller's live ranges. -/
  before : permissions.Within p
  /-- The descriptor fields are in readable user memory. -/
  typeRead : UserSpan p.readable (a.regs 0) 16
  /-- The width and pointer prefix agree with the selected site. -/
  size : readLE a.mem (a.regs 0) 8 = word site.width ∧
    readLE a.mem (a.regs 0 + 8) 8 = site.ptrs
  /-- The reached guard and return word are both readable. -/
  access : UserSpan p.readable (a.regs 14 + 16) 8 ∧ UserSpan p.readable (a.regs 4) 8
  /-- The private stack excludes the pushed link. -/
  stack : UserSpan p.writable 0x7000 (shaScratch cloneSP)
  /-- The explicit runtime reply supplies the next state. -/
  reply : cloneReply site scratch a = some b
  /-- The caller keeps its frame, thread, segment and earlier memory. -/
  caller : Next.Resumes (bufferKeep cloneSP site.base) a b
  /-- AX returns the actual fresh address or the empty placeholder. -/
  ptr : b.regs 0 = site.address n
  /-- The new permission map retains all previous rights. -/
  prior : p.Within space.grant
  /-- The new storage is aligned, fresh and fully accessible. -/
  fresh : Allocated space.grant (bufferKeep cloneSP site.base) cloneSP (b.regs 0)
    (site.width * n)
  /-- Each newly allocated byte is zero. -/
  clear : ∀ j, j < site.width * n → b.mem (b.regs 0 + word j) = 0

variable {site : CloneArray} {space : TxCopy.Allocation p site.base (site.width * n)}

/-- The response can change scratch and the requested fresh bytes
without changing any earlier caller byte. -/
theorem CloneArray.keeps (small : n ≤ site.limit)
    (space : TxCopy.Allocation p site.base (site.width * n)) (scratch : Memory) :
    Keeps (bufferKeep cloneSP site.base) m
      (LegacyBuffer.clear (clobber m scratch cloneSP)
        (site.address n) (word (site.width * n))) := by
  intro addr alive
  have fresh := returned small space
  have away : ¬ (addr - site.address n).toNat < site.width * n := by
    intro hit
    have here := fresh.1.2.2.2 (addr - site.address n).toNat hit
    rw [BitVec.ofNat_toNat, BitVec.add_comm] at here
    change ¬bufferKeep cloneSP site.base (addr - site.address n + site.address n) at here
    rw [BitVec.sub_add_cancel] at here
    exact here alive
  simp only [LegacyBuffer.clear, LegacyBuffer.replace, size small, ite_eq_right away,
    clobber, ite_eq_right (Nat.not_lt.mpr alive.2)]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
