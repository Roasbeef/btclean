import BtcLean.Impl.ISA.X86.EngineWitnessCloneReady

/-!
  # The selected transaction's first allocation call

  Checked claims:
  * The reached request uses the exact input count as length and
    capacity, the measured descriptor and the checked +82 link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

variable {code : List UInt8} {pos : Nat}

/-- The first request at runtime.makeslice, before any allocator
response or added data permissions. -/
structure CloneRequest (body : TxBody) (a b : State) : Prop where
  /-- The copy helper executes directly from the earlier entry. -/
  trace : CheckedTrace permissions a b
  /-- Control reaches the linked runtime function. -/
  pc : b.pc = btcdAMD64MakeSliceBase
  /-- The caller and reserved registers are still the same. -/
  caller : b.regs 4 = cloneSP ∧ b.regs 5 = cloneSP + 232 ∧ b.regs 14 = 0x6000 ∧
    b.fsBase = a.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0
  /-- Both length words come from this transaction's input header. -/
  args : b.regs 0 = 0x9e8660 ∧ b.regs 3 = word body.inputs.val.length ∧
    b.regs 1 = word body.inputs.val.length
  /-- The actual return word names the next helper instruction. -/
  link : readLE b.mem cloneSP 8 = btcdAMD64ShallowCopyTxBase + 82
  /-- The only further writes are the input count and return link. -/
  mem : b.mem = storeLE 8 (storeLE 8 (cloneInitial a.mem) (cloneSP + 64)
    (word body.inputs.val.length)) cloneSP (btcdAMD64ShallowCopyTxBase + 82)
  /-- The target image is live before a response is considered. -/
  alloc : Loaded live old b.mem btcdAMD64MakeSliceBase btcdAMD64MakeSlice
    (UserSpan permissions.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size)

/-- The first pointer-table request reads the count from the original
engine transaction and reaches runtime.makeslice with no service step. -/
theorem CloneAt.request (entry : CloneAt body i method ptr code t a) :
    ∃ b, CloneRequest body a b := by
  obtain ⟨c, path, loc, sp, bp, g, fs, l, h, tx, mem⟩ := entry.ready
  obtain ⟨image, ex, _⟩ := entry.clone
  obtain ⟨_, b, step, pc, top, old, gor, tls, lo, hi, typ, len, cap, push⟩ :=
    cloneReserve (f := c.flags) (fs := c.fsBase) (Eval.preserve path image ex) ex
      (writable (by decide) (by decide)) (by rw [tx]; exact readable (by decide)) sp
  rw [← loc] at step
  have count : readLE c.mem (c.regs 0 + 16) 8 = word body.inputs.val.length := by
    rw [tx, mem, cloneInitial_frame _ _ (separate (by decide) (by decide) (by decide)),
      ← entry.call.arg]
    have original := entry.tx.ins.2.1
    rw [BitVec.add_assoc] at original
    exact original
  rw [count, mem] at push
  refine ⟨b, path.trans step, pc, ⟨top, old.trans bp, gor.trans g, tls.trans fs,
    lo.trans l, hi.trans h⟩, ⟨typ, len.trans count, cap.trans count⟩, ?_, push, ?_⟩
  · rw [push, readLE_store64]
  apply entry.alloc.after
  intro addr n live gap
  have safe : DisjointRead cloneSP 256 addr n := outside (by decide) (by decide) live gap
  have link : DisjointRead cloneSP 8 addr n := by simpa using safe.storeField 0 8 (by decide)
  erw [push, link.read_store, (safe.storeField 64 8 (by decide)).read_store,
    cloneInitial_frame _ _ safe]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
