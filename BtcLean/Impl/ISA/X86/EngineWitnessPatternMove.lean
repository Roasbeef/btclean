import BtcLean.Impl.ISA.X86.EngineWitnessPatternHeader
import BtcLean.Impl.ISA.X86.ExecutePatternCall

/-!
  # The actual call for copying the signature after its header

  Checked claims:
  * With the saved capacity equal to the total size the checked
    path reaches the move without any intervening growth call.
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

/-- The linked move is entered with the allocated backing array,
the original source pointer and the complete payload length. -/
structure PatternMove (signature : Script.Token) (j o dest : State) : Prop where
  /-- The trace includes the capacity test and call. -/
  trace : CheckedTrace permissions o dest
  /-- The instruction at the callee PC is still to be executed. -/
  pc : dest.pc = btcdAMD64MemmoveBase
  /-- AX skips the header and BX points at the full signature. -/
  args : dest.regs 0 = patternPtr + word (signatureHeader signature.data).length ∧
    dest.regs 3 = j.regs 7 ∧ dest.regs 1 = word signature.data.length
  /-- The saved caller registers and TLS context survive. -/
  stack : dest.regs 4 = patternAllocSP ∧ dest.regs 5 = o.regs 5 ∧
    dest.regs 14 = o.regs 14 ∧ dest.fsBase = o.fsBase ∧
    dest.regs 46 = o.regs 46 ∧ dest.regs 47 = o.regs 47
  /-- The result saves and the +325 link are the only writes. -/
  mem : dest.mem = storeLE 8 (patternResults o.mem patternAllocSP patternPtr
    (word (Script.pushEncoding signature.data).length)) patternAllocSP
    (btcdAMD64PushEncodingBase + 325)

/-- All four writes lie in the lower 88 bytes of the encoder frame. -/
theorem PatternMove.frame (move : PatternMove signature j o dest) :
    Framed o.mem dest.mem patternAllocSP 88 := by
  rw [move.mem]
  intro a n gap
  have slot : DisjointRead patternAllocSP 8 a n := gap.storeField 0 8 (by decide)
  rw [slot.read_store]
  exact patternResults_frame _ _ gap

/-- The real writer registers supply the capacity test, saved result
and arguments at the linked memmove. -/
theorem PatternHeader.move (fill : PatternHeader signature g o)
    (src : readLE o.mem (patternAllocSP + 104) 8 = j.regs 7)
    (limit : signature.data.length ≤ 520) : ∃ dest, PatternMove signature j o dest := by
  obtain ⟨pc, ptr, width, cap, len, rsp, _⟩ := fill.state
  have image := fill.code.code 1 rfl
  have size : o.regs 1 + o.regs 7 = o.regs 2 := by
    rw [width, len, cap, patternTotal limit]
  obtain ⟨_, u, test, site, heap, tls, regs⟩ := patternRoom (f := o.flags)
    (fs := o.fsBase) image.1 image.2.1 size
  rw [← pc] at test
  have top : u.regs 4 = patternAllocSP + 8 := by rw [regs]; exact rsp
  have count : u.regs 3 = u.regs 2 := by rw [regs]; rfl
  obtain ⟨_, dest, path, next, addr, from', n, stack, bp, goroutine, fs, lo, hi, stored⟩ :=
    patternCall (r := u.regs) (f := u.flags) (fs := u.fsBase) (heap.symm ▸ image.1) image.2.1
      (writable (by decide) (by decide)) (readable (by decide)) top count
  rw [← site] at path
  rw [regs] at addr n bp goroutine lo hi stored
  rw [heap, src] at from'
  have buf : put o.regs 3 (o.regs 2) 0 = patternPtr := ptr
  have size' : put o.regs 3 (o.regs 2) 2 = word (Script.pushEncoding signature.data).length := cap
  rw [heap, buf, size'] at stored
  exact ⟨dest, test.trans path, next, ⟨addr.trans (congrArg₂ (· + ·) ptr width), from',
    n.trans len⟩, ⟨stack, bp, goroutine, fs.trans tls, lo, hi⟩, stored⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
