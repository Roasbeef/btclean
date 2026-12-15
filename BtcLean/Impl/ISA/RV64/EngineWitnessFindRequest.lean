import BtcLean.Impl.ISA.RV64.ExecuteFindReserve
import BtcLean.Impl.ISA.RV64.EngineWitnessPatternFind

/-!
  # The actual RV64 allocation call in findAndDelete

  Checked claims:
  * The nonempty signature encoding leads through the byte
    allocation trampoline to a request for 25 bytes.
  * All stores are confined to the link and argument area.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- The deletion routine reserves 120 bytes below the removal frame. -/
def findSP : Word := patternEntrySP - 120

/-- The request uses the original script length independently of
the size of the pattern. The saved link and arguments are the only
changes to memory. -/
structure FindRequest (f g : State) : Prop where
  /-- The real instructions include the call and its trampoline. -/
  trace : CheckedTrace permissions f g
  /-- The allocator has the measured byte descriptor and capacity. -/
  call : ByteRequest permissions findSP 0x6000 (btcdRV64FindAndDeleteBase + 84) 25 g
  /-- The saved input slots and return link follow the real store order. -/
  mem : g.mem = findSaved f.mem findSP f.regs
  /-- The goroutine's stack bound is intact. -/
  guard : readLE g.mem (0x6000 + 16) 8 = 0x7000

/-- The request leaves the original program and encoded signature
untouched outside the link and argument area. -/
theorem FindRequest.frame (ask : FindRequest f g) : Framed f.mem g.mem findSP 168 := by
  rw [ask.mem]
  exact findSaved_frame

/-- The real allocator call leaves all protected reads unchanged. -/
theorem FindRequest.kept (ask : FindRequest f g) : Core.Heap.Preserved live old 296 f.mem g.mem :=
  fun _ _ held safe => ask.frame _ _ (outside (by decide) (by decide) held safe)

/-- The actual signature push is nonempty, so the callee reaches
the allocator with an empty byte slice and capacity 25. -/
theorem PatternFind.reserve (start : PatternFind h bytes z f)
    (support : StackSetup permissions live old f.mem) (images : EqualCode f.mem)
    (limit : bytes.length ≤ 520) : ∃ g, FindRequest f g := by
  have safe : DisjointRead findSP 168 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have positive : f.regs 14 ≠ 0 := by
    have small := signatureTotal limit
    rw [start.pattern.2.1]
    intro zero
    have nz := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      signaturePush_length limit] at nz
    change _ = 0 at nz
    split_ifs at nz <;> omega
  obtain ⟨u, path, jump, link, sp, thread, ptr, empty, cap, stored⟩ :=
    findReserve (r := f.regs) start.code.1 start.code.2.1 safe (writable (by decide) (by decide))
      (by decide) (start.caller.1.trans (by decide))
      (by rw [start.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [start.caller.2, start.guard, start.caller.1]; decide) positive
  rw [← start.pc] at path
  have frame : Framed f.mem u.mem findSP 168 := by rw [stored]; exact findSaved_frame
  have keep : Core.Heap.Preserved live old 296 f.mem u.mem :=
    fun _ _ h gap => frame _ _ (outside (by decide) (by decide) h gap)
  obtain ⟨g, enter, request, mem⟩ :=
    byteJump (r := u.regs) (support.after keep) (images.byte.after keep) link sp
      (thread.trans start.caller.2) ptr empty (cap.trans start.program.2.1)
  rw [← jump] at enter
  refine ⟨g, path.trans enter, request, mem.trans stored, ?_⟩
  rw [mem]
  exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans start.guard

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
