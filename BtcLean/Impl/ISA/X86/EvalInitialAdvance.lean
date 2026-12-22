import BtcLean.Impl.ISA.X86.EvalInitialZero
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceLoop

/-!
  # Entering the second push with an occupied null slot

  The position update changes a single four-byte field. The reader
  and first signature header remain null while the cursor already
  points to the key token.

  Checked claims:
  * The checked loop continuation reaches the next reader site.
  * The occupied header, caller and null reader are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

private theorem positionRead (m : Memory) (sp off : Word) (j : Nat)
    (fits : off.toNat + j ≤ 1856) (safe : off.toNat + j ≤ 108 ∨ 112 ≤ off.toNat) :
    readLE (increment m sp) (sp + off) j = readLE m (sp + off) j := by
  refine DisjointRead.read_store (DisjointRead.atOffsets sp ?_) _ _
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  norm_num
  omega

/-- With a remaining key, the linked position update reaches the
next iteration and preserves the occupied null item. -/
theorem AfterZero.advance
    (state : AfterZero p live r m low sp fs err ret stop array (base + 723) cursor s)
    (env : Inputs p live m r base sp low fs err canary data k)
    (prog : Program p m base sp fs err canary ret r data stop suffix)
    (more : cursor.toNat < stop.toNat) :
    ∃ loop, CheckedTrace p s loop ∧
      AfterZero p live r m low sp fs err ret stop array (base + 490) cursor loop := by
  obtain ⟨pc, regs, flags, out, seg⟩ := s
  obtain ⟨addr, tls, ⟨rsp, bp, obj⟩, frame, alloc, head, empty, reader, iter, active⟩ := state
  dsimp only at addr tls rsp bp obj frame head empty reader iter active
  subst pc seg
  have image := frame.mapped prog.ready.text prog.ready.exec env.reserved.image
  have code := region_mapped image 0 2048
  have ex := region_span prog.ready.exec
    (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨_, u, trace, pc, memory, tls, saved⟩ :=
    Eval.advance (f := flags) (fs := fs) code bp prog.access prog.write
      (prog.ready.exec.2 8080 (by decide +kernel)).1 ex
  rw [iter, frame.last, ite_eq_left more] at pc
  have slot := env.reserved.frame.field 108 4 (by decide)
  have change : Scan.Framed out (increment out sp) (sp + 108#64) 4 :=
    fun _ _ gap => gap.read_store _ _
  have same := positionRead out sp
  refine ⟨u, trace, pc, tls, ⟨(saved 4 (by decide)).trans rsp, (saved 5 (by decide)).trans bp,
    (saved 12 (by decide)).trans obj⟩, ?_, alloc, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [memory]
  · apply frame.after (fun _ _ fits gap _ _ => same _ _ fits (by omega))
      (change _ _ (prog.caller.2.1.storeField 108 4 (by decide)))
      (fun _ _ _ gap => change _ _ (gap.storeField 108 4 (by decide)))
    intro a code image exec _
    rw [← memory]
    exact preserve trace image exec
  · exact head.after fun i hi =>
      change _ _ ((env.reserved.away.flip.storeField 108 4 (by decide)).field i 8 hi)
  · have fresh : DataAllocation live p array 24 := alloc
    exact empty.after fun i hi => change _ _ ((fresh.apart slot).flip.field i 8 hi)
  · exact reader.after fun i hi =>
      change _ _ ((DisjointRead.atOffsets sp (dst := 108) (src := 288) (width := 4)
        (count := 24) (by decide)).field i 8 hi)
  · exact (same _ _ (by decide) (by decide)).trans iter
  exact (congrArg (BitVec.truncate 32) (same _ _ (by decide) (by decide))).trans active

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
