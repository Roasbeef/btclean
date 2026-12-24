import BtcLean.Impl.ISA.X86.EvalPayloadSequencePoint

/-!
  # Returning to the x86-64 push loop after the depth check

  The position update at +723 writes four bytes. Its conditional jump
  tests the two script pointers, independent of the position count.

  Checked claims:
  * A remaining byte takes the checked path to +490 and increments the
    opcode position once, preserving the reader and all stack storage.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

private theorem positionStep
    (prior : (readLE m (sp + 108#64) 4).truncate 32 = BitVec.ofNat 32 n) :
    (readLE (increment m sp) (sp + 108#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) := by
  rw [increment, Btcd.RiscV.readLE_store32, BitVec.truncate,
    BitVec.setWidth_add _ _ (by decide), ← BitVec.truncate, prior, BitVec.ofNat_add]
  rfl

private theorem positionRead (m : Memory) (sp off : Word) (j : Nat)
    (fits : off.toNat + j ≤ 1856) (safe : off.toNat + j ≤ 108 ∨ 112 ≤ off.toNat) :
    readLE (increment m sp) (sp + off) j = readLE m (sp + off) j := by
  refine DisjointRead.read_store (DisjointRead.atOffsets sp ?_) _ _
  intro i
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  norm_num
  omega

/-- With more bytes remaining, the linked depth-success arm increments
the position once and returns to the first load of the next iteration. -/
theorem Point.advance
    (state : Point p live r m low sp fs err ret stop array count items
      buf cap (base + 723) cursor n bytes s)
    (env : Inputs p live m r base sp low fs err canary data k)
    (prog : Program p m base sp fs err canary ret r data stop suffix)
    (room : bytes.length ≤ cap) (more : cursor.toNat < stop.toNat) :
    ∃ loop, CheckedTrace p s loop ∧
      Point p live r m low sp fs err ret stop array count items
        buf cap (base + 490) cursor (n + 1) bytes loop ∧
      loop.mem = increment s.mem sp := by
  obtain ⟨pc, regs, flags, out, seg⟩ := s
  obtain ⟨site, tls, ⟨rsp, bp, obj⟩, frame, stack, head, reader, iter, pos, active⟩ := state
  dsimp only at site tls rsp bp obj frame stack head reader iter pos active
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
  refine ⟨u, trace, ⟨pc, tls, ⟨(saved 4 (by decide)).trans rsp, (saved 5 (by decide)).trans bp,
    (saved 12 (by decide)).trans obj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, memory⟩
  all_goals rw [memory]
  · apply frame.after (fun _ _ fits gap _ _ => same _ _ fits (by omega))
      (change _ _ (prog.caller.2.1.storeField 108 4 (by decide)))
      (fun _ _ _ gap => change _ _ (gap.storeField 108 4 (by decide)))
    intro a code image exec _
    rw [← memory]
    exact preserve trace image exec
  · exact stack.after stack.reader fun _ _ _ gap => change _ _ (gap _ _ slot)
  · exact head.after fun i hi =>
      change _ _ ((env.reserved.away.flip.storeField 108 4 (by decide)).field i 8 hi)
  · refine ⟨reader.1.after (fun i hi =>
        change _ _ ((DisjointRead.atOffsets sp (dst := 108) (src := 288) (width := 4)
          (count := 24) (by decide)).field i 8 hi)), ?_⟩
    have src := stack.reader.apart (slot.mono fun _ h => .inl (.inl h))
    intro i hi
    exact (change.byte src.flip (hi.trans_le room)).trans (reader.2 i hi)
  · exact (same _ _ (by decide) (by decide)).trans iter
  · exact positionStep pos
  exact (congrArg (BitVec.truncate 32) (same _ _ (by decide) (by decide))).trans active

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
