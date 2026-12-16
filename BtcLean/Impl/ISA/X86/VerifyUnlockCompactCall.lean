import BtcLean.Impl.ISA.X86.VerifyUnlockCompactLive

/-!
  # The three SHA call sites in CompactSize

  An argument lies in the first 24 local bytes. The actual CALL pushes
  its link immediately below them. Those two stores leave the earlier
  receiver state, both register spills and the guard readable.

  Checked claims:
  * The checked writer path gives a complete SHA entry and the actual
    byte slice for any of the three local scalar calls.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

variable {link value : Word} {off len : Nat}

/-- A checked scalar call inside the CompactSize helper. -/
structure CompactCall (s call : State) (link : Word) (data : List UInt8) : Prop where
  /-- The helper executes up to the pinned SHA entry. -/
  path : CheckedTrace permissions s call
  /-- The return link, source, target and stack obey the Write contract. -/
  entry : WriterEntry call compactLink link
  /-- The actual argument registers select the stated bytes. -/
  actual : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = data
  /-- The scalar and the link are the only local changes before the call. -/
  frame : Scan.Framed s.mem call.mem compactLink 32
  /-- All callee-saved general registers are unchanged at entry. -/
  kept : call.regs 3 = s.regs 3 ∧ call.regs 5 = s.regs 5 ∧ call.regs 12 = s.regs 12 ∧
    call.regs 13 = s.regs 13 ∧ call.regs 14 = s.regs 14 ∧ call.regs 15 = s.regs 15

/-- After the checked local store and call, the SHA writer sees the
actual scalar bytes with the original receiver and a fresh nested link. -/
theorem CompactLive.prepare (h : CompactLive start s n bytes)
    (images : CompactImages start.mem)
    (path : CheckedTrace permissions s call)
    (step : AtWrite s.mem coreAMD64WriteCompactSizeBase compactBase s.fsBase s.regs
      (compactBase + word off) len value link call)
    (fits : off + len ≤ 24) (user : link.toNat < 2 ^ 47)
    (actual : ShaReply.argument
      (writeMem s.mem compactBase (compactBase + word off) len value link)
      (compactBase + word off) (word len) = data) :
    CompactCall s call link data := by
  obtain ⟨pc, thread, heap, top, target, src, size, a, b, c, d, e, f⟩ := step
  obtain ⟨code, ex⟩ := (images.after h.frame.span).2
  have read : UserSpan permissions.readable compactBase 24 := readable (by decide)
  have obj : DisjointRead writerContext 104 compactBase 24 :=
    separate (by decide) (by decide) (by decide)
  have low : DisjointRead (scratchAt compactLink) 4104 compactBase 24 :=
    separate (by decide) (by decide) (by decide)
  have count : (call.regs 2).toNat = len := by
    rw [size]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨path, ?_, by rw [heap, src, size]; exact actual, ?_, a, b, c, d, e, f⟩
  · refine writerEntry (.inr rfl) ⟨pc, Eval.preserve path code ex, ex⟩ top ?_ user
      ⟨thread.trans h.thread.1, path.direction.trans h.thread.2⟩ (target.trans h.args.2)
      ?_ ?_ ?_
    · rw [heap, writeMem, compactLink, Scan.read_eight]
    all_goals rw [src, count]
    · exact read.field off len fits
    · exact obj.field off len fits
    exact low.field off len fits
  intro addr k gap
  have cell := (gap.storeField 8 24 (by decide)).storeField off len fits
  have back : DisjointRead compactLink 8 addr k := by
    simpa using gap.storeField 0 8 (by decide)
  rw [heap]
  exact (back.read_store ..).trans (cell.read_store ..)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
