import BtcLean.Impl.ISA.X86.EngineWitnessStripReply
import BtcLean.Impl.ISA.X86.ExecuteStripExit

/-!
  # Reentering the separator filter

  Checked claims:
  * Each nonseparator reaches the next tokenizer call with exactly
    the published cursor and unchanged output buffer.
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

variable {token : Script.Token} {rest : List UInt8}

/-- Reading the current opcode from the published record selects
another checked call at the first byte of the unread suffix. -/
theorem StripReply.resume (answer : StripReply ptr code s t 1)
    (published : Published s.mem t.mem stripTok ptr btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier code pos 25 token rest)
    (skip : token.opcode ≠ 171) :
    ∃ u, CheckedTrace permissions t u ∧ StripFrame t.mem u.mem ∧
      u.fsBase = t.fsBase ∧ StripAt ptr code (code.length - rest.length) u := by
  have image := answer.view.strip
  obtain ⟨top, old, gor, l, h⟩ := answer.caller
  obtain ⟨_, a, first, pc, mem, sp, bp, g, lo, hi, tls⟩ :=
    stripTest (r := t.regs) (f := t.flags) (fs := t.fsBase) image.1 image.2.1
      (readable (by decide)) top answer.result published.2.2.2.2.1
      (recordAccess (readable (by decide)) _) (answer.view.tables.2 _).1
      answer.slots.2.2.2.2.2 skip
  rw [← answer.pc] at first
  obtain ⟨nil, one, two⟩ := answer.empty
  obtain ⟨_, b, second, start, heap, ready, sb, sg, sl, sh, st⟩ :=
    stripAgain (r := a.regs) (f := a.flags) (fs := a.fsBase) image.1 image.2.1
      (readable (by decide)) sp nil one two
  rw [← pc, ← mem] at second
  have loop : StripLoop b := ⟨start, ready, sb.trans (bp.trans old), sg.trans (g.trans gor),
    sl.trans (lo.trans l), sh.trans (hi.trans h)⟩
  obtain ⟨u, push⟩ := loop.invoke (by rw [heap]; exact image.1) image.2.1
  have frame := push.frame
  rw [heap] at frame
  exact ⟨u, first.trans (second.trans push.trace), frame, push.caller.2.2.2.1.trans (st.trans tls),
    push.state (by rw [heap]; exact answer.view) (by rw [heap]; exact answer.slots)
      (by rw [heap]; exact published.2.2.1)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
