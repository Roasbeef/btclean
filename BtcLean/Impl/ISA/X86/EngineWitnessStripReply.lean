import BtcLean.Impl.ISA.X86.EngineWitnessStripAccess

/-!
  # The checked tokenizer response inside removeOpcodeRaw

  Checked claims:
  * Each nonempty parse yields the actual published record and suffix.
  * Exhaustion returns zero to the same link, with the caller intact.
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

variable {bit : Word} {tok : Script.Token} {rest : List UInt8}

/-- The real Next return restores the filter's stack and exposes
its Boolean together with the original external memory. -/
structure StripReply (ptr : Word) (code : List UInt8) (s t : State) (bit : Word) : Prop where
  /-- The last instruction is the linked RET. -/
  ret : Returns permissions s (· = t)
  /-- The test of the result byte is next. -/
  pc : t.pc = btcdAMD64RemoveOpcodeRawBase + 198
  /-- The Go frame and reserved registers are restored. -/
  caller : t.regs 4 = stripSP + 8 ∧ t.regs 5 = stripSP + 192 ∧ t.regs 14 = 0x6000 ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The TLS base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The actual return register supplies the Boolean. -/
  result : t.regs 0 = bit
  /-- Only the nested caller frames could have changed. -/
  frame : StripFrame s.mem t.mem
  /-- The program, code and tables are unchanged. -/
  view : StripView ptr code t.mem
  /-- The original header and both caller words are intact. -/
  slots : StripSlots ptr code t.mem
  /-- The output header remains nil. -/
  empty : StripNil t.mem

private theorem reply (call : StripAt ptr code pos s)
    (ret : Returns permissions s (· = t)) (pc : t.pc = readLE s.mem (s.regs 4) 8)
    (sp : t.regs 4 = s.regs 4 + 8) (bp : t.regs 5 = s.regs 5)
    (g : t.regs 14 = s.regs 14) (tls : t.fsBase = s.fsBase)
    (lo : t.regs 46 = s.regs 46) (hi : t.regs 47 = s.regs 47)
    (result : t.regs 0 = bit) (kept : Next.Preserves s.regs s.mem t.mem) :
    StripReply ptr code s t bit := by
  obtain ⟨top, saved, thread, l, h⟩ := call.caller
  unfold Next.Preserves at kept
  rw [call.receiver, top] at kept
  rw [top, call.link] at pc
  rw [top] at sp
  have frame : StripFrame s.mem t.mem := fun a n gap =>
    kept a n (gap.storeField 200 88 (by decide)) (gap.storeField 104 8 (by decide))
      (gap.storeField 120 8 (by decide)) (gap.storeField 72 8 (by decide))
  refine ⟨ret, pc, ⟨sp, bp.trans saved, g.trans thread, lo.trans l, hi.trans h⟩,
    tls, result, frame, call.view.after frame, ?_, ?_⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only [StripSlots, kept]
    exact call.slots
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [StripNil, kept]
  exact call.empty

/-- A successful read publishes its exact record and remaining suffix. -/
theorem StripAt.read (call : StripAt ptr code pos s) (lt : pos < code.length)
    (parsed : Script.Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest)) :
    ∃ t, StripReply ptr code s t 1 ∧
      Published s.mem t.mem stripTok ptr btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier code pos 25 tok rest := by
  obtain ⟨last, t, path, decoded, step, pc, sp, bp, g, tls, l, h, bit, keep, _, pub, _⟩ :=
    Next.checked_readSlice (call.access lt) s.flags s.fsBase parsed
  rw [← call.pc] at path
  rw [call.receiver] at pub
  exact ⟨t, reply call ⟨last, t, path, decoded, step, rfl⟩ pc sp bp g tls l h bit keep, pub⟩

/-- At the exact terminal position the tokenizer returns zero without reading past it. -/
theorem StripAt.done (call : StripAt ptr code code.length s) :
    ∃ t, StripReply ptr code s t 0 := by
  obtain ⟨top, _, gor, _⟩ := call.caller
  obtain ⟨last, t, path, decoded, step, pc, sp, bp, g, tls, l, h, bit, mem⟩ :=
    Next.checked_stopped s.regs s.flags s.mem s.fsBase call.entry call.view.tokenizer.1
      (by rw [gor, call.view.guard, top]; decide)
      (by rw [top]; exact separate (by decide) (by decide +kernel) (by decide +kernel))
      (by rw [top, call.receiver]; exact separate (by decide) (by decide) (by decide))
      (by rw [top, call.link]; decide)
      (by rw [call.receiver]
          exact stopped_at_end call.input.view (call.view.size.2.trans_lt (by decide)) le_rfl)
  rw [← call.pc] at path
  refine ⟨t, reply call ⟨last, t, path, decoded, step, rfl⟩ pc sp bp g tls l h bit ?_⟩
  intro a n _ gap _ _
  rw [mem]
  exact gap.read_store _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
