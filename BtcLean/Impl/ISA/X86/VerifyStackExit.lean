import BtcLean.Impl.ISA.X86.VerifyStackPublish
import BtcLean.Impl.ISA.X86.EvalLimit

/-!
  # The x86-64 interpreter's return after a final signature check

  OP_CHECKSIG is the last opcode of the locking script. The loop ends, the
  interpreter clears the status word, releases its reader and returns to
  VerifyScript with the decision on the stack.

  Checked claims:
  * The stack passes the depth test with one item.
  * The loop ends because the cursor equals the end of the script.
  * The caller's registers are restored and the result is success.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers reader)
open KeyHash (flagMemory)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {empty : Bool} {s b c t z w out : State} {a p q : Word}
  {capacity next k cap : Nat} {ok : Bool}

/-- The run from the depth test `z` to the verifier's next instruction. -/
structure Exited (cap : Nat) (z out : State) : Prop where
  /-- The interpreter leaves its loop, releases the reader and returns. -/
  path : ∃ t back, CheckedTrace permissions z t ∧
    Eval.Payload.ViaDelete permissions (fun _ => True) respond coreAMD64EvalScriptBase sp
      (reader cap) cap t back ∧ Returns permissions back (· = out)
  /-- Control is at the instruction after the verifier's second call. -/
  pc : out.pc = coreAMD64VerifyScriptBase + 523
  /-- The thread base is unchanged. -/
  tls : out.fsBase = 0x6000
  /-- The script ran without an error. -/
  success : out.regs 0 = 1
  /-- The status word is clear. -/
  status : (readLE out.mem (registers 9) 4).truncate 32 = 0
  /-- Only the link, the opcode position and the status word have changed. -/
  reads : ∀ a k, a.toNat + k ≤ 2 ^ 64 → DisjointRead (sp - 8) 8 a k →
    DisjointRead (sp + 108#64) 4 a k →
    DisjointRead (registers 9) 4 a k → readLE out.mem a k = readLE z.mem a k

/-- From the opcode's dispatch to the depth test the frame keeps its slots,
apart from three that the opcode uses. -/
theorem Decided.slot (h : Decided ok next b z) (popped : Popped signature key p q next w b)
    (reply : Reply ok c w) (few : next ≤ 2000) (off : Word) (n : Nat)
    (fit : off.toNat + n ≤ 1984) (one : off.toNat + n ≤ 56 ∨ 64 ≤ off.toNat)
    (two : off.toNat + n ≤ 100 ∨ 104 ≤ off.toNat)
    (three : off.toNat + n ≤ 178 ∨ 179 ≤ off.toNat) :
    readLE z.mem (sp + off) n = readLE c.mem (sp + off) n := by
  have base : sp.toNat = 0x275c0 := rfl
  have place := Core.SequencePool.headers_nat few
  have loc : (sp + off).toNat = sp.toNat + off.toNat := by
    rw [BitVec.toNat_add]
    omega
  have link : (sp - 8).toNat + 8 = sp.toNat := by decide
  have finish : (sp + 1984#64 + 8).toNat = sp.toNat + 1992 := by decide
  have byte : (Core.SequencePool.payload 2).toNat = 0x4000800 := by decide
  have low : DisjointRead (sp - 8) 8 (sp + off) n :=
    separate (by omega) (by omega) (.inl (by omega))
  have high : DisjointRead (sp + 1984#64 + 8) 8 (sp + off) n :=
    separate (by omega) (by omega) (.inr (by omega))
  rw [h.reads _ _ low high (separate (by omega) (by omega) (.inr (by omega)))
      (separate (by omega) (by omega) (.inr (by omega))), popped.reads _ _ low high,
    reply.reads.slot off n (by omega) one two three]

/-- The interpreter returns after the last opcode. -/
theorem Decided.exit (h : Decided ok next b z) (popped : Popped signature key p q next w b)
    (reply : Reply ok c w)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (at' : Handled flags pk token capacity items next s c t) (small : pk.length ≤ 10000)
    (last : data + word token.byteSize + 1 = data + word pk.length)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    ∃ out, Exited token.data.length z out ∧ GetOp.Restored s.regs out.regs := by
  have few := at'.most
  have place := Core.SequencePool.headers_nat few
  have frame := at'.point.frame
  have slot (off : Word) (n : Nat) (fit : off.toNat + n ≤ 1984)
      (one : off.toNat + n ≤ 56 ∨ 64 ≤ off.toNat) (two : off.toNat + n ≤ 100 ∨ 104 ≤ off.toNat)
      (three : off.toNat + n ≤ 178 ∨ 179 ≤ off.toNat) :
      readLE z.mem (sp + off) n = readLE c.mem (sp + off) n :=
    h.slot popped reply few off n fit one two three
  have high {a : Word} {k : Nat} (hi : 0x50000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000) :
      readLE z.mem a k = readLE (flagMemory m empty sig pk) a k := by
    have link : DisjointRead (sp - 8) 8 a k :=
      separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1))
    have finish : DisjointRead (sp + 1984#64 + 8) 8 a k :=
      separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1))
    rw [h.reads a k link finish (separate (by omega) (by omega) (.inr (by omega)))
      (separate (by decide) (by omega) (.inr (hi.2.trans (by decide)))),
      popped.reads a k link finish, reply.reads.static lock at' hi]
  have code := (opcodeCode (sig := sig) m empty small).after (heap := z.mem) fun a k hi => high hi
  have near := region_mapped code.text 0 2048
  have fetch := region_span evalEx (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at near fetch
  have dst := lock.call.2.2.2.2.2.1
  have alt := (slot 320 8 (by decide) (by decide) (by decide) (by decide)).trans frame.alt
  have endAlt := (slot 328 8 (by decide) (by decide) (by decide) (by decide)).trans frame.endAlt
  have run := Eval.limit (n := 1) (k := 0) (fs := z.fsBase) (f := z.flags) near h.regs.2.1
    (readable (by decide)) (readable (by decide))
    ((slot 160 8 (by decide) (by decide) (by decide) (by decide)).trans (frame.stack.trans dst))
    h.header.1 h.header.2.1 alt endAlt (by decide) (by decide) (by decide) fetch
  rw [← h.pc] at run
  obtain ⟨_, x, path, pc, mem, tls, keep⟩ := run
  have pc : x.pc = coreAMD64EvalScriptBase + 723 := pc
  have err : registers 9 ≠ 0 := by decide
  have vec := at'.point.reader.1
  have cursor : readLE z.mem (sp + 184#64) 8 = readLE z.mem (sp + 144#64) 8 := by
    rw [slot 184#64 8 (by decide) (by decide) (by decide) (by decide),
      slot 144#64 8 (by decide) (by decide) (by decide) (by decide),
      at'.point.iter, frame.last, last]
  have run := Eval.reportBalanced (f := x.flags) (fs := x.fsBase) code.text evalEx
    (readable (by decide)) (writable (by decide) (by decide))
    ((slot 152 8 (by decide) (by decide) (by decide) (by decide)).trans frame.slot)
    ((slot 66 1 (by decide) (by decide) (by decide) (by decide)).trans frame.one)
    ((slot 288 8 (by decide) (by decide) (by decide) (by decide)).trans vec.1) alt endAlt
    (fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩)
    ((keep 4 (by decide)).trans h.regs.1) ((keep 5 (by decide)).trans h.regs.2.1) cursor
    ((congrArg (·.truncate 32)
      (slot 96 4 (by decide) (by decide) (by decide) (by decide))).trans frame.depth)
  rw [← mem, ← pc] at run
  obtain ⟨_, y, steps, cleanup⟩ := run
  have limit : readLE (Eval.reportSuccess (Eval.increment x.mem sp) (registers 9))
      (sp + 304#64) 8 = reader token.data.length + word token.data.length := by
    rw [Eval.final_read (separate (by decide) (by decide) (by decide))
      (fun _ => separate (by decide) (by decide) (by decide)), mem]
    exact (slot 304 8 (by decide) (by decide) (by decide) (by decide)).trans vec.2.2
  have nonnull : reader token.data.length ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [Core.SequencePool.reader_nat pos size] at this
    simp at this
  obtain ⟨back, via, loc, seg, top, bp, yes, still⟩ :=
    Eval.Payload.release (low := low) (live := fun _ => True) (by rw [mem]; exact code.text) evalEx
      (by rw [mem]; exact code.delete) (executable (by decide) (by decide +kernel))
      (readable (by decide)) rfl (by decide) (readable (by decide))
      (writable (by decide) (by decide)) steps cleanup nonnull limit (readerRelease _ _)
  have all : ∀ a k, a.toNat + k ≤ 2 ^ 64 → DisjointRead (sp - 8) 8 a k →
      DisjointRead (sp + 108#64) 4 a k →
      DisjointRead (registers 9) 4 a k → readLE back.mem a k = readLE z.mem a k := by
    intro a k fit link position status
    rw [still a k ⟨fit, fun _ _ => trivial⟩ link, Eval.final_read position fun _ => status, mem]
  have saved : Eval.Retained permissions back.mem sp 0x6000
      (0 + coreAMD64VerifyScriptBase + 523) s.regs := by
    have field (off : Word) (fit : off.toNat + 8 ≤ 1984) (lo : 179 ≤ off.toNat) :
        readLE back.mem (sp + off) 8 = readLE c.mem (sp + off) 8 := by
      have loc : (sp + off).toNat = 0x275c0 + off.toNat := by
        rw [BitVec.toNat_add, show sp.toNat = 0x275c0 from rfl]
        omega
      have one : (sp - 8).toNat + 8 = 0x275c0 := by decide
      have two : (sp + 108#64).toNat = 0x275c0 + 108 := by decide
      have three : (registers 9).toNat + 4 ≤ 0x275c0 := by decide
      rw [all _ _ (by omega) (separate (by omega) (by omega) (by omega))
          (separate (by omega) (by omega) (by omega)) (separate (by omega) (by omega) (by omega)),
        slot off 8 fit (by omega) (by omega) (by omega)]
    have guard : readLE back.mem (0x6000 + 40) 8 = readLE c.mem (0x6000 + 40) 8 := by
      have link : DisjointRead (sp - 8) 8 (0x6000 + 40) 8 :=
        separate (by decide) (by decide) (by decide)
      have finish : DisjointRead (sp + 1984#64 + 8) 8 (0x6000 + 40) 8 :=
        separate (by decide) (by decide) (by decide)
      have item : DisjointRead (headers next) 24 (0x6000 + 40) 8 :=
        separate (by omega) (by decide) (.inr (le_trans (by decide)
          (by omega : 0x4200000 ≤ (headers next).toNat)))
      rw [all _ _ (by decide) link (separate (by decide) (by decide) (by decide))
          (separate (by decide) (by decide) (by decide)),
        h.reads _ _ link finish item (separate (by decide) (by decide) (by decide)),
        popped.reads _ _ link finish,
        reply.reads _ _ (by decide) (separate (by decide) (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))
          (separate (by decide) (by decide) (by decide))]
    obtain ⟨r5, r15, r14, r13, r12, r3, tlsRead, canary, linkRead, link, user⟩ := frame.saved
    simp (disch := decide) only [Eval.Retained, field, guard]
    exact ⟨r5, r15, r14, r13, r12, r3, tlsRead, canary, linkRead, link, user⟩
  have code := code.after (heap := back.mem) fun a k hi =>
    all a k (by omega) (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
      (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
      (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
  have near := region_mapped code.text 0 2048
  rw [BitVec.add_zero, ← Eval.body_eq] at near
  have thread : back.fsBase = 0x6000 := seg.trans (tls.trans h.tls)
  have run := Eval.retireAfter (f := back.flags) true near (readable (by decide))
    lock.call.2.2.1 saved bp yes fetch
  rw [← loc, ← thread] at run
  obtain ⟨before, out, trace, dec, final, pc, tls, restored, one, mem'⟩ := run
  refine ⟨out, ⟨⟨x, back, path, via, before, out, trace, dec, final, rfl⟩, by simpa using pc,
    tls.trans thread, one, ?_, fun a k fit link position status => ?_⟩, restored⟩
  · rw [mem', still _ _ ⟨by decide, fun _ _ => trivial⟩
      (separate (by decide) (by decide) (by decide)),
      Eval.reportSuccess, ite_eq_right err, Btcd.RiscV.readLE_store32]
    rfl
  rw [mem', all a k fit link position status]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
