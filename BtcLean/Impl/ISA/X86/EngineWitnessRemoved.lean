import BtcLean.Impl.ISA.X86.EngineWitnessFindReturned

/-!
  # The two x86-64 signature-removal returns

  Checked claims:
  * The saved script length is the original program's 25 bytes.
  * The actual base verifier receives the independent script code
    and the deletion bit in the low byte of RDI.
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

/-- The encoder's original length word survives the second call's
saves and each admissible allocation response. -/
theorem FindRequest.original (ask : FindRequest z3 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) scratch a b)
    (find : PatternFind j h bytes z2 z3) (out : PatternOutput j bytes z1 z2) :
    readLE b.mem (patternSP + 80) 8 = 25 := by
  have preserved : readLE b.mem (patternSP + 80) 8 = readLE a.mem (patternSP + 80) 8 :=
    answer.keeps.read (bufferCaller (by decide) (by decide) (by decide))
  rw [preserved, ask.frame _ _ (separate (by decide) (by decide) (by decide)),
    find.mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact out.program.2.1

/-- Both checked epilogues return to the original verifier with the
measured script result and change flag. -/
structure Removed (h bytes : List UInt8) (s t : State) : Prop where
  /-- The same scan feeds the removal caller's own linked RET. -/
  trace : ∃ u, FindReturned h bytes s u ∧ Returns permissions u (· = t)
  /-- The output and scanner scratch bound all writes since scan entry. -/
  frame : FindFrame s.mem t.mem
  /-- The verifier resumes at its actual continuation. -/
  pc : t.pc = btcdAMD64BaseSigVerifierVerifyBase + 69
  /-- The saved frame and thread return with their original values. -/
  caller : t.regs 4 = removalSP + 8 ∧ t.regs 5 = removalSP + 160 ∧
    t.regs 14 = 0x6000 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The result retains the chosen address and full backing capacity. -/
  result : t.regs 0 = (if bytes = h then deletedPtr else 0x9000) ∧
    t.regs 3 = word (keyHashCode h bytes).length ∧ t.regs 1 = 25
  /-- The actual returned byte slice has the independently specified contents. -/
  program : ShaReply.argument t.mem (t.regs 0) (t.regs 3) = keyHashCode h bytes
  /-- The low byte records whether the full signature equals the commitment. -/
  bit : (t.regs 7).truncate 8 = if bytes = h then 1 else 0

/-- The checked length comparison uses the same saved argument and
returned slice, followed by the actual base verifier continuation. -/
theorem FindReturned.back (done : FindReturned h bytes s u)
    (oldLen : readLE s.mem (patternSP + 80) 8 = 25) : ∃ t, Removed h bytes s t := by
  have size : readLE u.mem (patternSP + 80) 8 = 25 :=
    (done.frame _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans oldLen
  have image := done.view.code.code 4 rfl
  obtain ⟨last, t, trace, decoded, step, next, sp, bp, g, _, lo, hi, mem, ax, bx, cx, bit⟩ :=
    removalReturn (r := u.regs) (fs := u.fsBase) (f := u.flags) image.1 image.2.1
      (readable (by decide)) done.caller.1 done.view.slots.2.2.2.1 size
  rw [← done.pc] at trace
  refine ⟨t, ⟨u, done, last, t, trace, decoded, step, rfl⟩, by rw [mem]; exact done.frame,
    next, ⟨sp.trans (by decide), bp.trans done.view.slots.2.2.1,
      g.trans done.caller.2.2.1, lo.trans done.caller.2.2.2.1, hi.trans done.caller.2.2.2.2⟩,
    ⟨ax.trans done.base, bx.trans done.size.1, cx.trans done.size.2⟩, ?_, ?_⟩
  · rw [mem, ax, bx]
    apply ShaReply.reads done.size.1 _ done.stored
    unfold keyHashCode
    split
    · decide
    rw [keyHashLength done.view.size]; decide
  rw [bit, done.size.1, keyHashCode]
  split
  · decide
  rw [keyHashLength done.view.size]; decide

/-- Every reached initial cursor returns through both calls with the
actual script code and the deletion bit for the same inputs. -/
theorem FindAt.removed (state : FindAt h bytes 0 0 [] false s)
    (pattern : PatternOutput j bytes z1 z2) (find : PatternFind j h bytes z2 z3)
    (ask : FindRequest z3 a)
    (grant : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) scratch a b)
    (same : s.mem = b.mem) : ∃ t, Removed h bytes s t := by
  have oldLen := ask.original grant find pattern
  rw [← same] at oldLen
  obtain ⟨u, ret⟩ := state.returned
  exact ret.back oldLen

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
