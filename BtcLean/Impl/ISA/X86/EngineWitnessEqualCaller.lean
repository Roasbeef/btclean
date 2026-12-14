import BtcLean.Impl.ISA.X86.EngineWitnessEqualKept

/-!
  # The linked x86-64 EQUALVERIFY caller

  Checked claims:
  * The handler leaves the original opcode and Step return slots intact.
  * At the dispatcher continuation the tokenizer and all other active
    engine fields except the main depth retain their charged values.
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

/-- These caller reads agree with the charged dispatch even after
the CALL itself has pushed its link. -/
theorem EqualKept.caller (kept : EqualKept s.mem y.mem)
    (link : s.mem = storeLE 8 w.mem (dupBase (child old) + 128)
      (btcdAMD64DispatchOpcodeBase + 1541))
    (off n : Nat) (fit : off + n ≤ 440) :
    readLE y.mem (child old + word off) n = readLE w.mem (child old + word off) n := by
  have span : RV64.Span (prior 2) (child old) 440 := priorSpan (by decide)
  have clear : DisjointRead 0x7000 ((child old).toNat - 0x7000) (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have depth : DisjointRead (window 0 + 296) 8 (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have push : DisjointRead (dupBase (child old) + 128) 8 (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  rw [kept _ _ (span.field off n fit) (clear.field off n fit) (depth.field off n fit), link]
  exact (push.field off n fit).read_store ..

/-- All engine slots outside the main depth field survive. -/
theorem EqualKept.engine (kept : EqualKept s.mem y.mem)
    (earlier : ∀ off n : Nat, off + n ≤ 440 →
      readLE s.mem (window 0 + word off) n = readLE w.mem (window 0 + word off) n)
    (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
    (away : ∀ j : Fin n, 8 ≤ (off + word j.val - 296).toNat) :
    readLE y.mem (window 0 + off) n = readLE w.mem (window 0 + off) n := by
  have span : RV64.Span (prior 2) (window 0) 440 := priorSpan (by decide)
  have clear : DisjointRead 0x7000 ((child old).toNat - 0x7000) (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have depth : DisjointRead (window 0 + 296) 8 (window 0 + off) n :=
    DisjointRead.atOffsets _ away
  have eq := earlier off.toNat n fits
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  exact (kept _ _ (by simpa using span.field off.toNat n fits)
    (by simpa using clear.field off.toNat n fits) depth).trans eq

/-- The four words consumed by dispatch and executeOpcode and
the saved Step and Execute callers all survive the nested calls. -/
theorem VerifiedEqual.links (done : VerifiedEqual m sig h signature key u y left right)
    (test : TestedEqual m sig h signature key s t v u)
    (call : EqualCall m sig h signature key z s) :
    readLE y.mem (child old + 32) 8 = child old + 112 ∧
    readLE y.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE y.mem (child old + 112) 8 = child old + 368 ∧
    readLE y.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 ∧
    SavedCalls y.mem (child old) (window 0) 0x7318 0x5000 ∧ y.fsBase = 0 := by
  obtain ⟨⟨_, w, _, _, charged, _, entry⟩, _⟩ := call
  have eq := (done.higher test).caller entry.memory
  obtain ⟨a, b, c, d⟩ := charged.links (separate (by decide) (by decide) (by decide))
  refine ⟨(eq 32 8 (by decide)).trans a, (eq 40 8 (by decide)).trans b,
    (eq 112 8 (by decide)).trans c, (eq 120 8 (by decide)).trans d,
    charged.saved.keep ?_, (done.tls test).trans entry.thread.2⟩
  intro off fit
  simpa [word, BitVec.add_assoc, BitVec.ofNat_add] using eq (368 + off) 8 (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
