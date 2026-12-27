import BtcLean.Impl.ISA.X86.OpCheckSigJoin
import BtcLean.Impl.ISA.X86.VerifierDispatch

/-!
  # The call of the verify method in btcd's CHECKSIG opcode on x86-64

  The opcode passes the active verifier in its own frame. The method that the tag
  selects is a premise.

  Checked claims:
  * The method can read the verifier and its inputs, and its verdict is the
    answer of the opcode.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth d fee hashFee checkFee askFee index cost taken : Nat} {I : Word → Prop}
  {start first mid : Memory} {q : Args} {cur : Cursor} {flags : Script.Flags}
  {script sig key : List UInt8} {s : State} {w bit : Bool} {C : Word → Prop}

/-- From the new verifier to the verdict, for a key that parses and a signature
cache that `C` allows. The memory `mid` is the one at the return of the
constructor. -/
theorem checked_by
    (before : Kept p H layout sp g depth I start first (saved q link sig) taken mid)
    (h : Kept p H layout sp g depth I start mid (saved q link sig) 0 s.mem)
    (mem_ : s.mem = Execute.verifierMoves mid sp)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start C)
    (run : Runs (here + 2318) sp g s)
    (given : Facts p H ⟨sp, depth, layout.top⟩ first q cur flags script sig key index C)
    (filled : 0 < sig.length) (keyed : Spend.keyParses key = true)
    (tag : readLE mid sp 1 = SigParse.Construct.tag w)
    (fields : Holds mid (sp + 8) ((SigParse.Verifier.made q cur).fields (script.drop cur.sep) sig
      key (sig.getLast (List.ne_nil_of_length_pos filled)))) (deep : 8 + d ≤ depth)
    (runs : ∀ t, GoEnter p H d 16 SigVerify.here btcdAMD64SigVerifierVerify I start t →
      Enters btcdAMD64SigVerifierVerifyBase (here + 2331) sp g s.mem t →
      Kept p H layout sp g depth I start first (saved q link sig) taken t.mem →
      H.room mid ≤ H.room t.mem → t.regs 0 = sp + word 424 →
      Source p H ⟨t.regs 4, d, 16⟩ t.mem (sp + word 424) 1 →
      readLE t.mem (sp + word 424) 1 = SigParse.Construct.tag w →
      BaseVerify.Given p H ⟨t.regs 4, d, 16⟩ t.mem (sp + word 424 + 8)
        (SigParse.Verifier.made q cur) (script.drop cur.sep) sig key
        (sig.getLast (List.ne_nil_of_length_pos filled)) index C →
      Served p lib (fun u => Back t u ∧ (u.regs 0).truncate 8 = (if bit then 1 else 0 : BitVec 8) ∧
        GoEffect p writerAssert H (t.regs 4) [(t.regs 4 + 8, 8)] cost t.mem u.mem) t) :
    Served p lib (Verdict p H sp g depth I start first q link sig bit (taken + cost)) s := by
  have user := needs.user
  have some' := needs.deep
  have code := needs.code
  have h1 := before.join h
  refine Served.block (verify h1 code user some' run) fun t ⟨at1, t0⟩ => ?_
  have k1 := h1.entered at1 some'
  have area : (StackArea.mk sp depth layout.top).callee 8 (d) 16 =
      ⟨t.regs 4, d, 16⟩ :=
    congrArg (fun b => (⟨b, d, 16⟩ : StackArea)) at1.1.stack.symm
  have lent := (given.after k1).within (k := 8) (d := d) (top := 16) k1.frame deep
    (show 16 ≤ 8 + layout.top by decide)
  rw [area] at lent
  have still (off n : Nat) (fits : off + n ≤ layout.top) :
      readLE t.mem (sp + word off) n = readLE s.mem (sp + word off) n :=
    (at1.hidden h1.frame some').read (h1.frame.slot fits) nofun
  have record := moved tag fields
  rw [← mem_] at record
  have up (off : Nat) : sp + word 424 + 8 + word off = sp + word (432 + off) := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc sp]
    rfl
  have base : sp + word 424 + 8 = sp + word 432 := by rw [word, word]; bv_decide
  have fields' : Holds t.mem (sp + word 424 + 8) ((SigParse.Verifier.made q cur).fields
      (script.drop cur.sep) sig key (sig.getLast (List.ne_nil_of_length_pos filled))) :=
    fun f mem => by
      have value := record.2 f mem
      have bound : f.1 + f.2.1 ≤ 112 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> exact of_decide_eq_true rfl
      rw [up] at value ⊢
      exact (still _ _ ((Nat.add_assoc 432 f.1 f.2.1).trans_le
        ((Nat.add_le_add_left bound 432).trans (by decide)))).trans value
  have source : Source p H ⟨t.regs 4, d, 16⟩ t.mem (sp + word 424 + 8) 112 := by
    rw [base]
    exact k1.lot at1 deep (by decide) (show 432 + 112 ≤ layout.top by decide)
  have left := (h.entered at1 some').effect.grown.room
  refine (runs t (at1.enter h1.frame needs.dispatch deep (by decide) (by decide)) at1 k1
    (by omega) t0 (k1.lot at1 deep (by decide) (show 424 + 1 ≤ layout.top by decide))
    ((still 424 1 (by decide)).trans record.1) (lent.verify filled keyed source fields')).bind
    fun u ⟨back, bit, effect⟩ => ?_
  have h2 := h1.called at1 some' effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (settle h2 code user (at1.back back)) fun v ⟨tested, mem2⟩ =>
    .done ⟨.inl ?_, ?_⟩
  · rwa [bit] at tested
  rw [mem2]
  exact h2.weaken (by omega)

end BtcLean.Impl.ISA.X86.OpCheckSig
