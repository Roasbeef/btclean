import BtcLean.Impl.ISA.RV64.KeyPathAnnex
import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.KeyPathCheck

/-!
  # verifyWitnessProgram of btcd for a Taproot key spend on x86-64

  This joins the function with verifyTaprootKeySpend. The program has version
  one and 32 bytes, and the witness holds a signature and at most one annex.

  Checked claims:
  * Every run returns nil exactly if checkSchnorrSignature of Script accepts
    the signature under the program.
  * After a nil result the engine holds the Taproot data with the mark that
    the spend succeeds.
  * The other fields of the engine and the inputs of the caller are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (AnnexAt Wide annexOf)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.X86.Taproot (BuildTools KeySpend spend spendCost)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

/-- The stack of the function. -/
def keyLayout : Layout := ⟨384, 32⟩

/-- The heap that the function takes for a key spend. -/
def keyCost (H : GoHeap) (fee : Nat) (annex : Option (List UInt8)) : Nat :=
  H.charge 72 + spendCost H fee annex

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start : Memory}
  {vm wit cap prog row : Word} {depth deep e fee most : Nat} {s : State}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- Every run of verifyWitnessProgram for a key spend returns nil exactly if
Script accepts the signature under the program. -/
theorem keyRun
    (enter : GoEnter p H depth 40 verify btcdAMD64VerifyWitnessProgram I start s)
    (code : Linked p I s.mem (verify, btcdAMD64VerifyWitnessProgram))
    (spendCode : Linked p I s.mem (spend, btcdAMD64VerifyTaprootKeySpend))
    (tools : BuildTools p lib H deep I s.mem e fee most)
    (cached : writerAssert.Cached p H s.mem)
    (own : Seat p H ⟨s.regs 4, depth, 40⟩ I vm s.mem)
    (room : 16 ≤ e ∧ e + 1104 ≤ depth)
    (entry : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word witness.length ∧ s.regs 7 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 1)
    (plain : readLE s.mem (vm + 82) 1 = 0) (active : readLE s.mem vm 4 &&& 65536 ≠ 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * witness.length))
    (shape : witness.length = 1 ∨ witness.length = 2 ∧ ∃ a, annex? witness = some a)
    (args : KeySpend p lib H e fee (Wide I vm) s.mem (passed s.mem vm wit) (pushed s.mem vm) ctx
      witness key sig most)
    (at_ : TxRead.entry s.mem (vm + 8 + 8) ctx.index = row)
    (table : readLE s.mem (row + 64) 8 = wit)
    (left : keyCost H fee (annex? witness) ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) ([(vm + 424#64, 8)] ++ [(s.regs 4 + 8, 32)])
        (keyCost H fee (annex? witness)) s.mem t.mem ∧
      ∃ o, KeyPassed p H I s.mem vm o
        (ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) t) s := by
  unfold keyCost at left ⊢
  have some' : 0 < witness.length := by omega
  obtain ⟨data, len, size, last⟩ : ∃ data len size, witness.length = 1 ∨
      witness.length = 2 ∧ AnnexAt p I s.mem vm wit data len size := by
    rcases shape with one | ⟨two, a, annex⟩
    · exact ⟨0, 0, 0, .inl one⟩
    have at' := args.witnessAt
    change Taproot.WitnessLast _ _ (TxRead.entry s.mem (vm + 8 + 8) ctx.index) _ at at'
    rw [at_] at at'
    obtain ⟨data, len, size, h⟩ := annexOf at' table two annex
    exact ⟨data, len, size, .inr ⟨two, h⟩⟩
  have kept : RV64.WitnessKeyPath.Kept p I s.mem vm wit witness.length 1 data len size := by
    rcases last with one | ⟨two, annex⟩
    · exact .inl ⟨one, rfl⟩
    rw [two]
    exact annex.kept
  have fits : 384 + (depth - 384) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := keyLayout) (d := depth - 384)
    (rs := [(vm + 424#64, 8)]) enter fits (by decide)
  have frame : GoFrame p H ⟨sp, depth - 384, 424⟩ (s.regs 14) I s.mem s.mem :=
    b.kept.frame.rebase
  have own1 : Seat p H ⟨sp, depth - 384, 424⟩ I vm s.mem := by
    subst down
    exact own.callee enter.frame (k := 384) fits (by dsimp only; omega)
  have link : readLE s.mem (sp + 384) 8 = readLE s.mem (s.regs 4) 8 :=
    b.kept.holds _ (List.mem_singleton_self _)
  refine contextRun code tools run frame cached own1 (by omega) link entry program some_ version
    plain active rows some' kept (by omega) fun t o h => ?_
  refine (checkRun h code spendCode tools (by omega) own1 enter.canonical
    (by simpa using rows.field 0 24 (by omega)) args left).mono fun u ⟨back, effect, done⟩ => ?_
  have kept : Stage p H keyLayout [(vm + 424#64, 8)] sp (s.regs 14) (depth - 384) I start s.mem []
      (H.charge 72 + spendCost H fee (annex? witness)) u.mem := by
    refine ⟨⟨b.kept.frame.after effect fun x mem q one => ?_, .refl, List.forall_mem_nil _,
      List.forall_mem_nil _⟩, effect⟩
    simp only [touched, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · have := own1.apart x mem
      dsimp only
      bv_omega
    · simpa [word] using frame.spare (l := 0) (n := 384) (by dsimp only; omega) x mem
    exact frame.spare (l := 392) (n := 32) le_rfl x mem
  have ⟨done1, done2⟩ := close kept back
  exact ⟨done1, done2, o, done⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
