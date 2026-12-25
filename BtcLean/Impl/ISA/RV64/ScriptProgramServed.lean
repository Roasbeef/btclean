import BtcLean.Impl.ISA.RV64.ProgramServed
import BtcLean.Impl.ISA.RV64.ScriptProgramRun

/-!
  # Step calls verifyWitnessProgram for a script hash on RV64

  Step reads the witness of the checked input and passes it to
  verifyWitnessProgram.

  Checked claims:
  * Every run returns from the call with the witness script in the script list
    and the other items on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (upper upperFrame upperOwned witnessCall)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {a : StackArea} {g vm main wit cap pair prog q room rows input count : Word} {d e n : Nat}
  {m : Memory} {r : Nat → Word} {script : List UInt8} {size : Nat → Nat}

/-- Every run calls verifyWitnessProgram and gets the witness script and the
items below it. -/
theorem servedRun (tools : ScriptTools p lib H I m e) (f : GoFrame p H a g I m m)
    (cached : writerAssert.Cached p H m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 712 ≤ a.depth ∧ e + 384 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (top : r 2 = a.sp) (thread : r 27 = g) (nil : r 10 = 0)
    (saved : readLE m (a.sp + word 264) 8 = vm) (plain : readLE m (vm + word 80) 2 = 0)
    (scripts : readLE m (vm + word 128) 8 = pair ∧ readLE m (vm + word 136) 8 = 2 ∧
      readLE m (vm + word 144) 8 = 2) (array : Span I pair 48 ∧ Span p.readable pair 48)
    (stack : readLE m (vm + word 288) 8 = main ∧ readLE m (vm + word 296) 8 = word 1 ∧
      readLE m (vm + word 304) 8 = 1003)
    (program : readLE m (vm + word 392) 8 = prog ∧ readLE m (vm + word 400) 8 = 32)
      (some_ : prog ≠ 0)
    (version : readLE m (vm + word 384) 8 = 0) 
    (source : Span I prog 32 ∧ Span p.readable prog 32)
    (inputs : readLE m (vm + word 16) 8 = rows ∧ readLE m (vm + word 24) 8 = count)
    (chosen : readLE m (vm + word 72) 8 = word n) (bound : (word n).toNat < count.toNat)
    (row : DataAccess p.readable (rows + word (8 * n)) 8)
    (at_ : readLE m (rows + word (8 * n)) 8 = input)
    (fields : Span p.readable input 88) (inputAligned : input.toNat % 8 = 0)
    (header : readLE m (input + word 64) 8 = wit ∧ readLE m (input + word 72) 8 = word (d + 1) ∧
      readLE m (input + word 80) 8 = cap)
    (witness : Span I wit (24 * (d + 1)) ∧ Span p.readable wit (24 * (d + 1)) ∧ wit.toNat % 8 = 0)
    (less : d ≤ 1000)
    (sizes : ∀ j, j < d → readLE m (wit + word (24 * j) + 8) 8 = word (size j))
    (small : ∀ j, j < d → size j ≤ 520)
    (last : readLE m (wit + word (24 * d)) 8 = q ∧
      readLE m (wit + word (24 * d) + 8) 8 = word script.length ∧
      readLE m (wit + word (24 * d) + 16) 8 = room) (short : script.length ≤ 10000)
    (space : script.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (body : Span I q script.length ∧ Span p.readable q script.length)
    (contents : Stored q script m) (valid : Spend.Parses script)
    (hash : ShaReply.argument m prog 32 = Sha256.sha256 script)
    (left : scriptCost H d ≤ H.room m) :
    Served p lib (fun t => ∃ arr, InstalledScript p H ⟨a.sp, a.depth, 40⟩ g
      (fun x => I x ∨ upper a x) vm main wit pair q (word script.length) room arr
      (btcdRV64EngineStepBase + 768) d m t)
      ⟨btcdRV64EngineStepBase + 722, r, m⟩ := by
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  refine .block (witnessCall step.2.2 step.1 read f.aligned own.read align top nil saved inputs
    chosen bound row at_ fields inputAligned (wit := wit) (len := word (d + 1)) (cap := cap) ?_) ?_
  · simp only [NewEngine.SliceAt, BitVec.add_assoc]
    refine ⟨?_, header.2.1, header.2.2⟩
    exact header.1
  rintro ⟨pc, r3, m3⟩ ⟨at3, link3, sp3, g3, args⟩
  obtain ⟨b10, b11, b12, b13, mem3⟩ := args
  dsimp only at at3 link3 sp3 g3 b10 b11 b12 b13 mem3
  subst pc mem3
  have more : ∀ x, I x → I x ∨ upper a x := fun _ => .inl
  have stack2 : NewEngine.SliceAt m3 (vm + 288) main (word 1) 1003 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc]
    refine ⟨?_, stack.2.1, stack.2.2⟩
    exact stack.1
  have p1 : readLE m3 (vm + 392) 8 = prog ∧ readLE m3 (vm + 400) 8 = 32 := program
  have p2 : readLE m3 (vm + 384) 8 = 0 := version
  have p3 : readLE m3 (vm + 80) 2 = 0 := plain
  have p4 : readLE m3 (vm + 128) 8 = pair ∧ readLE m3 (vm + 136) 8 = 2 ∧
      readLE m3 (vm + 144) 8 = 2 := scripts
  have run := scriptRun (S := a.sp) (D := a.depth) (I := fun x => I x ∨ upper a x) (g := g)
    (s := ⟨btcdRV64VerifyWitnessProgramBase, r3, m3⟩) (link := btcdRV64EngineStepBase + 768)
    (vm := vm) (main := main) (wit := wit) (pair := pair) (script := script) (k := 1)
    (prog := prog) (room := room) (cap := cap) (size := size) (n := d) (q := q) (e := e)
    (tools.carry more fun _ _ => rfl) rfl (upperFrame f slots) cached (upperOwned own f slots) align
    (upperOwned items f slots) mainAligned apart deep sp3 (g3.trans thread) link3 (by decide)
    ⟨b10, b11, b12, b13⟩ less p1 some_ p2 p3 ⟨source.1.mono more, source.2⟩ p4
      ⟨array.1.mono more, array.2⟩ stack2 (by decide) (by decide)
    ⟨witness.1.mono more, witness.2⟩ sizes small last short space ⟨body.1.mono more, body.2⟩
    contents valid hash left
  exact run

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
