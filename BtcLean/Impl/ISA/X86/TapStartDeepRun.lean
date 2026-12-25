import BtcLean.Impl.ISA.X86.TapStartDeepFinishes
import BtcLean.Impl.ISA.X86.TapStartHashed
import BtcLean.Impl.ISA.X86.TreeGivenKept

/-!
  # verifyWitnessProgram for a tapscript with more than 1,000 inputs on x86-64

  Checked claim: `TreeGiven.overflows`: if the rule of Script comes to the run of a tapscript
  that starts with more than 1,000 items, then every run of verifyWitnessProgram returns an
  error. Before it finds the error it puts the items on the main stack, in a new and longer
  table if they do not fit in the old one.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_below split_items)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (leafCost)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Image RowPrice)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Seat verify)
open BtcLean.Impl.ISA.X86.WitnessStart (Setup crowdCost layout tapWrites tap_refuses)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m first : Memory}
  {vm main prog wit : Word} {i need f less deep d e fee pay most more room rate : Nat}
  {key control script : List UInt8} {inputs : List (List UInt8)} {items : List Item} {s : State}
  {v : Setup}

/-- The heap that verifyWitnessProgram takes at most for a tapscript with `count` inputs, which
are too many. -/
def crowdedCost (H : GoHeap) (fee more rate : Nat) (control : List UInt8) (count : Nat) : Nat :=
  H.charge 72 + (earlyCost H fee more control + leafCost H fee) + crowdCost H rate count

/-- What the function may change then. The header of the main stack is part of it. -/
abbrev crowdedWrites (vm main : Word) : List (Word × Nat) := (vm + 288, 24) :: tapWrites vm main

/-- Every later call returns an error. The header of the main stack is no input. -/
theorem TreeGiven.overflows
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m)
    (none_ : earlyVerdict key control script = none)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (build : BuildTools p lib H deep I m e fee most) (tree : TreeTools p lib H I m e fee most)
    (leaf : LeafTools p lib H less more I m) (cached : writerAssert.Cached p H s.mem)
    (image : Image p J first) (calls : PayToHash.Calls p lib H f pay)
    (error : ErrorCode p lib H f J first) (needs : StackNeeds p lib H f J first)
    (grows : GrowsRows p lib H f) (price : RowPrice H rate)
    (stack : 8 ≤ e ∧ e + 936 ≤ need ∧ 744 + less ≤ need) (tall : 704 ≤ need ∧ 568 + f ≤ need)
    (same : ∀ x, I x → J x ∧ s.mem x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE s.mem (vm + word off) 8 = readLE m (vm + word off) 8)
    (enter : GoEnter p H d 40 verify btcdAMD64VerifyWitnessProgram J first s) (depth : need ≤ d)
    (own : Seat p H ⟨s.regs 4, d, 40⟩ J vm s.mem)
    (engine : Engine p H ⟨s.regs 4, d, 40⟩ J s.mem vm main (v.tapFields main 0))
    (header : GoOwned p H ⟨s.regs 4, d, 40⟩ J (vm + 288) 24 s.mem)
    (list : v.limit = 2 ∧ v.count = 2) (old : Span (Seen p J) v.list 48) (small : v.items ≤ 1000)
    (entry : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word items.length ∧
      s.regs 7 = word room)
    (many : 1000 < inputs.length)
    (left : crowdedCost H fee more rate control inputs.length ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) (crowdedWrites vm main ++ [(s.regs 4 + 8, 32)])
        (crowdedCost H fee more rate control inputs.length) s.mem t.mem ∧ t.regs 0 ≠ 0) s := by
  unfold crowdedCost at left ⊢
  have below := h.below
  refine h.hashes (rs := crowdedWrites vm main) none_ code build tree leaf cached stack same words
    enter depth own engine (.tail _ (.head _)) entry (by omega)
    fun y data len cap o a b c T => ?_
  have input := h.input.steady same
  obtain ⟨front, rest, parts, less, count⟩ := split_below h.split
  have size := congrArg List.length less
  rw [List.length_map] at size
  have back : ∀ x, J x → first x = s.mem x := fun x mem => (enter.frame.same x mem).symm
  have witness := input.witness.kept fun x mem => ⟨mem, back x mem⟩
  have low : readLE s.mem (vm + 392) 8 = prog := (words 392 (by decide)).trans h.names.1
  have fits : 384 + (d - 384) ≤ d := by omega
  have upper : layout.top ≤ 384 + 40 := by decide
  obtain ⟨sp, down, -, -, close⟩ := Stage.place (L := layout) (d := d - 384)
    (rs := crowdedWrites vm main) enter fits (by decide)
  have b1 := T.stage
  subst down
  rw [← size] at left many ⊢
  refine (tap_refuses image (code.steady fun x mem =>
    ⟨(same x mem).1, (back x (same x mem).1).trans (same x mem).2⟩) calls error needs grows price b1
    (List.forall_mem_cons.mpr ⟨.head _, fun r mem => .tail _ (.tail _ mem)⟩) T.engine
    (header.callee (k := 384) enter.frame fits upper) T.owned T.free T.place.2.2.flip T.made
    (by omega) enter.canonical T.run
    (fun nil => input.some.1 ((low.symm.trans (engine.holds (392, 8, v.data) (by field_mem))).trans
      nil)) list old witness parts count ⟨many, by have := input.small; omega⟩ small left).mono
    fun z ⟨run, b2, bad⟩ => ?_
  have ⟨back2, effect⟩ := close b2 run
  exact ⟨back2, effect, bad⟩

end BtcLean.Impl.ISA.X86.WitnessTree
