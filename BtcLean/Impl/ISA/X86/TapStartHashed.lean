import BtcLean.Impl.ISA.X86.TapStartFinishes
import BtcLean.Impl.ISA.X86.TapStartHanded
import BtcLean.Impl.ISA.X86.TapStartLeaf
import BtcLean.Impl.ISA.X86.TreePathGiven

/-!
  # verifyWitnessProgram hashes a tapscript on x86-64

  If the rule of Script runs the script of a Taproot script path, then every run of
  verifyWitnessProgram comes to the return of tapLeafHash.

  Checked claim: `TreeGiven.hashes`: at this return the leaf hash is on the stack, and the
  Taproot data has the annex and the budget for signatures. The engine is ready for the list of
  scripts and for the main stack.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapData leafCost read_kept witnessBudget witnessBudget_rule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine engineWrites)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Seat verify)
open BtcLean.Impl.ISA.X86.WitnessStart (Setup layout)
open BtcLean.Script (witnessSerializedSize)
open BtcLean.Script.Taproot (stripAnnex tapLeafHash)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m first : Memory}
  {vm main prog wit : Word} {i need less deep d e fee most more room : Nat}
  {key control script : List UInt8} {inputs : List (List UInt8)} {items : List Item} {s : State}
  {v : Setup} {rs : List (Word × Nat)} {post : State → Prop}

/-- The budget for the signatures of a tapscript, as the function stores it. -/
def tapBudget (items : List Item) : Word :=
  word (witnessSerializedSize (items.map Item.bytes).reverse + 50) &&& 0xffffffff

/-- The function was called at `s`, and at `y` it has the leaf hash of the script. The Taproot
data is at `o`. Without the annex the witness has `k` items, and the words `a`, `b` and `c` are
the slice of the annex. -/
structure TapHashed (p : Permissions) (H : GoHeap) (J : Word → Prop) (rs : List (Word × Nat))
    (vm main wit : Word) (v : Setup) (room k cost d : Nat) (script : List UInt8)
    (items : List Item) (first : Memory) (s : State) (data len cap o a b c : Word) (y : State) :
    Prop where
  /-- The function has the frame and the words that the last part reads. -/
  stage : Stage p H layout rs (s.regs 4 - word 384) (s.regs 14) (d - 384) J first s.mem
    (leafed (readLE s.mem (lastRow wit (k - 1)) 8) (word script.length)
      (readLE s.mem (lastRow wit (k - 1) + 16) 8) k
      (entered (readLE s.mem (s.regs 4) 8) vm wit (word room))) cost y.mem
  /-- The engine. -/
  engine : Engine p H ⟨s.regs 4 - word 384, d - 384, layout.top⟩ J y.mem vm main
    (v.tapFields main o)
  /-- The Taproot data is a new object. -/
  owned : GoOwned p H ⟨s.regs 4 - word 384, d - 384, layout.top⟩ J o 72 y.mem
  /-- It was not in use at the call. -/
  free : ∀ i, i < 72 → ¬H.live s.mem (o + word i)
  /-- It is aligned, is not at address zero, and lies apart from the engine. -/
  place : o.toNat % 8 = 0 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440
  /-- It also lies apart from the main stack. -/
  gap : Clear (engineWrites vm main) o 72
  /-- It has the budget and the annex. -/
  made : TapData y.mem o (tapBudget items) a b c
  /-- The annex is the item at `data`, or there is none. -/
  which : (k = items.length ∧ (a = 0 ∧ b = 0 ∧ c = 0)) ∨
    (k + 1 = items.length ∧ (a = data ∧ b = len ∧ c = cap))
  /-- The last item of the witness has the slice `data`, `len` and `cap`. -/
  kept : RV64.WitnessKeyPath.Kept p J s.mem vm wit items.length k data len cap
  /-- The next step is the one after the call of tapLeafHash. -/
  run : Runs (verify + 3472) (s.regs 4 - word 384) (s.regs 14) y
  /-- The leaf hash is on the stack. -/
  hash : ShaReply.argument y.mem (s.regs 4 - word 384) 32 = tapLeafHash 0xc0 script

/-- Every later call comes to the end of the leaf hash. It may change the ranges `rs`. -/
theorem TreeGiven.hashes
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m)
    (none_ : earlyVerdict key control script = none)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (build : BuildTools p lib H deep I m e fee most) (tree : TreeTools p lib H I m e fee most)
    (leaf : LeafTools p lib H less more I m) (cached : writerAssert.Cached p H s.mem)
    (stack : 8 ≤ e ∧ e + 936 ≤ need ∧ 744 + less ≤ need)
    (same : ∀ x, I x → J x ∧ s.mem x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE s.mem (vm + word off) 8 = readLE m (vm + word off) 8)
    (enter : GoEnter p H d 40 verify btcdAMD64VerifyWitnessProgram J first s) (depth : need ≤ d)
    (own : Seat p H ⟨s.regs 4, d, 40⟩ J vm s.mem)
    (engine : Engine p H ⟨s.regs 4, d, 40⟩ J s.mem vm main (v.tapFields main 0))
    (mine : (vm + 424#64, 8) ∈ rs)
    (entry : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word items.length ∧
      s.regs 7 = word room)
    (left : H.charge 72 + (earlyCost H fee more control + leafCost H fee) ≤ H.room s.mem)
    (next : ∀ y data len cap o a b c, TapHashed p H J rs vm main wit v room
      (stripAnnex (items.map Item.bytes).reverse).length
      (H.charge 72 + (earlyCost H fee more control + leafCost H fee)) d script items first s
      data len cap o a b c y → Served p lib post y) :
    Served p lib post s := by
  refine h.reaches code build tree leaf cached stack same words enter depth own entry
    (by unfold treeCost; omega) (fun u ok bad _ => by rw [none_] at bad; cases bad)
    fun u _ ⟨t, o, data, len, cap, kept, filled, reached⟩ => ?_
  have user := build.parse.user
  have input := h.input.steady same
  obtain ⟨two, le, -, at2⟩ := split_items h.split
  have item2 := input.witness.item at2
  have row2 : wit + word (24 * ((stripAnnex (items.map Item.bytes).reverse).length - 2)) =
      lastRow wit ((stripAnnex (items.map Item.bytes).reverse).length - 1) := by
    rw [lastRow, Nat.sub_sub]
  rw [row2] at item2
  generalize (stripAnnex (items.map Item.bytes).reverse).length = k
    at two le item2 kept filled reached next
  have fits : 384 + (d - 384) ≤ d := by omega
  obtain ⟨sp, down, -, b, -⟩ := Stage.place (L := layout) (d := d - 384) (rs := rs) enter fits
    (by decide)
  subst down
  have upper : layout.top ≤ 384 + 40 := by decide
  have own1 : Seat p H ⟨s.regs 4 - word 384, d - 384, layout.top⟩ J vm s.mem :=
    own.callee enter.frame (k := 384) fits upper
  have engine1 : Engine p H ⟨s.regs 4 - word 384, d - 384, layout.top⟩ J s.mem vm main
      (v.tapFields main 0) := engine.callee (k := 384) enter.frame fits upper
  have text := item2.1.span
  have toJoined : ∀ x, J x → Joined J vm o x ∧ t.mem x = s.mem x := fun x mem =>
    ⟨.inl (.inl mem), filled.same x (.inl mem)⟩
  have moved : ∀ x, I x → Joined J vm o x ∧ t.mem x = m x := fun x mem =>
    ⟨(toJoined x (same x mem).1).1, (toJoined x (same x mem).1).2.trans (same x mem).2⟩
  refine leafKnown user (code.steady moved) (tree.steady moved) reached (by field_mem)
    (by field_mem) (by field_mem) (by omega) (of_decide_eq_true rfl)
    (text.mono fun x mem => ⟨mem.1, (toJoined x mem.2).1⟩)
    (fun j lt => (toJoined _ (text.2 j lt).2).2.trans (item2.1.byte j lt)) item2.1.room h.short.2.2
    ?_ fun y hy hash => ?_
  · have := filled.effect.grown.room
    omega
  have ⟨b1, owned⟩ := WitnessStart.handed b own1 mine filled hy
  have e1 := WitnessStart.handed_engine own1 (engine1.forget (F := (v.tapFields main 0).dropLast)
    fun q mem => List.dropLast_subset _ mem) (of_decide_eq_true rfl) filled hy
  have fresh : New p H o 72 s.mem y.mem := .of_owned owned filled.free
  have sum : tapBudget items = witnessBudget s.mem wit items.length &&& 0xffffffff := by
    have few := input.small
    rw [tapBudget, witnessBudget_rule input.witness.rows (fun x mem =>
      ((input.witness.bytes x mem).2.2.1.trans_lt (input.witness.bytes x mem).2.2.2).trans
        (by decide)) (by omega)]
  have still {a b c x : Word} (made : TapData t.mem o x a b c) : TapData y.mem o x a b c :=
    made.kept fun i n fits => read_kept hy.locals.frame.same
      (RV64.ScriptHash.inner owned.read.1 fits)
  obtain ⟨a, b', c, which, made⟩ : ∃ a b c : Word,
      ((k = items.length ∧ (a = 0 ∧ b = 0 ∧ c = 0)) ∨
        (k + 1 = items.length ∧ (a = data ∧ b = len ∧ c = cap))) ∧
      TapData y.mem o (tapBudget items) a b c := by
    rw [sum]
    rcases filled.made with ⟨all, made⟩ | ⟨all, made⟩
    · exact ⟨0, 0, 0, .inl ⟨all, rfl, rfl, rfl⟩, still made⟩
    · exact ⟨_, _, _, .inr ⟨all, rfl, rfl, rfl⟩, still made⟩
  exact next y data len cap o a b' c ⟨b1, e1, owned, filled.free,
    ⟨filled.place.1, filled.place.2.1, filled.place.2.2⟩, WitnessStart.new_engine engine1 fresh,
    made, which, kept, hy.run, hash⟩

end BtcLean.Impl.ISA.X86.WitnessTree
