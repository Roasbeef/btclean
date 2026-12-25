import BtcLean.Impl.ISA.SliceAtMoved
import BtcLean.Impl.ISA.X86.TapStartFinishes
import BtcLean.Impl.ISA.X86.TapStartLeaf
import BtcLean.Impl.ISA.X86.TapStarted
import BtcLean.Impl.ISA.X86.TreePathGiven

/-!
  # verifyWitnessProgram starts a tapscript on x86-64

  Checked claim: `TreeGiven.starts`: if the rule of Script runs the script of a Taproot
  script path, every run of verifyWitnessProgram returns. It returns an error exactly if an
  input of the script has more than 520 bytes. Else the script is the last one in the
  engine, its inputs are on the main stack, and the Taproot data has the annex, the leaf
  hash and the budget for signatures.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (loose_kept)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_below split_items)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapData TapReady leafCost read_kept witnessBudget
  witnessBudget_rule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Image engineWrites)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (Seat verify)
open BtcLean.Impl.ISA.X86.WitnessStart (Setup TapStarted layout listCost tapWrites)
open BtcLean.Script (witnessSerializedSize)
open BtcLean.Script.Taproot (stripAnnex tapLeafHash)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m first : Memory}
  {vm main prog wit : Word} {i need f less deep d e fee pay most more room : Nat}
  {key control script : List UInt8} {inputs : List (List UInt8)} {items : List Item} {s : State}
  {v : Setup}

/-- The heap that verifyWitnessProgram takes at most for a tapscript. -/
def tapCost (H : GoHeap) (fee more : Nat) (control : List UInt8) (count : Nat) : Nat :=
  H.charge 72 + (earlyCost H fee more control + leafCost H fee) + listCost H count

/-- The budget for the signatures of a tapscript, as the function stores it. -/
def tapBudget (items : List Item) : Word :=
  word (witnessSerializedSize (items.map Item.bytes).reverse + 50) &&& 0xffffffff

/-- The function returned an error, and an input of the script is too long. Or it returned nil,
and the script is ready to run. -/
def TapOutcome (p : Permissions) (H : GoHeap) (I : Word → Prop) (vm main : Word) (v : Setup)
    (script : List UInt8) (inputs : List (List UInt8)) (items : List Item) (first : Memory)
    (t : State) : Prop :=
  (t.regs 0 ≠ 0 ∧ ∃ x ∈ inputs, 520 < x.length) ∨
    (t.regs 0 = 0 ∧ (∀ x ∈ inputs, x.length ≤ 520) ∧ ∃ new text room rest o,
      rest.map Item.bytes = inputs ∧
      TapStarted p H I vm main v new text room script rest o (tapBudget items)
        (items.map Item.bytes).reverse (tapLeafHash 0xc0 script) first t.mem)

/-- Every later call prepares the engine for the tapscript. -/
theorem TreeGiven.starts
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m)
    (none_ : earlyVerdict key control script = none)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (build : BuildTools p lib H deep I m e fee most) (tree : TreeTools p lib H I m e fee most)
    (leaf : LeafTools p lib H less more I m) (cached : writerAssert.Cached p H s.mem)
    (image : Image p J first) (calls : PayToHash.Calls p lib H f pay)
    (error : ErrorCode p lib H f J first) (needs : StackNeeds p lib H f J first)
    (stack : 8 ≤ e ∧ e + 936 ≤ need ∧ 744 + less ≤ need) (tall : 704 ≤ need ∧ 568 + f ≤ need)
    (same : ∀ x, I x → J x ∧ s.mem x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE s.mem (vm + word off) 8 = readLE m (vm + word off) 8)
    (enter : GoEnter p H d 40 verify btcdAMD64VerifyWitnessProgram J first s) (depth : need ≤ d)
    (own : Seat p H ⟨s.regs 4, d, 40⟩ J vm s.mem)
    (engine : Engine p H ⟨s.regs 4, d, 40⟩ J s.mem vm main (v.tapFields main 0))
    (list : v.limit = 2 ∧ v.count = 2) (old : Span (Seen p J) v.list 48) (small : v.items ≤ 1000)
    (entry : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word items.length ∧
      s.regs 7 = word room)
    (zero : ¬p.readable 0) (left : tapCost H fee more control inputs.length ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) (tapWrites vm main ++ [(s.regs 4 + 8, 32)])
        (tapCost H fee more control inputs.length) s.mem t.mem ∧
      TapOutcome p H J vm main v script inputs items s.mem t) s := by
  unfold tapCost at left ⊢
  refine h.reaches code build tree leaf cached stack same words enter depth own entry
    (by unfold treeCost; omega) (fun u ok bad _ => by rw [none_] at bad; cases bad)
    fun u _ ⟨t, o, data, len, cap, kept, filled, reached⟩ => ?_
  -- The items of the witness.
  have user := build.parse.user
  have input := h.input.steady same
  obtain ⟨two, le, -, at2⟩ := split_items h.split
  obtain ⟨front, rest, parts, below, less'⟩ := split_below h.split
  have long : (items.map Item.bytes).reverse.length = items.length := by simp
  have item2 := input.witness.item at2
  have row2 : wit + word (24 * ((stripAnnex (items.map Item.bytes).reverse).length - 2)) =
      lastRow wit ((stripAnnex (items.map Item.bytes).reverse).length - 1) := by
    rw [lastRow, Nat.sub_sub]
  rw [row2] at item2
  obtain ⟨final, lastSome⟩ : ∃ final, (items.map Item.bytes).reverse[items.length - 1]? =
      some final := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have item1 := (input.witness.item lastSome).1
  generalize count : (stripAnnex (items.map Item.bytes).reverse).length = k
    at two le item2 less' kept filled reached
  have fits : 384 + (d - 384) ≤ d := by omega
  obtain ⟨sp, down, run0, b, close⟩ := Stage.place (L := layout) (d := d - 384)
    (rs := tapWrites vm main) enter fits (by decide)
  subst down
  have upper : layout.top ≤ 384 + 40 := by decide
  have own1 : Seat p H ⟨s.regs 4 - word 384, d - 384, layout.top⟩ J vm s.mem :=
    own.callee enter.frame (k := 384) fits upper
  have engine1 : Engine p H ⟨s.regs 4 - word 384, d - 384, layout.top⟩ J s.mem vm main
      (v.tapFields main 0) := engine.callee (k := 384) enter.frame fits upper
  -- The leaf hash.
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
  have ⟨b1, owned⟩ := WitnessStart.handed b own1 (.head _) filled hy
  have e1 := WitnessStart.handed_engine own1 (engine1.forget (F := (v.tapFields main 0).dropLast)
    fun q mem => List.dropLast_subset _ mem) (of_decide_eq_true rfl) filled hy
  have fresh : New p H o 72 s.mem y.mem := .of_owned owned filled.free
  obtain ⟨a, a', a'', which, made⟩ : ∃ a b c : Word,
      (k = items.length ∧ (a = 0 ∧ b = 0 ∧ c = 0) ∨
        k + 1 = items.length ∧ (a = data ∧ b = len ∧ c = cap)) ∧
      TapData y.mem o (tapBudget items) a b c := by
    have few := input.few
    have sum : tapBudget items = witnessBudget s.mem wit items.length &&& 0xffffffff := by
      rw [tapBudget, witnessBudget_rule input.witness.rows (fun x mem =>
        ((input.witness.bytes x mem).2.2.1.trans_lt (input.witness.bytes x mem).2.2.2).trans
          (by decide)) (by omega)]
    rw [sum]
    have still {a b c x : Word} (made : TapData t.mem o x a b c) : TapData y.mem o x a b c :=
      made.kept fun i n fits => read_kept hy.locals.frame.same
        (RV64.ScriptHash.inner owned.read.1 fits)
    rcases filled.made with ⟨all, made⟩ | ⟨all, made⟩
    · exact ⟨0, 0, 0, .inl ⟨all, rfl, rfl, rfl⟩, still made⟩
    · exact ⟨_, _, _, .inr ⟨all, rfl, rfl, rfl⟩, still made⟩
  have back : ∀ x, J x → first x = s.mem x := fun x mem => (enter.frame.same x mem).symm
  have few := input.few
  have sizes := congrArg List.length parts
  have sizes' := congrArg List.length below
  rw [List.length_append] at sizes
  rw [List.length_map] at sizes'
  have witness := input.witness.kept fun x mem => ⟨mem, back x mem⟩
  have low : readLE s.mem (vm + 392) 8 = prog := (words 392 (by decide)).trans h.names.1
  rw [← sizes'] at left ⊢
  refine (WitnessStart.tapFinishes image (code.steady fun x mem =>
    ⟨(same x mem).1, (back x (same x mem).1).trans (same x mem).2⟩) calls error needs b1
    (fun r mem => .tail _ mem) e1 owned filled.free filled.place.2.2.flip
    (WitnessStart.new_engine engine1 fresh) made (by omega) enter.canonical hy.run
    (fun nil => input.some.1 ((low.symm.trans (engine.holds (392, 8, v.data) (by field_mem))).trans
      nil)) list old witness parts less' (by omega) small left).mono
    fun z ⟨run4, b4, out⟩ => ?_
  have ⟨back4, effect⟩ := close b4 run4
  refine ⟨back4, effect, ?_⟩
  rcases out with ⟨bad, x, mem, big⟩ | ⟨nil, all, rows, owned4, made4, hash4, new, e4, header,
    list4, even, gap⟩
  · exact .inl ⟨bad, x.bytes, below ▸ List.mem_map_of_mem mem, big⟩
  have inputs4 : ∀ x, J x → z.mem x = first x := b4.kept.frame.same
  have inputs' : ∀ x, J x → z.mem x = s.mem x := fun x mem => (inputs4 x mem).trans (back x mem)
  have wide : word (readLE s.mem (lastRow wit (k - 1) + 16) 8).toNat =
      readLE s.mem (lastRow wit (k - 1) + 16) 8 := by simp [word]
  have ready : TapReady p J z.mem o (tapBudget items) (items.map Item.bytes).reverse
      (tapLeafHash 0xc0 script) := by
    refine .of (k := k) (bytes := final) (vm := vm) (wit := wit) (data := data) (len := len)
      (cap := cap) (by omega) ?_ ?_ ?_ count.symm ?_
      made4 inputs' zero (hash4.trans hash)
    · rwa [List.getLast?_eq_getElem?, long]
    · rw [long]
      exact item1
    · rwa [long]
    · rwa [long]
  refine .inr ⟨nil, fun x mem => ?_, new, readLE s.mem (lastRow wit (k - 1)) 8,
    (readLE s.mem (lastRow wit (k - 1) + 16) 8).toNat, rest, o, below, {
      fields := e4.fields
      list := list4
      entry := ⟨even, ⟨⟨?_, ?_⟩, ?_⟩, ⟨item2.1.room, item2.2, h.short.1⟩, ?_, ?_⟩
      rows := rows
      items := fun x mem => ?_
      object := ⟨owned4.read, owned4.write, filled.free, fun i lt => (owned4.safe.2 i lt).live⟩
      place := ⟨filled.place.1, filled.place.2.1, filled.place.2.2, gap⟩
      ready := ready }⟩
  · rw [← below] at mem
    obtain ⟨y, one, rfl⟩ := List.mem_map.mp mem
    exact all y one
  · exact (list4.read.field 48 24 (by decide)).1
  · intro i lt
    refine ⟨(list4.read.field 48 24 (by decide)).2 i lt, .inr ?_⟩
    have := hits_offset (a := new) (n := 96) (i := 48 + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · rw [wide]
    exact header
  · exact text.mono fun x mem => ⟨mem.1, .inl mem.2⟩
  · exact fun i lt => (inputs' _ (text.2 i lt).2).trans (item2.1.byte i lt)
  · refine Loop.Loose.short (loose_kept (input.witness.bytes x ?_) fun y one =>
      ⟨one, inputs' y one⟩) (all x mem)
    rw [parts]
    exact List.mem_append_right _ mem

end BtcLean.Impl.ISA.X86.WitnessTree
