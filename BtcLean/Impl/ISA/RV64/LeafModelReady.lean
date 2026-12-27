import BtcLean.Impl.ISA.RV64.LeafModelFrame
import BtcLean.Impl.ISA.RV64.ModelReady

/-!
  # The leaf script of the example can start on RV64

  Checked claims:
  * The memory holds the first state of the Script rule for the leaf script. The
    stack has the witness items, and the budget is the one of the spend.
  * All other assumptions at the entry of Step hold too.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.Spend.TxFixture (scriptPtr)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {P : Path} {spend : SpendContext} {fee need depth spare k n : Nat} {x : Item}

/-- The objects of the loop. -/
def Path.place (P : Path) : Place where
  vm := spot 0
  main := spot 61
  alt := spot 3070
  table := spot 6070
  count := 3
  index := 2
  text := P.text
  cap := P.script.length
  tap := Path.tap

/-- The loop for the leaf script. Its premises are the inputs with their values
at the first opcode. -/
noncomputable def Path.job (P : Path) (spend : SpendContext) (fee need : Nat) : Job where
  p := permissions
  H := arena.strict
  ctx := ⟨P.flags, .tapscript, spend.signatureChecker P.annex (some P.leaf), P.script⟩
  pl := P.place
  extra I m := ∀ x, leafGranted x → I x ∧ m x = P.memory x
  steady _ _ _ _ h same x mem :=
    have old := h x mem
    ⟨(same x old.1).1, (same x old.1).2.trans old.2⟩
  fee := fee
  need := need

/-- The start of the leaf script. -/
def Path.dawn (P : Path) (depth spare : Nat) : Turn :=
  ⟨0, .initial P.args.reverse P.budget, seat depth, thread, leafGranted, 0, 0, spare⟩

/-- An item of the scene is one of the witness of the spend. -/
private theorem item_eq (l : P.Fits) (k : Nat) : P.scene.item k =
    ⟨scriptPtr Scene.store P.items k, (P.items.getD k []).length, P.items.getD k []⟩ := by
  rw [Scene.item, l.items]

private theorem item_mem (lt : k < n) : P.scene.item k ∈ P.scene.things n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | rfl
    · exact .tail _ (ih less)
    · exact .head _

private theorem mem_item (mem : x ∈ P.scene.things n) : ∃ k < n, x = P.scene.item k := by
  induction n with
  | zero => exact absurd mem List.not_mem_nil
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨n, by omega, rfl⟩
    obtain ⟨k, lt, eq⟩ := ih mem
    exact ⟨k, by omega, eq⟩

/-- The witness has the items for the stack, two more items and the annex. -/
theorem items_length : P.items.length = P.args.length + 2 + P.annex.toList.length := by
  simp only [Path.items, List.length_append, List.length_cons]
  omega

/-- The bytes of each item of the witness. -/
theorem item_loose (l : P.Fits) (lt : k < P.items.length) :
    Loose (P.scene.item k) permissions leafGranted P.memory :=
  loose_kept ((witnessed l.scene).bytes _ (item_mem (by rw [l.items]; exact lt)))
    fun _ mem => ⟨.inl mem, leaf_same l mem⟩

/-- The leaf script is an item of the witness. -/
theorem script_item (l : P.Fits) :
    P.scene.item P.args.length = ⟨P.text, P.script.length, P.script⟩ := by
  have get : P.items.getD P.args.length [] = P.script := by
    simp [Path.items, List.getD_eq_getElem?_getD]
  rw [item_eq l, get]
  rfl

/-- The items for the stack are the first ones. -/
private theorem arg_item (l : P.Fits) (lt : k < P.args.length) :
    (P.scene.item k).bytes = P.args[k] := by
  rw [item_eq l]
  simp [Path.items, List.getD_eq_getElem?_getD, List.getElem?_append_left lt,
    List.getElem?_eq_getElem lt]

/-- The items of the stack. -/
theorem args_bytes (l : P.Fits) :
    P.args.reverse = (P.scene.things P.args.length).map Item.bytes := by
  have all : ∀ n ≤ P.args.length,
      (P.scene.things n).map Item.bytes = (P.args.take n).reverse := by
    intro n le
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Scene.things, List.map_cons, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega), arg_item l (by omega), Option.toList_some,
        List.reverse_append]
      rfl
  rw [all _ le_rfl, List.take_length]

/-- The rows of the main stack. -/
private theorem args_rows (l : P.Fits) :
    Rows P.memory (spot 61) (P.scene.things P.args.length) := by
  have all : ∀ n ≤ P.args.length, Rows P.memory (spot 61) (P.scene.things n) := by
    intro n le
    induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨?_, ih (by omega)⟩
      rw [things_length, item_eq l]
      have cell (o : Nat) (few : o < 3) :
          readLE P.memory (StackPush.slot (spot 61) n + BitVec.ofNat 64 (8 * o)) 8 =
            Scene.header (scriptPtr Scene.store P.items n) (P.items.getD n []).length o := by
        rw [StackPush.slot, BitVec.add_assoc, word, ← BitVec.ofNat_add,
          show 24 * n + 8 * o = 8 * (3 * n + o) by omega]
        refine (leaf_slot l (a := spot 61) (n := 3 * P.args.length) (f := P.row)
          (.tail _ (.head _)) (by omega)).trans ?_
        rw [Path.row, show (3 * n + o) / 3 = n by omega, show (3 * n + o) % 3 = o by omega]
      exact ⟨cell 0 (by decide), cell 1 (by decide), cell 2 (by decide)⟩
  exact all _ le_rfl

private theorem flag_low (flags : Script.Flags) :
    Spend.flagWord flags >>> (8 * (0 % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * 4) - 1) =
      Spend.flagWord flags := by
  cases flags
  decide +revert +kernel

/-- The fixed words of the engine are inputs. -/
private theorem fixed_granted : ∀ r ∈ fixedWords (spot 0), Span leafGranted r.1 r.2 := by
  intro r mem
  have at_ : (spot 0).toNat = 0x4000000 ∧ (spot 0 + 288).toNat = 0x4000120 ∧
      (spot 0 + 304).toNat = 0x4000130 ∧ (spot 0 + 336).toNat = 0x4000150 ∧
        (spot 0 + 432).toNat = 0x40001b0 ∧ (spot 0 + 416).toNat = 0x40001a0 := by decide
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact interval (by dsimp only; omega) fun x lo hi =>
      .inr (.inr (by dsimp only at lo hi; omega))

/-- The record of the leaf script in the list is an input. -/
private theorem list_seen :
    Span (Seen permissions leafGranted) (spot 6070 + word (24 * 2)) 24 := by
  have at_ : (spot 6070 + word (24 * 2)).toNat = 0x400bde0 := by decide
  exact leaf_reach (by decide) fun x lo hi => .inr (.inr (by omega))

/-- The engine is at the start of its third script. -/
private theorem engine_ready (l : P.Fits) : Engine permissions leafGranted
    (P.job spend fee need).ctx (P.job spend fee need).pl P.memory := by
  have small := l.script
  have cell (o : Nat) (few : o < 3) :
      readLE P.memory (spot 6070 + word (24 * 2) + BitVec.ofNat 64 (8 * o)) 8 =
        Scene.header P.text P.script.length o := by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, show 24 * 2 + 8 * o = 8 * (6 + o) by omega]
    refine (leaf_slot l (a := spot 6070) (n := 9) (f := P.list)
      (.tail _ (.tail _ (.head _))) (by omega)).trans ?_
    have two : (6 + o) / 3 = 2 := by omega
    rw [Path.list, two, show (6 + o) % 3 = o by omega]
    rfl
  have code := script_item l ▸ item_loose l (k := P.args.length) (by rw [items_length]; omega)
  exact {
    lined := (by decide :
      (spot 0).toNat % 8 = 0 ∧ (spot 61).toNat % 8 = 0 ∧ (spot 3070).toNat % 8 = 0)
    read := engine_span.1
    write := engine_span.2
    fixed := fixed_granted
    flags := (congrArg (readLE _ · 4) (BitVec.add_zero _).symm).trans
      (leaf_fixed l (Spend.flagWord P.flags) 0 4 _ rfl (flag_low P.flags) (by decide) (by decide))
    wide := show 1003 ≤ 1003 ∧ 1003 + 1000 < 2 ^ 31 by decide
    main := ⟨leaf_word l (k := 36) (by decide), leaf_word l (k := 38) (by decide)⟩
    alt := ⟨leaf_word l (k := 40) (by decide), leaf_word l (k := 42) (by decide)⟩
    lax := ⟨leaf_fixed l 0 312 1 0 rfl (by decide) (by decide) (by decide),
      leaf_fixed l 0 344 1 0 rfl (by decide) (by decide) (by decide)⟩
    scripts := ⟨leaf_word l (k := 16) (by decide), leaf_word l (k := 17) (by decide)⟩
    index := ⟨leaf_word l (k := 19) (by decide), (by decide : 2 < 3)⟩
    record := ⟨list_seen,
      cell 0 (by decide), cell 1 (by decide), cell 2 (by decide)⟩
    size := ⟨le_rfl, by change P.script.length < _; omega, by change P.script.length < _; omega⟩
    code := ⟨code.1, code.2.1⟩
    tap := leaf_word l (k := 53) (by decide) }

/-- The record of the script path. -/
private theorem tap_ready (l : P.Fits) : TapHolds permissions leafGranted Path.tap
    (.initial P.args.reverse P.budget) P.memory .tapscript := by
  have small := l.budget
  refine ⟨by decide, ?_, ?_, ⟨Int.natCast_nonneg _, by
    change (P.budget : Int) < 2 ^ 31
    omega⟩, ?_, ?_⟩
  · exact (leaf_piece l (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)).trans
      (by decide : (0xffffffff : Word) &&& BitVec.ofNat 64 (2 ^ (8 * 4) - 1) = 0xffffffff)
  · refine (leaf_piece l (v := word P.budget) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.head _))))))) (by decide)).trans ?_
    apply BitVec.eq_of_toNat_eq
    change _ = ((BitVec.ofInt 32 (P.budget : Int)).zeroExtend 64).toNat
    rw [BitVec.ofInt_natCast, BitVec.toNat_and, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : P.budget < 2 ^ 64)]
    exact (Nat.and_two_pow_sub_one_eq_mod P.budget 32).trans (by omega)
  · have at_ : (Path.tap + 64).toNat = 0x400be38 := by decide
    exact leaf_reach (by decide) fun x lo hi => .inr (.inr (by omega))
  exact (Multisig.Scene.read_part (v := 0) (by decide) fun j lt => leaf_byte l
    (seg := piece (Path.tap + 64) 8 0) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.head _)))))))) (j := j) (lt.trans (by decide))).trans (by decide)

/-- The objects without the script. -/
private def objects : Place := ⟨spot 0, spot 61, spot 3070, spot 6070, 3, 2, 0, 0, Path.tap, 1003⟩

/-- The memory holds the first state of the rule for the leaf script. -/
private theorem holds_leaf (l : P.Fits) (small : depth ≤ 2 ^ 40) :
    Loop.Holds permissions arena.strict (seat depth) leafGranted (P.job spend fee need).ctx
      (P.job spend fee need).pl 0 0 (.initial P.args.reverse P.budget) P.memory where
  owned := by
    intro r mem
    change r ∈ cells objects 0 0 .tapscript at mem
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact leaf_empty
      | exact leaf_owned small (by decide) (by decide) (by decide)
  apart := by
    change (cells objects 0 0 .tapscript).Pairwise BtcLean.Impl.ISA.Apart
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact split (by decide) (by decide) (by decide)
  «still» := by
    intro r mem
    change r ∈ stillWords (spot 0) at mem
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      exact leaf_owned small (by decide) (by decide) (by decide)
  clear := by
    intro r one q two
    change r ∈ stillWords (spot 0) at one
    change q ∈ cells objects 0 0 .tapscript at two
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at one
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at two
    rcases one with rfl | rfl | rfl | rfl <;>
      rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact split (by decide) (by decide) (by decide)
  engine := engine_ready l
  stack := ⟨P.scene.things P.args.length, args_bytes l, by
      rw [things_length]
      exact leaf_word l (k := 37) (by decide), by
      rw [things_length]
      have := l.count
      change P.args.length ≤ 1003
      omega, args_rows l, fun x mem => by
      obtain ⟨k, lt, rfl⟩ := mem_item mem
      refine (item_loose l (by rw [items_length]; omega)).short ?_
      rw [arg_item l lt]
      exact l.args _ (List.getElem_mem lt)⟩
  altStack := ⟨[], rfl, leaf_word l (k := 41) (by decide), Nat.zero_le _, trivial, by simp⟩
  record := ⟨leaf_word l (k := 44) (by decide), leaf_word l (k := 45) (by decide),
    leaf_word l (k := 46) (by decide)⟩
  conditions := ⟨by decide, le_rfl, by decide, trivial⟩
  count := ⟨leaf_word l (k := 47) (by decide), Nat.zero_le _⟩
  separator := ⟨leaf_word l (k := 21) (by decide), Nat.zero_le _⟩
  tap := tap_ready l

/-- The loop can start the leaf script. -/
theorem leaf_ready (l : P.Fits) (parses : Spend.Parses P.script) (deep : need ≤ depth)
    (small : depth ≤ 2 ^ 40)
    (rich : P.script.length * fee + spare ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - 6088)) :
    Ready (P.job spend fee need) (P.dawn depth spare) P.memory where
  frame := leaf_frame l small
  area := ⟨deep, (by decide : 16 ≤ 136)⟩
  holds := holds_leaf l small
  small := by
    change P.args.reverse.length + 0 ≤ 1000
    have := l.count
    rw [List.length_reverse]
    omega
  token := ⟨⟨leaf_word l (k := 22) (by decide), leaf_word l (k := 23) (by decide),
    leaf_word l (k := 24) (by decide),
    leaf_fixed l 0 204 4 0 rfl (by decide) (by decide) (by decide),
    leaf_word l (k := 31) (by decide)⟩, Nat.zero_le _⟩
  position := by
    refine ⟨?_, le_rfl⟩
    have := leaf_fixed l 0xffffffff 208 4 0xffffffff rfl (by decide) (by decide) (by decide)
    exact (congrArg (fun v : Word => v.truncate 32 + 1) this).trans
      (by decide : (0xffffffff : Word).truncate 32 + 1 = BitVec.ofNat 32 0)
  nested := le_rfl
  parsed := parses
  parses := parses
  reaches := ⟨[], rfl⟩
  mode := fun t mem => by
    refine ⟨(by decide : Path.tap ≠ 0), ?_, leaf_word l (k := 48) (by decide)⟩
    change readLE P.memory (spot 0 + word (8 * 49)) 8 ≠ 0
    rw [leaf_word l (by decide)]
    exact (by decide : (0x9002 : Word) ≠ 0)
  extra := fun _ mem => ⟨mem, rfl⟩
  enough := by
    change _ ≤ arena.strict.room P.memory
    rw [leaf_room, show (P.job spend fee need).hoard _ _ = 0 by
      simp [Job.hoard, Job.growth, Job.signing, Path.job]]
    exact rich

end BtcLean.Impl.ISA.RV64.Model
